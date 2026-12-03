import FormalConjectures.ErdosProblems.«954»

/-! If there were fewer than `x` solutions, each `a_j` with `1 ≤ j ≤ x` would be at most `x` by
its defining `sInf`, so the `x` pairs `(0, j)` would already be solutions. -/

open Erdos954 Finset

theorem OMA.solution : type_of% @Erdos954.erdos_954.variants.lower := by
  have st (k : ℕ) : ∀ i ≤ k + 1, rosenAux k i = rosen i := by
    induction k with
    | zero => intro i h; interval_cases i <;> rfl
    | succ k ih =>
      intro i hi
      rcases eq_or_ne i (k + 2) with rfl | h
      · simp [rosen, rosenAux]
      · simp [rosenAux, h, ih i (by omega)]
  intro x
  by_contra! hx
  refine hx.not_ge (le_card_of_inj_on_range (fun i => (0, i + 1)) ?_ (by simp))
  intro i hi
  rcases i with _ | k
  · simp [rosen_zero, rosen_one]; omega
  · simp [rosen_zero, hi]
    rw [← st (k + 1) (k + 2) (by omega)]
    simp only [rosenAux, if_pos (by omega)]
    apply Nat.sInf_le
    refine lt_of_le_of_lt (card_le_card fun p hp => ?_) hx
    simp at hp ⊢
    rw [st k _ (by omega), st k _ (by omega)] at hp
    omega
