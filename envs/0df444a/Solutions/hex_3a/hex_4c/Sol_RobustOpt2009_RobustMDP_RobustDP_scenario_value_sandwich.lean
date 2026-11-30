-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.scenario_value_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:32:43.163317+00:00
-- url     : https://prove2.me/submissions/5e8190c9-b3d4-4a72-b9b1-b45fab720810

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_59.hex_4b.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_rows

open RobustOpt2009.RobustMDP in
theorem solution {n m N : ℕ} (M M' M0 : Robust.Model n m N)
    (hD' : M'.toData = M.toData) (hD0 : M0.toData = M.toData)
    (F F' : Fin N → Fin n → Fin m → Finset (Fin n → ℝ))
    (hFF' : ∀ t i a, F t i a ⊆ F' t i a)
    (hM : ∀ t i a, M.rows t i a = convexHull ℝ (↑(F t i a) : Set (Fin n → ℝ)))
    (hM' : ∀ t i a, M'.rows t i a = convexHull ℝ (↑(F' t i a) : Set (Fin n → ℝ)))
    (σ : Robust.Transition n m N) (hσ : ∀ t i a, σ t i a ∈ F t i a)
    (hM0 : ∀ t i a, M0.rows t i a = {σ t i a}) :
    ∀ t : ℕ, Robust.robustValue M0 t ≤ Robust.robustValue M t ∧
      Robust.robustValue M t ≤ Robust.robustValue M' t := by
  have h1 : ∀ t i a, M0.rows t i a ⊆ M.rows t i a := by
    intro t i a
    rw [hM0, hM, Set.singleton_subset_iff]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (hσ t i a))
  have h2 : ∀ t i a, M.rows t i a ⊆ M'.rows t i a := by
    intro t i a
    rw [hM, hM']
    exact convexHull_mono (Finset.coe_subset.mpr (hFF' t i a))
  intro t
  exact ⟨(RobustDP.value_mono_rows M0 M hD0.symm h1).1 t,
    (RobustDP.value_mono_rows M M' hD' h2).1 t⟩
