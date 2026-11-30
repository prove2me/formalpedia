-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.separable_correction_magnitude
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:22:49.035329+00:00
-- url     : https://prove2.me/submissions/989ff857-d455-4b7f-b07e-7daf0e474d93

import Definitions.hex_1a.hex_a1.Def_SharpPauliEntanglement_Exact_PauliLib2
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
open SharpPauliEntanglement.Exact
theorem solution {n : ℕ} (A : Op (Fin n)) (r : ℝ)
    (hA : A.IsHermitian) (hr : pauliNorm A ≤ r) :
    PauliSeparableCone ((r : ℂ) • 1 + A) := by
  have hS : SuppIn Finset.univ A := fun P _ => Finset.subset_univ _
  obtain ⟨k, w, P, s, hw, -, h⟩ := shift_decomposition A hA hS r hr
  rw [h]
  refine pauliSeparableCone_sum _ _ (fun i _ => pauliSeparableCone_smul ?_ (hw i))
  simpa using pauliSeparableCone_prod_disjoint [(P i, s i)] (List.pairwise_singleton _ _)
