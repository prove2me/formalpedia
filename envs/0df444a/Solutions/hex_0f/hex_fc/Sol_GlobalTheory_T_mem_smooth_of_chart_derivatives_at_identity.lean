-- Prove2me | solution 1 for GlobalTheory.T.mem_smooth_of_chart_derivatives_at_identity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:21:50.51752+00:00
-- url     : https://prove2.me/submissions/488526d5-9507-49d3-a6d6-4463e006958c

import Mathlib
import Definitions.hex_f2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmoothOfChartDerivativesAtIdentity
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmoothOfChartDerivativesAtIdentityStatement
import Theorems.hex_42.hex_07.Thm_GlobalTheory_SmOfDeriv_mem_Sm_of_hasFDerivAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (K : Set (GA E a → ℂ)),
    (∀ f ∈ K, ∃ (ι : Type) (_ : Fintype ι) (fs : ι → GA E a → ℂ) (ℓ : ι → (Lie E a →L[ℝ] ℂ)), (∀ i, fs i ∈ K) ∧
      ∀ g, HasFDerivAt (chart f g) (∑ i, fs i g • ℓ i) (oneL E a)) → ∀ f ∈ K, f ∈ Sm E a := by
  first | exact @GlobalTheory.SmOfDeriv.mem_Sm_of_hasFDerivAt | exact GlobalTheory.SmOfDeriv.mem_Sm_of_hasFDerivAt | (intros; apply GlobalTheory.SmOfDeriv.mem_Sm_of_hasFDerivAt <;> assumption)
