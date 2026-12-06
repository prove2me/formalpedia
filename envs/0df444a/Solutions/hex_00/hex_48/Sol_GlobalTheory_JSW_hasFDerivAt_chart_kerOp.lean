-- Prove2me | solution 1 for GlobalTheory.JSW.hasFDerivAt_chart_kerOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:59:40.159782+00:00
-- url     : https://prove2.me/submissions/90083b8d-b60e-4e85-9c24-c8245cdcaedd

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_ef.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormFderivChartLeOfBoundedLieDerivativesStatement
import Definitions.hex_8d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasFDerivAtRealLieChartKernelOperatorAtOne
import Theorems.hex_b8.hex_0f.Thm_GlobalTheory_JSW_KerDeriv_hasFDerivAt_chart_kerOp_of_bound
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_ec.hex_9b.Thm_GlobalTheory_T_norm_fderiv_chart_le_of_bounded_lieDerivatives
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW Topology
open GlobalTheory GlobalTheory.JSW
namespace GlobalTheory.JSW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : Type)
    [MeasurableSpace X] (ν : Measure X)
    (k : X → ℂ) (γ : X → GL (Fin a) (Cinf E)), IsRapidInf ν k γ → ∀ φ : Sm E a, (∃ C : ℝ, ∀ g, ‖φ.1 g‖ ≤ C) →
    (∀ i, ∃ C : ℝ, ∀ g, ‖(lie E a (lieBasis E a i) φ).1 g‖ ≤ C) → ∀ g,
      HasFDerivAt (chart (kerOp ν k γ φ.1) g)
        (∫ x, k x • (fderiv ℝ (chart φ.1 g) (toL (γ x).val)).comp (rmul (toL (γ x).val)) ∂ν) (oneL E a) :=
  fun E _ _ _ a _ _ ν k γ hk φ hφ hL g =>
    KerDeriv.hasFDerivAt_chart_kerOp_of_bound ν k γ hk φ hφ (GlobalTheory.T.norm_fderiv_chart_le_of_bounded_lieDerivatives E a φ hL) g
end GlobalTheory.JSW
