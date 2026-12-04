-- Prove2me | solution 1 for GlobalTheory.PMon.Gauss.gC_zero_of_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:07.708523+00:00
-- url     : https://prove2.me/submissions/2213785f-ad01-48b7-bfd7-cceb26794a54

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_6e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaussGCTarget
import Definitions.hex_02.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupMonomialHolderLogConvex
import Definitions.hex_82.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootUnityEqUnit
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerFurther
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisRadiusPosDefiniteStatement
import Definitions.hex_6e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisValuationSubEqIntMulRadiusStatement
import Definitions.hex_1a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqualGaussNormTeichmullerCancelStatement
import Definitions.hex_a5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootCancelPowEqSelfAcrisGaussNormStatement
import Definitions.hex_00.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisSubUnitLeDigit
import Theorems.hex_07.hex_18.Thm_GlobalTheory_PMon_Gauss_gC_basic_values
import Theorems.hex_c6.hex_d0.Thm_GlobalTheory_PMon_Gauss_isGauss_gC_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss
namespace GlobalTheory.PMon.Gauss
theorem _root_.solution (l : ℕ) [Fact l.Prime] {ρ : ℝ} (h0 : (l : ℝ)⁻¹ ≤ ρ) (h1 : ρ < 1) :
    gC l ρ (0 : Formalism.Per.Acris l) = 0 := by
  have hN := isGauss_gC_of_le l ρ h0 h1
  have hl : gC l ρ (l : Formalism.Per.Acris l) = ρ := (gC_basic_values l ρ h0 h1).2.1
  have hm := hN.2.2.2.1 ((l : Formalism.Per.Acris l)) 0
  rw [mul_zero, hl] at hm
  have : (1 - ρ) * gC l ρ 0 = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · exact h'
end GlobalTheory.PMon.Gauss
