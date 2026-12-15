-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.PrSt.isSqInt_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:27:28.234877+00:00
-- url     : https://prove2.me/submissions/73ff3298-ec81-4306-adb1-924f618ef040

import Definitions.hex_38.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
import Definitions.hex_37.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LintegralMulRight
import Definitions.hex_7f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormEqOwnRealLieSmoothing
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrowthOfTame
import Definitions.hex_0c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteLeOfClosureClasses
import Definitions.hex_37.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CasimirEigenOrthogonal
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieSkewAdjointMatrix
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_71.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_IsStableSquareIntegrableForms
import Theorems.hex_45.hex_d1.Thm_PositivityTheory_Rg_Rs_PrSt_splitInv_act
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_14.hex_3e.Thm_GlobalTheory_AdelicU_IsRestrictedProd_isMulRightInvariant
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_b7.hex_f0.Thm_GlobalTheory_AutGrowth_SelfSmoothing_exists_smoothing_eq_self
import Theorems.hex_61.hex_70.Thm_GlobalTheory_AutGrowth_isTest_dens
import Theorems.hex_af.hex_ce.Thm_GlobalTheory_AutGrowth_lieD_smoothing_eq_dens
import Theorems.hex_9d.hex_c7.Thm_GlobalTheory_CovolGL_isMulRightInvariant
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_1d.hex_5b.Thm_GlobalTheory_CuspRep_CuspidalL2GL_memL2_iff_isSqInt
import Theorems.hex_6f.hex_52.Thm_GlobalTheory_CuspRep_CuspidalL2GL_memL2_of_isAutForm
import Theorems.hex_78.hex_3b.Thm_GlobalTheory_Cusp_Cocompact_isMulRightInvariant
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_60.hex_05.Thm_GlobalTheory_Grow_IsQuotIntL1_mul_right
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_a1.hex_16.Thm_GlobalTheory_Grow_RapidDec_mul_right
import Theorems.hex_47.hex_dc.Thm_GlobalTheory_RestrMeas_IsHaarProd_isMulRightInvariant
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_18.hex_57.Thm_PositivityTheory_Rg_Rs_PrAut_isAutForm_act
import Theorems.hex_e1.hex_83.Thm_PositivityTheory_Rg_Rs_SmoothingSquareIntegrable_memL2_of_smoothing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrSt
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
namespace PositivityTheory.Rg.Rs.PrSt
theorem _root_.solution (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (o : Op E N) {φ : Sm E N} (h : IsAutForm φ)
    (h' : IsSqInt φ.1) : IsSqInt (act o φ).1 := by
  let μ : Measure (GA E N) := Measure.haar
  have : μ.IsMulRightInvariant := GlobalTheory.CovolGL.isMulRightInvariant E N μ
  have hA := PrAut.isAutForm_act hF o h
  rw [← memL2_iff_isSqInt (μ := μ) (ContAut.continuous_of_isOpen_stab E N _ hA.level) hA.left
    (splitInv_act o h'.1)]
  have hm : MemL2Quotient (latticeGL E N) μ φ.1 := memL2_of_isAutForm h h'
  cases o with
  | fin k => exact hm.mul_right (finGL E N k)
  | cpt k => exact hm.mul_right (infGL E N (Unitary.toUnits k))
  | lie X =>
    let ν : Measure (Lie E N) := Measure.addHaar
    obtain ⟨α, hα, e⟩ := GlobalTheory.AutGrowth.SelfSmoothing.exists_smoothing_eq_self hF E N ν φ h
    have e' : (act (.lie X) φ).1 = GlobalTheory.CuspQuot.smoothing ν (GlobalTheory.AutGrowth.dens X α) φ.1 := by
      funext g
      change lieD X φ.1 g = _
      conv_lhs => rw [← e]
      exact GlobalTheory.AutGrowth.lieD_smoothing_eq_dens E N ν α hα φ.1 φ.2 X g
    rw [e']
    exact SmoothingSquareIntegrable.memL2_of_smoothing μ ν (GlobalTheory.AutGrowth.isTest_dens X hα)
      (ContAut.continuous_of_isOpen_stab E N φ h.level) hm
end PositivityTheory.Rg.Rs.PrSt
