-- Prove2me | solution 1 for GlobalTheory.Mem.RealTranslate.isAutFunSm_rTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:57:58.792198+00:00
-- url     : https://prove2.me/submissions/ea7af807-bfcb-4917-9e65-8553c14d4b4e

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_Mem_RealTranslate_adAt_mem
import Theorems.hex_da.hex_aa.Thm_GlobalTheory_Mem_RealTranslate_rTr_mem
import Theorems.hex_1f.hex_84.Thm_GlobalTheory_Mem_RealTranslate_gelf_rTr
import Theorems.hex_f0.hex_d6.Thm_GlobalTheory_Mem_RealTranslate_foldr_rTr
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_2a.hex_2d.Thm_GlobalTheory_Mem_AutSpace_linOnSm_gelf
import Theorems.hex_da.hex_18.Thm_GlobalTheory_Mem_AutSpace_normInf_nonneg
import Theorems.hex_c5.hex_24.Thm_GlobalTheory_PointAtPlaceHom_comm_of_mem
import Theorems.hex_54.hex_37.Thm_GlobalTheory_SmoothForms_normInf_nonneg
import Theorems.hex_e5.hex_63.Thm_GlobalTheory_T_normInf_submultiplicative_le_adelicHeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RealTranslate
open GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom
variable {D : D7} {θ : InfF D} {V : HSp D}
variable {h : GA D V}
namespace GlobalTheory.Mem.RealTranslate
theorem _root_.solution (hθ : IsInfFam θ) (hh : IsRealPt θ h) {φ : GA D V → ℂ} (hφ : IsAutFunSm θ V φ) :
    IsAutFunSm θ V (rTr V h φ) := by
  haveI : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  refine { left := fun γ hγ g => ?_, level := ?_, cont := hφ.cont.comp (continuous_mul_right h),
           smooth := rTr_mem hθ hh hφ.smooth, zfin := ?_, growth := ?_ }
  · unfold rTr
    rw [mul_assoc, hφ.left γ hγ]
  · obtain ⟨U, hU, e⟩ := hφ.level
    refine ⟨U, hU, fun u hu hf g => ?_⟩
    unfold rTr
    rw [mul_assoc, ← comm_of_mem V hh.1 hf, ← mul_assoc, e u hu hf]
  · obtain ⟨W, hW, m, s⟩ := hφ.zfin
    refine ⟨(W ⊓ SmFun θ V).map (rTrLin h), inferInstance, ⟨φ, ⟨m, hφ.smooth⟩, rfl⟩, ?_⟩
    rintro τ k _ ⟨f, hf, rfl⟩
    exact ⟨_, ⟨s τ k f hf.1, (linOnSm_gelf τ k).mem f hf.2⟩, (gelf_rTr hθ hh τ k hf.2).symm⟩
  · obtain ⟨N, hN⟩ := hφ.growth
    refine ⟨N, fun l hl x => ?_⟩
    obtain ⟨C, hC⟩ := hN (l.map fun p => (p.1, adAt θ h p.1 p.2)) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact adAt_mem hh (hl q hq)) x
    refine ⟨|C| * normInf θ V h ^ N, fun g hg => ?_⟩
    rw [foldr_rTr hθ hh φ l hl]
    unfold rTr
    rw [mul_assoc x, mul_assoc |C|, ← mul_pow, mul_comm (normInf θ V h)]
    exact (hC _ (mul_mem hg hh.1)).trans (mul_le_mul (le_abs_self _)
      (pow_le_pow_left₀ (normInf_nonneg _) ((GlobalTheory.T.normInf_submultiplicative_le_adelicHeight D θ V).1 g h) N) (pow_nonneg (normInf_nonneg _) N)
      (abs_nonneg _))
end GlobalTheory.Mem.RealTranslate
