-- Prove2me | solution 1 for GlobalTheory.HCFinSmooth.isRealLine_bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:35:37.256874+00:00
-- url     : https://prove2.me/submissions/5e97f64c-b47e-49ac-b643-92ca2d83a281

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_58.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedRepLocalFactorFirst
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitian
import Definitions.hex_a1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineDerivative
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_5b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupTwoModelsRationalRealUnipotentDictio
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothModerateGrowthArchimedeanRestriction
import Theorems.hex_21.hex_a8.Thm_GlobalTheory_HCFinSmooth_archMat_bridge
import Theorems.hex_84.hex_8a.Thm_GlobalTheory_HCFinSmooth_mem_infPts_bridge
import Theorems.hex_ec.hex_ee.Thm_GlobalTheory_HCFinSmooth_isCMExt_inst
import Theorems.hex_b0.hex_86.Thm_GlobalTheory_AdelicU_mem_infPts_iff_forall
import Theorems.hex_37.hex_d0.Thm_GlobalTheory_AdelicU_projArch_embArch_ne
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_e1.hex_ec.Thm_GlobalTheory_ThK_OneParamLie_lie_of_archMat_eq_exp
import Theorems.hex_4e.hex_29.Thm_GlobalTheory_ThK_ZFinDerPol_archMat_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HCFinSmooth
open Formalism.MainNotions.S (AutInst uMat)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace GlobalTheory.HCFinSmooth
theorem _root_.solution (I : AutInst) {γ : ℝ → I.Ginf} (hγ : GlobalTheory.ThKAdmAut.IsLine I γ) :
    IsRealLine I.cm.sig I.J fun t => GlobalTheory.HCFinU.bridgeS I I.cm.sig rfl (γ t, 1) := by
  classical
  have hcm := isCMExt_inst I
  obtain ⟨v, Y, hY⟩ := hγ
  have hu : IsUnit (I.P v) := I.P_unit v
  have hZ : ∀ t : ℝ, GlobalTheory.Orb.archMat I.cm.sig I.J (tauOf I v)
      (projArch I.cm.sig I.J v (GlobalTheory.HCFinU.bridgeS I I.cm.sig rfl (γ t, 1))) =
        NormedSpace.exp (t • (I.P v * Y * (I.P v)⁻¹)) := fun t => by
    rw [archMat_bridge, (hY t).1, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_conj _ _ hu]
  refine ⟨v, tauOf I v, I.P v * Y * (I.P v)⁻¹,
    GlobalTheory.ThK.OneParamLie.lie_of_archMat_eq_exp I.F I.E I.cm.sig hcm _ _ _ _ _ _ hZ, fun t => ⟨_, ?_, hZ t⟩⟩
  refine GAd_ext _ _ (fun w => ?_) fun u => ?_
  · by_cases e₁ : w = v
    · subst e₁; rw [projArch_embArch_self]
    · rw [projArch_embArch_ne _ _ e₁]
      apply GlobalTheory.ThK.ZFinDerPol.archMat_inj hcm I.J (tauOf I w)
      have hd := (Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit w)
      rw [archMat_bridge, map_one]
      show I.P w * uMat (γ t w) * (I.P w)⁻¹ = 1
      rw [(hY t).2 w e₁]
      show I.P w * 1 * (I.P w)⁻¹ = 1
      rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hd]
  · rw [proj_embArch]
    exact mem_infPts_iff_forall.1 (mem_infPts_bridge I (γ t)) u
end GlobalTheory.HCFinSmooth
