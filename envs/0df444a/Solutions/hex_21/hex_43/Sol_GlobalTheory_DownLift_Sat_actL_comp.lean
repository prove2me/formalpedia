-- Prove2me | solution 1 for GlobalTheory.DownLift.Sat.actL_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:29.492048+00:00
-- url     : https://prove2.me/submissions/702c260a-67b1-4af1-93c3-eda7a55c7281

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_25.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRangeRestrictEq
import Definitions.hex_9e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLifts
import Definitions.hex_82.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodProjectorUnitaryFormsModelLaws
import Definitions.hex_fd.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormal
import Definitions.hex_b0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvectorAdjointIntertwinerNormalOperators
import Definitions.hex_72.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntertwinesMatchedOperators
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Definitions.hex_b8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalThetaCorrespondenceInertPlaceOfHowe
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoSidedHeckePartnerInertPrime
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftTransferHeckePolySplitPrime
import Definitions.hex_3b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightCocharacterEqOfGoodPlaces
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurConstantsExistOnChainOfCuspRapidDecay
import Definitions.hex_38.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdjointComp
import Theorems.hex_67.hex_62.Thm_GlobalTheory_DownLift_Sat_translate_of_lift
import Theorems.hex_89.hex_a4.Thm_Formalism_IndefR_Lev_levChi_ne_zero
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_5a.hex_4e.Thm_GlobalTheory_InertLoc_Chart_ext
import Theorems.hex_2d.hex_7c.Thm_GlobalTheory_LiftEquivariance_exists_adelic_lift
import Theorems.hex_6d.hex_37.Thm_GlobalTheory_ThetaProjEquiv_ext_shift
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift GlobalTheory.Hk3 Formalism.IndefR
set_option maxHeartbeats 4000000
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.Sat
variable {D : D7}
namespace GlobalTheory.DownLift.Sat
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank} (c : CoefA V) (hc : c.Is)
    {g₀ : G0 L.Pg L.r} {F F' : Bridge.Gf V → c.W} (h : GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations.IsTranslate V β L g₀ F F') (l : c.W →ₗ[ℂ] ℂ) :
    actL V β L g₀ (fun x => l (c.ext F x)) = fun x => l (c.ext F' x) := by
  have hex : ∃ κ, IsLevelLift V β L g₀ κ := (GlobalTheory.LiftEquivariance.exists_adelic_lift h).imp fun _ h => h.1
  funext x
  have h0 : levChi V β (flagL L) hex.choose ≠ 0 := levChi_ne_zero (V := V) (β := β) (flagL L) _
  have h1 := GlobalTheory.ThetaProjEquiv.ext_shift c hc _ hex.choose_spec.1 _ h0 F F' (translate_of_lift h _ hex.choose_spec) x
  have e : actL V β L g₀ (fun x => l (c.ext F x)) = actG0 V β L g₀ (fun x => l (c.ext F x)) := rfl
  rw [e]
  unfold actG0
  rw [dif_pos hex]
  show _ * l (c.ext F _) = _
  rw [← h1, map_smul, Pi.smul_apply, map_smul, smul_eq_mul, inv_mul_cancel_left₀ h0]
end GlobalTheory.DownLift.Sat
