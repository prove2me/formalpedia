-- Prove2me | solution 1 for GlobalTheory.PerQ.Model.exists_not_rowInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:43.820689+00:00
-- url     : https://prove2.me/submissions/29107ed8-9a0a-4d2a-999e-f0187fc0d4c9

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Theorems.hex_4f.hex_8d.Thm_GlobalTheory_PerQ_Model_not_rowVal_smul
import Theorems.hex_b1.hex_21.Thm_GlobalTheory_PerQ_Model_exists_later
import Theorems.hex_94.hex_2d.Thm_GlobalTheory_PerQ_Model_rowInt_iff
import Theorems.hex_73.hex_17.Thm_GlobalTheory_PerQ_Model_rd_ne_zero
import Theorems.hex_72.hex_4c.Thm_GlobalTheory_PerQ_Model_exists_ne_zero
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_8b.hex_d9.Thm_Formalism_MainNotions_JumpSetsAlt_S2_mono
import Theorems.hex_1c.hex_3a.Thm_Formalism_MainNotions_OrbitPlaces_KGe_mono
import Theorems.hex_31.hex_be.Thm_Formalism_MainNotions_OrbitPlaces_VGe_mono
import Theorems.hex_65.hex_c9.Thm_Formalism_MainNotions_PDVN_IntAfter_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_37.hex_9a.Thm_Formalism_MainNotions_WeightDegreeSizes_OrthoNormProductBound_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_b7.hex_2d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceLogThetaBounds_StepBound_sq_mono
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_Mem_Col2_JetEx_FinAlg_mono
import Theorems.hex_f3.hex_46.Thm_GlobalTheory_Mem_Col2_LevOk_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_7e.hex_4f.Thm_GlobalTheory_ThetaMove_PeriodComp_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.KerRat
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
namespace GlobalTheory.PerQ.Model
theorem _root_.solution {Z : TC.Later B (I.cols l)} (hZ : RowInt I l Z) (a : (I.cols l).Tup) [Nontrivial (Z.W.Amb a)] :
    ∃ Z' : TC.Later B (I.cols l), ¬ RowInt I l Z' ∧ Z'.W.Amb = Z.W.Amb := by
  haveI : Countable B.LL := (Module.finBasis ℚ B.LL).equivFun.toEquiv.countable_iff.2 inferInstance
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t ∉ Set.range B.embLL := by
    by_contra H
    push Not at H
    exact not_countable_complex ((Set.countable_range B.embLL).mono fun t _ => H t)
  have t0 : t ≠ 0 := fun h => ht ⟨0, by rw [h, map_zero]⟩
  obtain ⟨Z', hZ'⟩ := exists_later I l Z Z.W.Mtilde Z.W.eMt0
    fun u μ => (Z.W.eMtTw u μ).trans (LinearEquiv.smulOfNeZero ℂ _ t t0).symm
  refine ⟨Z', fun H => ?_, by rw [hZ']; rfl⟩
  have H2 := ((rowInt_iff I l Z').1 H).2
  rw [hZ'] at H2
  obtain ⟨v, hv, h0⟩ := exists_ne_zero (Z.W.Mtilde a)
  have h1 : RowVal I l B.u₀ a ((Z.W.eMtTw B.u₀ a).symm (t • v)) := H2 B.u₀ a v hv
  rw [map_smul] at h1
  exact not_rowVal_smul I l (((rowInt_iff I l Z).1 hZ).2 B.u₀ a v hv)
    (rd_ne_zero I l fun h => h0 ((Z.W.eMtTw B.u₀ a).symm.map_eq_zero_iff.1 h)) ht h1
end GlobalTheory.PerQ.Model
