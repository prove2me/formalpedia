-- Prove2me | solution 1 for GlobalTheory.KStabBridge.exists_lift_latV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:01:57.079729+00:00
-- url     : https://prove2.me/submissions/bbb4d7cc-5975-4c90-8d32-5b69b8308231

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Theorems.hex_0a.hex_46.Thm_GlobalTheory_KStabBridge_evalV_sv_ne
import Theorems.hex_2e.hex_ed.Thm_GlobalTheory_KStabBridge_intAf_mul
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_KStabBridge_sv_int
import Theorems.hex_6a.hex_4f.Thm_GlobalTheory_KStabBridge_infPart_pair
import Theorems.hex_86.hex_96.Thm_GlobalTheory_KStabBridge_finPart_pair
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_17.hex_b8.Thm_GlobalTheory_LatVac_finPart_pair
import Theorems.hex_ae.hex_53.Thm_GlobalTheory_LatVac_infPart_pair
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_4a.hex_69.Thm_GlobalTheory_WeilUnramifiedCompare_intAf_mul
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KStabBridge
variable {D : D7}
namespace GlobalTheory.KStabBridge
theorem _root_.solution (S : HSp D) (L : Lat S) (v : Pl D) {z : Fin S.rank → Af D.host.F ⊗[D.host.F] D.host.E}
    (hz : z ∈ latHat D.host.F D.host.E (L : Set (Fin S.rank → D.host.E))) :
    ∃ y ∈ latV S L (· = v), (∀ i, infPart D (y i) = 0) ∧
      ∀ i, finPart D (y i) = (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) * z i := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, x, hx, rfl⟩ := hz
    refine ⟨fun i => pairA D.host.F 0 (singleV D.host.F v 1 * a) ⊗ₜ[D.host.F] (1 * x i),
      AddSubgroup.subset_closure ⟨_, intAf_mul (sv_int v) ha, fun w hw => ?_, 1, rfl, x, hx, rfl⟩,
      fun i => infPart_pair _ _, fun i => ?_⟩
    · rw [map_mul, evalV_sv_ne hw, zero_mul]
    · rw [finPart_pair, one_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | zero =>
    refine ⟨0, zero_mem (latV S L (· = v)), fun i => (infPart D).map_zero, fun i => ?_⟩
    show finPart D 0 = (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) * 0
    rw [mul_zero]; exact (finPart D).map_zero
  | add z z' _ _ h h' =>
    obtain ⟨y, hy, h1, h2⟩ := h
    obtain ⟨y', hy', h1', h2'⟩ := h'
    exact ⟨y + y', add_mem hy hy', fun i => by rw [Pi.add_apply, (infPart D).map_add, h1, h1', add_zero],
      fun i => by rw [Pi.add_apply, (finPart D).map_add, h2, h2', Pi.add_apply, mul_add]⟩
  | neg z _ h =>
    obtain ⟨y, hy, h1, h2⟩ := h
    refine ⟨-y, neg_mem hy, fun i => ?_, fun i => ?_⟩
    · show infPart D (-(y i)) = 0
      rw [(infPart D).map_neg, h1, neg_zero]
    · show finPart D (-(y i)) = (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) * -(z i)
      rw [(finPart D).map_neg, h2, mul_neg]
end GlobalTheory.KStabBridge
