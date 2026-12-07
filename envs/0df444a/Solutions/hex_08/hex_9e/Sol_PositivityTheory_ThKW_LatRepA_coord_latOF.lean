-- Prove2me | solution 1 for PositivityTheory.ThKW.LatRepA.coord_latOF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:53:14.812484+00:00
-- url     : https://prove2.me/submissions/a506fe22-30cd-4669-b91d-a861dbfcae93

import Definitions.hex_dc.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_GoodLat
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_a9.hex_3d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepA
import Theorems.hex_93.hex_bf.Thm_PositivityTheory_ThKW_LatRepA_coordM_add
import Theorems.hex_18.hex_7a.Thm_PositivityTheory_ThKW_LatRepA_coordM_zero
import Theorems.hex_c9.hex_53.Thm_PositivityTheory_ThKW_LatRepA_coordM_neg
import Theorems.hex_46.hex_d7.Thm_PositivityTheory_ThKW_LatRepA_coordM_tm
import Theorems.hex_2a.hex_b4.Thm_PositivityTheory_ThKW_LatRepA_smul_ratWF
import Theorems.hex_ea.hex_d6.Thm_PositivityTheory_ThKW_LatRepA_pair_add
import Theorems.hex_f1.hex_27.Thm_PositivityTheory_ThKW_LatRepA_pair_neg
import Theorems.hex_de.hex_49.Thm_PositivityTheory_ThKW_LatRepA_smul_pair
import Theorems.hex_ee.hex_dd.Thm_PositivityTheory_ThKW_LatRepA_algebraMap_int_mem
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_08.hex_da.Thm_GlobalTheory_AdeleBaseChange_algebraMap_int_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_33.hex_42.Thm_GlobalTheory_HalfIdem_pair_neg
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_59.hex_a2.Thm_GlobalTheory_LatVac_pair_add
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW
open PositivityTheory.ThKW.LatRepA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}
set_option linter.unusedSectionVars false
namespace PositivityTheory.ThKW.LatRepA
theorem _root_.solution {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {l : Matrix (Fin nT) (Fin nS) E →ₗ[F] F}
    (hl : ∀ x ∈ Λ, ∃ o : 𝓞 F, l x = o) {z : WOF F E nS nT} (hz : z ∈ latOF F E nS nT Λ) :
    ∃ β ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F, coordM (AF F) l z = pairA F 0 β := by
  induction hz using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨α, hα, γ, hγ, rfl⟩ := hy
    obtain ⟨o, ho⟩ := hl γ hγ
    refine ⟨algebraMap F (Af F) (o : F) * α, Subring.mul_mem _ (algebraMap_int_mem o) hα, ?_⟩
    rw [smul_ratWF, coordM_tm, ho, smul_pair]
  | zero => exact ⟨0, zero_mem _, by rw [coordM_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ea⟩ := hx
    obtain ⟨b, hb, eb⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [coordM_add, ea, eb, pair_add]⟩
  | neg x _ hx =>
    obtain ⟨a, ha, ea⟩ := hx
    exact ⟨-a, neg_mem ha, by rw [coordM_neg, ea, pair_neg]⟩
end PositivityTheory.ThKW.LatRepA
