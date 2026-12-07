-- Prove2me | solution 1 for GlobalTheory.SWLinkChart.exists_isChartW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:22:02.693886+00:00
-- url     : https://prove2.me/submissions/1139afb3-b536-4cce-9345-1d848f73335b

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittChangeBasisUnitaryIso
import Theorems.hex_db.hex_a8.Thm_GlobalTheory_SWLinkChart_exists_conj
import Theorems.hex_90.hex_10.Thm_GlobalTheory_SWLinkChart_cj_Jst
import Theorems.hex_53.hex_13.Thm_GlobalTheory_SWLinkChart_mem_iff
import Theorems.hex_b8.hex_4a.Thm_GlobalTheory_EtaProduct_exists_conj
import Theorems.hex_7e.hex_4c.Thm_GlobalTheory_IdemPrime_mem_iff
import Theorems.hex_5f.hex_06.Thm_GlobalTheory_LFun_IsInertChart_exists_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_82.Thm_GlobalTheory_LFun_IsSplitChart_exists_conj
import Theorems.hex_a1.hex_07.Thm_GlobalTheory_LevSplit_exists_conj
import Theorems.hex_63.hex_46.Thm_GlobalTheory_LocalConjugacy_exists_conj
import Theorems.hex_a8.hex_60.Thm_GlobalTheory_Orb_IsRegSS_exists_conj
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_af.hex_85.Thm_GlobalTheory_SWLink_cj_rat
import Theorems.hex_59.hex_7b.Thm_GlobalTheory_SWLink_rat_inv_mul
import Theorems.hex_e0.hex_87.Thm_GlobalTheory_SWLink_rat_mul_inv
import Theorems.hex_c3.hex_26.Thm_GlobalTheory_SatakeWeyl_Four_exists_conj
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_54.hex_c8.Thm_GlobalTheory_SplitDualLat_mem_iff
import Theorems.hex_26.hex_89.Thm_GlobalTheory_ThetaCoord_exists_conj
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_c2.hex_85.Thm_GlobalTheory_UnRep_NormOne_exists_conj
import Theorems.hex_ec.hex_22.Thm_GlobalTheory_UnitarySplit_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLinkChart
namespace GlobalTheory.SWLinkChart
theorem _root_.solution : ∀ (D : D7) (n : ℕ) (J₂ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E) (T : GL (Fin (n + n)) D.host.E), T.1ᵀ * J₂ * T.1.map D.sp.cm.sig = GlobalTheory.StdUnn.Jst D n → ∃ κ : UD D J₂ ≃* GlobalTheory.StdUnn.G D n, IsChartW T κ := by
  intro D n J₂ T hG
  have hW : (rat T.1 : Mx D (n + n) (n + n))ᵀ * rat J₂ * cj (rat T.1) = rat (StdUnn.Jst D n) := by
    rw [← hG, rat_mul, rat_mul, cj_rat]; rfl
  obtain ⟨κ, hκ⟩ := exists_conj _ _ _
    (mem_iff J₂ (StdUnn.Jst D n) ⟨rat T.1, rat (T⁻¹).1, rat_mul_inv T, rat_inv_mul T⟩ hW (cj_Jst D n))
  refine ⟨κ, fun g => ?_⟩
  exact congrArg Units.val (hκ g)
end GlobalTheory.SWLinkChart
