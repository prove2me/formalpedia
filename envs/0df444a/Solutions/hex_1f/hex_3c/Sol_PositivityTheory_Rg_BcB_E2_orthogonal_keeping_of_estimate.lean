-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E2.orthogonal_keeping_of_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:15:24.075955+00:00
-- url     : https://prove2.me/submissions/fa17c559-0ab4-488d-9f93-44f3921cda19

import Definitions.hex_8e.hex_88.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_OneStepOf
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_3e.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_DualityDiagonalClassOfAffineProperBaseChange
import Theorems.hex_87.hex_52.Thm_PositivityTheory_Rg_BcB_E2_measurable_wt
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4e.hex_a3.Thm_Formalism_L2_Col_GFam_wt_eq
import Theorems.hex_27.hex_e5.Thm_Formalism_L2_Col_GSD_wt_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_b3.hex_40.Thm_GlobalTheory_DiscreteSeriesTest_wt_eq
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_GLFirstColumn_measurable_wt
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_99.hex_ed.Thm_GlobalTheory_OrbitTerm_FixesFirst_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_23.hex_b1.Thm_PositivityTheory_Rg_BcB_E1_ratProper_holds
import Theorems.hex_66.hex_25.Thm_PositivityTheory_Rg_BcB_E1_redBasic
import Theorems.hex_a1.hex_c1.Thm_PositivityTheory_Rg_BcB_E1_wtCount
import Theorems.hex_9d.hex_ec.Thm_PositivityTheory_Rg_BcB_E1_wt_eq
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E2
attribute [local instance] borelH
namespace PositivityTheory.Rg.BcB.E2
theorem _root_.solution (h : OneStep) : OrthogonalKeepingOperator := by
  classical
  intro E _ _ _ a b D ι _ K _ _ _ J hJ B _ _ _ _ R p a₀ C Φ g hp ha hC h1 hΦ hT hg hg'
  set M := 2 * (a + b)
  have hw : ∀ x : H E a b, 0 < wt x := fun x => by
    rw [wt_eq]; linarith [((redBasic E a).2.1 x.1).1, ((redBasic E b).2.1 x.2).1]
  obtain ⟨c, hc⟩ := hC.exists_eq_range ⟨1, h1⟩
  have key := fun k : ℕ => h (ctx ratProper_holds D) ι K J B R p a₀ C Φ g
    (fun x : H E a b => ENNReal.ofReal (wt x ^ (-(2 * M : ℤ)))) hJ hp ha hC h1 hΦ
    (fun x => (hT x).imp fun T t => ⟨t.1, t.2.1⟩) (measurable_wt.pow_const _).ennreal_ofReal
    (fun x => ⟨(ENNReal.ofReal_pos.2 (zpow_pos (hw x) _)).ne', ENNReal.ofReal_ne_top⟩)
    (fun Ω hΩ => wtCount E a b D Ω hΩ M le_rfl) hg
    (fun n i => by
      refine ne_of_eq_of_ne (lintegral_congr fun x : H E a b => ?_) (hg' n i M).ne
      have e : (ENNReal.ofReal (wt x ^ (-(2 * M : ℤ))))⁻¹ = ENNReal.ofReal (wt x ^ (2 * M)) := by
        rw [← ENNReal.ofReal_inv_of_pos (zpow_pos (hw x) _), _root_.zpow_neg, inv_inv,
          show (2 * M : ℤ) = ((2 * M : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      exact congrArg (· * ‖(g n i : H E a b → ℂ) x‖ₑ ^ 2) e)
    ((Finset.range (k + 1)).image c) (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose s f h1 h2 _ h3 using key
  refine ⟨M, s, f, fun x hx => ?_, fun k => ⟨h2 k, (h3 k).cont, (h3 k).ne, fun i γ x => (h3 k).inv i γ.1 γ.2 x, (h3 k).wt,
    fun x hx => funext fun i => funext fun y => (h3 k).eig ⟨x, hx⟩ i y, (h3 k).orth⟩⟩
  obtain ⟨n, rfl⟩ : x ∈ Set.range c := hc ▸ hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop n] with k hk
  exact h1 k _ (Finset.mem_image_of_mem c (Finset.mem_range.2 (by omega)))
end PositivityTheory.Rg.BcB.E2
