-- Prove2me | Definitions.hex_bf.hex_bd.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_StepCoefApply
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_StepCoefApply
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T16:41:56.935287+00:00
-- url     : https://prove2.me/theorems/bfbd9b00-0c72-5cb2-ac31-0856ed7adb39
-- title:
--   Step Coef Apply
-- statement:
--   Definitions and structural lemmas for Step Coef Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/StepCoefApply.lean

import Definitions.hex_35.hex_27.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CommuteOmTensRho
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_d2.hex_3b.Thm_CompanionTheory_RgExh_Dec_L_WyKR_kr_entry
import Theorems.hex_b5.hex_c0.Thm_CompanionTheory_RgExh_Dec_L_WyKR_stepEmb_apply
import Theorems.hex_66.hex_f3.Thm_CompanionTheory_RgExh_Dec_L_WyKR_stepEmb_inj
import Theorems.hex_f1.hex_18.Thm_CompanionTheory_RgExh_Dec_L_WyKR_stepRho_coe
import Theorems.hex_0c.hex_75.Thm_CompanionTheory_RgExh_Dec_L_WyKR_stepRho_compat
import Theorems.hex_08.hex_55.Thm_CompanionTheory_RgExh_Dec_L_WyKR_sv_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
namespace CompanionTheory.RgExh.Dec.L.WyKR
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section
variable {ε : Fin n → Bool} {X : GMod n}
theorem stepRho_bdd (A : KAct ε X) (z : ℂ) :
    ∃ C : ℝ, ∀ k x, ‖stepEmb A z (stepRho A z k x)‖ ≤ C * ‖stepEmb A z x‖ := by
  obtain ⟨C, hC⟩ := A.bdd
  refine ⟨n * |C|, fun k x => ?_⟩
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun b => ?_
  rw [stepEmb_apply, stepRho_coe, tensRho_apply, map_sum]
  calc ‖∑ i, A.emb (S7.toMK k b i • A.ρ k ((sv x) i))‖
      ≤ ∑ i, ‖A.emb (S7.toMK k b i • A.ρ k ((sv x) i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, |C| * ‖stepEmb A z x‖ := by
        refine sum_le_sum fun i _ => ?_
        rw [map_smul, norm_smul]
        have h1 := hC k ((sv x) i)
        have h2 : ‖A.emb ((sv x) i)‖ ≤ ‖stepEmb A z x‖ := norm_le_pi_norm (stepEmb A z x) i
        have h3 := kr_entry k b i
        have h4 : C * ‖A.emb ((sv x) i)‖ ≤ |C| * ‖stepEmb A z x‖ :=
          (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
        calc ‖S7.toMK k b i‖ * ‖A.emb (A.ρ k ((sv x) i))‖
            ≤ 1 * ‖A.emb (A.ρ k ((sv x) i))‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
          _ ≤ |C| * ‖stepEmb A z x‖ := by rw [one_mul]; exact h1.trans h4
    _ = n * |C| * ‖stepEmb A z x‖ := by simp [mul_assoc]
theorem stepRho_fin (A : KAct ε X) (z : ℂ) (x : (step X z).V) :
    ∃ W : Submodule ℂ (step X z).V, FiniteDimensional ℂ W ∧ ∀ k, stepRho A z k x ∈ W := by
  choose Wi hWi hmem using fun i => A.fin ((sv x) i)
  let Wt : Submodule ℂ X.V := ⨆ i, Wi i
  let W : Submodule ℂ (step X z).V :=
    Submodule.comap (stepSub X z).subtype (Submodule.pi Set.univ fun _ => Wt)
  refine ⟨W, ?_, fun k => ?_⟩
  · let f : W →ₗ[ℂ] (Fin n → Wt) :=
      { toFun := fun w i => ⟨sv (w : (step X z).V) i, w.2 i (Set.mem_univ i)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine FiniteDimensional.of_injective f fun w w' h => ?_
    apply Subtype.ext; apply sv_inj; funext i
    exact congrArg Subtype.val (congrFun h i)
  · intro b _
    show tensRho A k (sv x) b ∈ Wt
    rw [tensRho_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i (hmem i k))
def stepAct (A : KAct ε X) (z : ℂ) : KAct ε (step X z) where
  N := Fin n → A.N
  emb := stepEmb A z
  inj := stepEmb_inj A z
  ρ := stepRho A z
  compat := stepRho_compat A z
  bdd := stepRho_bdd A z
  fin := stepRho_fin A z
def pathAct : {X : GMod n} → KAct ε X → (χ : Fin n → ℂ) → (ss : List (Fin n)) → KAct ε (path X χ ss)
  | _, A, _, [] => A
  | _, A, χ, s :: ss => pathAct (stepAct A (χ s)) (χ + Pi.single s 1) ss
end
end CompanionTheory.RgExh.Dec.L.WyKR


