-- Prove2me | solution 1 for GlobalTheory.SecondChernDegreeSum.isCh2Deg_orthSum_of_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:19:22.553684+00:00
-- url     : https://prove2.me/submissions/6110e846-5e1b-4513-bce6-1c72836521ac

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_de.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitCokernelCoforkBiprodMap
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompatStatement
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometricStatement
import Definitions.hex_9b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalSumPullbackIsometricStatement
import Definitions.hex_e1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCh2DegOrthSumOfExists
import Theorems.hex_2c.hex_6a.Thm_GlobalTheory_SecondChernDegreeSum_isFlagCh2_biprod
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_62.hex_5a.Thm_GlobalTheory_ProjVar_Var_ample_deg_pos
import Theorems.hex_57.hex_1a.Thm_GlobalTheory_Published_ArCalc_arIso
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_4a.hex_7a.Thm_GlobalTheory_RegCover_deg_pos
import Theorems.hex_c6.hex_fa.Thm_GlobalTheory_T_orthogonal_sum_pullback_isometric
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_d3.hex_36.Thm_GlobalTheory_VMetric_IsCInf_isCInfNorm
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_3e.hex_b3.Thm_GlobalTheory_VMetric_IsCh2Deg_eq_div
import Theorems.hex_82.hex_2c.Thm_GlobalTheory_VMetric_isFlagCh2_ofIso
import Theorems.hex_5c.hex_27.Thm_GlobalTheory_VMetric_isIsometry_iff
import Theorems.hex_d8.hex_6f.Thm_GlobalTheory_VMetric_pull_regCover_isCInf
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_WeightFamily_Reading_Isometric_ofIso
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.SecondChernDegreeSum
namespace GlobalTheory.SecondChernDegreeSum
theorem _root_.solution (hex : GlobalTheory.Published.ArCalc → ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) [IsIntegral X], (∀ (Y : Scheme.{0}) (q : Y ⟶ Sp k) [IsIntegral Y], IsArithVar q 1 → Nonempty (RegCover q)) → IsArithVar p 1 → ∀ (E : X.Modules) (r : ℕ) (h : VMetric p E r), h.IsCInfNorm → ∃ a, h.IsCh2Deg a) : GlobalTheory.Published.ArCalc → ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) [IsIntegral X], (∀ (Y : Scheme.{0}) (q : Y ⟶ Sp k) [IsIntegral Y], IsArithVar q 1 → Nonempty (RegCover q)) → IsArithVar p 1 → ∀ (E₁ E₂ : X.Modules) (r s : ℕ) (h₁ : VMetric p E₁ r) (h₂ : VMetric p E₂ s) (a b : ℝ), h₁.IsCInfNorm → h₂.IsCInfNorm → h₁.IsCh2Deg a → h₂.IsCh2Deg b → (h₁.orthSum h₂).IsCh2Deg (a + b) := by
  intro HC k _ X p _ hreg hX E₁ E₂ r s h₁ h₂ a b H₁ H₂ ha hb
  have HS : (h₁.orthSum h₂).IsCInfNorm := fun Y π hπ => by
    obtain ⟨φ, hφ⟩ := GlobalTheory.T.orthogonal_sum_pullback_isometric k X Y p _ E₁ E₂ r s h₁ h₂ π rfl
    rw [(VMetric.isIsometry_iff _).1 hφ]
    exact ((H₁ Y π hπ).orthSum (H₂ Y π hπ)).map φ
  obtain ⟨c, hc⟩ := hex HC k X p hreg hX _ _ _ HS
  obtain ⟨M⟩ := ha.1
  obtain ⟨_, ⟨M'⟩, -⟩ := hex HC k M.Y (M.ρ ≫ p) hreg M.reg.toIsArithVar _ _ _
    (VMetric.pull_regCover_isCInf k X p E₂ s h₂ H₂ M.toRegCover).isCInfNorm
  let C := compCover M.toRegCover M'.toRegCover
  let M₁ : h₁.FlagModel := ⟨C, VMetric.pull_regCover_isCInf k X p E₁ r h₁ H₁ C,
    (M.flag.pull M'.ρ).ofIso ((Scheme.Modules.pullbackComp M'.ρ M.ρ).app E₁)⟩
  let M₂ : h₂.FlagModel := ⟨C, VMetric.pull_regCover_isCInf k X p E₂ s h₂ H₂ C,
    M'.flag.ofIso ((Scheme.Modules.pullbackComp M'.ρ M.ρ).app E₂)⟩
  obtain ⟨φ, hφ⟩ := GlobalTheory.T.orthogonal_sum_pullback_isometric k X C.Y p _ E₁ E₂ r s h₁ h₂ C.ρ rfl
  let M₃ : (h₁.orthSum h₂).FlagModel := ⟨C, VMetric.pull_regCover_isCInf k X p _ _ _ HS C,
    (M₁.flag.biprod M₂.flag).ofIso φ⟩
  have h₃ : VMetric.IsFlagCh2 M₃.cInf M₃.flag (C.deg * a + C.deg * b) :=
    (VMetric.isFlagCh2_ofIso k C.Y _ _ _ _ _ _ φ (M₁.cInf.orthSum M₂.cInf) M₃.cInf _ _ hφ).1
      (isFlagCh2_biprod M₁.cInf M₂.cInf M₁.flag M₂.flag HC.arIso C.reg.toIsArithVar (ha.2 M₁)
        (hb.2 M₂))
  have e : c = a + b := by
    rw [hc.eq_div M₃ h₃, ← mul_add]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 C.deg_pos.ne')
  exact e ▸ hc
end GlobalTheory.SecondChernDegreeSum
