-- Prove2me | solution 1 for SquareStatements.Sing.prod_secNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:01.626112+00:00
-- url     : https://prove2.me/submissions/be3b8641-3818-47c5-b5ef-bf640786a9bc

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_2e.hex_76.Def_Development_WeilBound_CoreStatements_FlagImmersions_SumFundOnRoot
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_53.hex_8c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SameOrbitTrans
import Theorems.hex_06.hex_06.Thm_SquareStatements_Sing_valAt_prod
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open SquareStatements SquareStatements.Sing
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree (valAt)
open scoped ComplexOrder
namespace SquareStatements.Sing
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
    {z : Spec (CommRingCat.of ℂ) ⟶ X} (hz : GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ centre z) {w : (Σ k, J k) → ℂ}
    (hw : CoordsAt ξ y z w) {I : Type} (s : Finset I) (A : I → HermLine J) (e t : I → Ω) (μ : I → ℝ) (dy : K → ℤ)
    (hs : ∀ m, SecNorm ξ y (A m) (e m) z w (t m) (μ m)) (hμ : ∀ m, 0 < μ m) (hdy : dy = -∑ m ∈ s, (A m).a)
    (c : ∀ k, J k) (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) :
    ∃ U : ℂ, ValAt ξ z ((∏ m ∈ s, t m) * (∏ m ∈ s, e m)⁻¹ * ∏ k, y ⟨k, c k⟩ ^ dy k) U ∧
      -∑ m ∈ s, Real.log ((A m).h w) =
        ∑ m ∈ s, Real.log (μ m) - Real.log ‖U‖ + Real.log (∏ k, ‖w ⟨k, c k⟩‖ ^ dy k) := by
  choose u hu hu' using fun m => (hs m).2.2 c hc
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => (hw.2 k (c k) (IsUnit.mk0 _ (hc k))).1
  have hn : ∀ k, ‖w ⟨k, c k⟩‖ ≠ 0 := fun k => norm_ne_zero_iff.2 (hc k)
  have hA : ∀ m, 0 < (A m).h w := fun m => (A m).pos w fun k => ⟨c k, hc k⟩
  have hP : ∀ a : K → ℤ, (∏ k, ‖w ⟨k, c k⟩‖ ^ a k) ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hn k)
  have hu0 : ∀ m, ‖u m‖ ≠ 0 := fun m h0 => by
    have := hu' m
    rw [h0, zero_mul] at this
    exact (mul_pos (hμ m) (hA m)).ne' this
  have hl : ∀ a : K → ℤ, Real.log (∏ k, ‖w ⟨k, c k⟩‖ ^ a k) = ∑ k, (a k : ℝ) * Real.log ‖w ⟨k, c k⟩‖ := fun a => by
    rw [Real.log_prod fun k _ => zpow_ne_zero _ (hn k)]
    simp only [Real.log_zpow]
  refine ⟨∏ m ∈ s, u m, ?_, ?_⟩
  · convert valAt_prod hz s fun m _ => hu m using 1
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_comm]
    have : ∀ k, ∏ m ∈ s, y ⟨k, c k⟩ ^ (A m).a k = (y ⟨k, c k⟩ ^ dy k)⁻¹ := fun k => by
      rw [Chg.prod_zpow_sum s (hy k), hdy, Pi.neg_apply, Finset.sum_apply, _root_.zpow_neg, inv_inv]
    simp only [this, Finset.prod_inv_distrib]
    rw [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · have h1 : ∀ m, Real.log ((A m).h w) =
        Real.log ‖u m‖ + ∑ k, ((A m).a k : ℝ) * Real.log ‖w ⟨k, c k⟩‖ - Real.log (μ m) := fun m => by
      have := congrArg Real.log (hu' m)
      rw [Real.log_mul (hμ m).ne' (hA m).ne', Real.log_mul (hu0 m) (hP _), hl] at this
      linarith
    rw [norm_prod, Real.log_prod fun m _ => hu0 m, hl, hdy]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.neg_apply, Finset.sum_apply, Int.cast_neg,
      Int.cast_sum, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := s)]
    ring
end SquareStatements.Sing
