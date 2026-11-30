-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Chg.Ratio.cmpVal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:35:53.298145+00:00
-- url     : https://prove2.me/submissions/8dec7af2-ee85-4ece-9b54-531bdaa64fa0

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_b3.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DegreeReindexedCoords
import Theorems.hex_e0.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Chg_Ratio_valAt_prod_zpow
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.Ratio
open MvPolynomial
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {J₀ : K₀ → Type} {J : K → Type} [∀ k, Fintype (J₀ k)]
  [∀ k, Fintype (J k)] {Ω Ω₀ : Type} [Field Ω] [Field Ω₀]
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {z : Spec (CommRingCat.of ℂ) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Chg.Ratio
theorem _root_.solution {i : Ω₀ →+* Ω} {y₀ : (Σ k, J₀ k) → Ω₀} {y : (Σ k, J k) → Ω} {bk : K₀ → K}
    {bx : ∀ k, J₀ k ≃ J (bk k)} {a : K → ℤ} {a₀ : K₀ → ℤ} {e : Ω} {e₀ : Ω₀} {w : (Σ k, J k) → ℂ}
    (hy : ∀ k a, y ⟨bk k, bx k a⟩ = i (y₀ ⟨k, a⟩)) (hz : genPt ξ ⤳ centre z) (hw : CoordsAt ξ y z w)
    {c c' : (k : K) → J k} {c₀ c₀' : (k : K₀) → J₀ k} (h1 : ∀ k, w ⟨k, c k⟩ ≠ 0) (h1' : ∀ k, w ⟨k, c' k⟩ ≠ 0)
    (h2 : ∀ k, w (blkV bk bx ⟨k, c₀ k⟩) ≠ 0) (h2' : ∀ k, w (blkV bk bx ⟨k, c₀' k⟩) ≠ 0) {u u' : ℂ}
    (hu : ValAt ξ z (cmpFn i y₀ y a a₀ e e₀ c c₀) u) (hu' : ValAt ξ z (cmpFn i y₀ y a a₀ e e₀ c' c₀') u') :
    cmpVal bk bx a a₀ w c c₀ u = cmpVal bk bx a a₀ w c' c₀' u' := by
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => (hw.2 k (c k) (IsUnit.mk0 _ (h1 k))).1
  have hyc' : ∀ k, y ⟨k, c' k⟩ ≠ 0 := fun k => (hw.2 k (c' k) (IsUnit.mk0 _ (h1' k))).1
  have hyv : ∀ k, y (blkV bk bx ⟨k, c₀ k⟩) ≠ 0 := fun k => (hw.2 (bk k) (bx k (c₀ k)) (IsUnit.mk0 _ (h2 k))).1
  have hyv' : ∀ k, y (blkV bk bx ⟨k, c₀' k⟩) ≠ 0 := fun k => (hw.2 (bk k) (bx k (c₀' k)) (IsUnit.mk0 _ (h2' k))).1
  choose r hr hr' using fun k => (hw.2 k (c' k) (IsUnit.mk0 _ (h1' k))).2 (c k)
  choose q hq hq' using fun k => (hw.2 (bk k) (bx k (c₀ k)) (IsUnit.mk0 _ (h2 k))).2 (bx k (c₀' k))
  have hr0 : ∀ k, r k ≠ 0 := fun k h => h1 k (by rw [hr', h, zero_mul])
  have hq0 : ∀ k, q k ≠ 0 := fun k h => h2' k (by
    show w ⟨bk k, bx k (c₀' k)⟩ = 0
    rw [hq', h, zero_mul])
  have e1 := valAt_prod_zpow hz hr hr0 a
  have e2 := valAt_prod_zpow hz hq hq0 a₀
  have hM : ∀ c₁ : (k : K₀) → J₀ k, i (∏ k, y₀ ⟨k, c₁ k⟩ ^ a₀ k) = ∏ k, y (blkV bk bx ⟨k, c₁ k⟩) ^ a₀ k := by
    intro c₁
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_zpow₀]
    show _ = y ⟨bk k, bx k (c₁ k)⟩ ^ a₀ k
    rw [hy]
  have key : cmpFn i y₀ y a a₀ e e₀ c' c₀' = cmpFn i y₀ y a a₀ e e₀ c c₀ *
      (∏ k, (y ⟨bk k, bx k (c₀' k)⟩ / y ⟨bk k, bx k (c₀ k)⟩) ^ a₀ k) *
      ∏ k, (y ⟨k, c k⟩ / y ⟨k, c' k⟩) ^ a k := by
    simp only [cmpFn, map_mul, hM, div_zpow, Finset.prod_div_distrib]
    have n1 : (∏ k, y ⟨k, c k⟩ ^ a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hyc k)
    have n2 : (∏ k, y ⟨k, c' k⟩ ^ a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hyc' k)
    have n3 : (∏ k, y ⟨bk k, bx k (c₀ k)⟩ ^ a₀ k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hyv k)
    have e3 : ∀ c₁ : (k : K₀) → J₀ k, (∏ k, y (blkV bk bx ⟨k, c₁ k⟩) ^ a₀ k) = ∏ k, y ⟨bk k, bx k (c₁ k)⟩ ^ a₀ k :=
      fun _ => rfl
    rw [e3, e3]
    by_cases he : e = 0
    · simp [he]
    · field_simp
  have hu2 := CxVal.unique hu' (key ▸ CxVal.mul (CxVal.mul hu e2) e1)
  have w1 : (∏ k, w ⟨k, c k⟩ ^ a k) = (∏ k, r k ^ a k) * ∏ k, w ⟨k, c' k⟩ ^ a k := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by rw [hr' k, mul_zpow]
  have w2 : (∏ k, w (blkV bk bx ⟨k, c₀' k⟩) ^ a₀ k) =
      (∏ k, q k ^ a₀ k) * ∏ k, w (blkV bk bx ⟨k, c₀ k⟩) ^ a₀ k := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    show w ⟨bk k, bx k (c₀' k)⟩ ^ a₀ k = _
    rw [hq' k, mul_zpow]
    rfl
  have n4 : (∏ k, w (blkV bk bx ⟨k, c₀ k⟩) ^ a₀ k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (h2 k)
  have n5 : (∏ k, q k ^ a₀ k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hq0 k)
  simp only [cmpVal]
  rw [w1, w2, hu2]
  field_simp
end GlobalTheory.CompanionTheory.Ar.Chg.Ratio
