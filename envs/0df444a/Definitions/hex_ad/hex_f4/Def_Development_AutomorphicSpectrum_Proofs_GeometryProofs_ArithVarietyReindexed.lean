-- Prove2me | Definitions.hex_ad.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexed
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexed
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:05:42.989798+00:00
-- url     : https://prove2.me/theorems/adf45481-52cb-5d93-b661-0c2ec51241c8
-- title:
--   Arith Variety Reindexed
-- statement:
--   Definitions and structural lemmas for Arith Variety Reindexed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyReindexed.lean

import Mathlib
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_c9.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGenFibreChartDeg
import Definitions.hex_33.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartScalingIndep
import Definitions.hex_f8.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PAdjoinIndepRelfinrank
import Definitions.hex_2c.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowOfMemCellSec
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Chg.GenFib
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
section Top
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω] [CharZero Ω]
end Top
section Gen
theorem exists_quot_of_mem_adjoin {L I : Type} [Field L] [CharZero L] (z : I → L) {c : L}
    (hc : c ∈ IntermediateField.adjoin ℚ (Set.range z)) :
    ∃ f g : MvPolynomial I ℤ, aeval z g ≠ 0 ∧ c = aeval z f / aeval z g := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨X p, 1, by simp, by simp⟩
  | algebraMap r =>
    refine ⟨C r.num, C (r.den : ℤ), by simp, ?_⟩
    simp [Rat.cast_def]
  | add x y _ _ hx hy =>
    obtain ⟨f₁, g₁, h₁, rfl⟩ := hx
    obtain ⟨f₂, g₂, h₂, rfl⟩ := hy
    refine ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, by simpa using ⟨h₁, h₂⟩, ?_⟩
    simp only [map_add, map_mul]
    field_simp
  | inv x _ hx =>
    obtain ⟨f, g, h, rfl⟩ := hx
    by_cases h0 : aeval z f = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨g, f, h0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f₁, g₁, h₁, rfl⟩ := hx
    obtain ⟨f₂, g₂, h₂, rfl⟩ := hy
    refine ⟨f₁ * f₂, g₁ * g₂, by simpa using ⟨h₁, h₂⟩, ?_⟩
    simp only [map_mul]
    field_simp
end Gen
section Point
variable {K : Type} {J : K → Type} {Ω : Type} [Field Ω]
def Fn (K Ω : Type) [Field Ω] : Type := FractionRing (MvPolynomial K Ω)
instance : Field (Fn K Ω) := inferInstanceAs (Field (FractionRing (MvPolynomial K Ω)))
def emb (K Ω : Type) [Field Ω] : MvPolynomial K Ω →+* Fn K Ω :=
  algebraMap (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω))
theorem emb_injective : Function.Injective (emb K Ω) :=
  IsFractionRing.injective (MvPolynomial K Ω) (FractionRing (MvPolynomial K Ω))
def cst (K Ω : Type) [Field Ω] : Ω →+* Fn K Ω := (emb K Ω).comp C
def tv (Ω : Type) [Field Ω] (k : K) : Fn K Ω := emb K Ω (X k)
instance [CharZero Ω] : CharZero (Fn K Ω) := charZero_of_injective_ringHom (cst K Ω).injective
def xPt (y : (Σ k, J k) → Ω) : (Σ k, J k) → Fn K Ω := fun p => cst K Ω (y p) * tv Ω p.1
variable [∀ k, Fintype (J k)] [Fintype K]
theorem aeval_xPt (y : (Σ k, J k) → Ω) (f : MRing J) :
    aeval (xPt y) f = emb K Ω (mConeMap y f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [mConeMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp [map_mul, hp, mConeMap, xPt, cst, tv]
theorem aeval_xPt_eq_zero_iff (y : (Σ k, J k) → Ω) (f : MRing J) :
    aeval (xPt y) f = 0 ↔ f ∈ mCoordIdeal y := by
  rw [aeval_xPt, map_eq_zero_iff _ emb_injective]
  rfl
end Point
section Model
variable {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)]
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω] [CharZero Ω]
abbrev imgField (y : (Σ k, J k) → Ω) (v : (Σ k, J₀ k) → Σ k, J k) : IntermediateField ℚ (Fn K Ω) :=
  IntermediateField.adjoin ℚ (Set.range fun p => xPt y (v p))
def imgPt (y : (Σ k, J k) → Ω) (v : (Σ k, J₀ k) → Σ k, J k) : (Σ k, J₀ k) → imgField y v :=
  fun p => ⟨xPt y (v p), IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩⟩
theorem coe_aeval_imgPt (y : (Σ k, J k) → Ω) (v : (Σ k, J₀ k) → Σ k, J k) (f : MRing J₀) :
    ((aeval (imgPt y v) f : imgField y v) : Fn K Ω) = aeval (fun p => xPt y (v p)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, MulMemClass.coe_mul, hp, aeval_X, imgPt]
def genFib (y : (Σ k, J k) → Ω) (v : (Σ k, J₀ k) → Σ k, J k) : GenFibre v (mCoordIdeal y) where
  Φ := imgField y v
  Φ' := Fn K Ω
  x := imgPt y v
  x' := xPt y
  ker_x := by
    ext f
    rw [RingHom.mem_ker]
    show _ ↔ rename v f ∈ mCoordIdeal y
    rw [← aeval_xPt_eq_zero_iff, aeval_rename, ← Subtype.coe_inj]
    exact (coe_aeval_imgPt y v f).symm ▸ Iff.rfl
  gen := by
    intro c
    obtain ⟨f, g, hg, e⟩ := exists_quot_of_mem_adjoin (fun p => xPt y (v p)) c.2
    refine ⟨f, g, ?_, ?_⟩
    · intro h0
      apply hg
      rw [← coe_aeval_imgPt, h0]
      rfl
    · apply Subtype.ext
      rw [IntermediateField.coe_div, coe_aeval_imgPt, coe_aeval_imgPt]
      exact e
  genericFibre_ker_target := by
    ext f
    rw [RingHom.mem_ker]
    exact aeval_xPt_eq_zero_iff y f
  compat := fun _ => rfl
end Model
section Degree
variable {K₀ : Type} {J₀ : K₀ → Type} {K : Type} {J : K → Type} {Ω₀ Ω : Type} [Field Ω₀] [Field Ω]
  [CharZero Ω₀] [CharZero Ω]
end Degree
end GlobalTheory.CompanionTheory.Ar.Chg.GenFib


