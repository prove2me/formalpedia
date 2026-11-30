-- Prove2me | Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
-- name    : Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:01:37.681457+00:00
-- url     : https://prove2.me/theorems/601a1839-f6f4-57a2-aad6-353a699dcfd2
-- title:
--   Is Empty Cm Lat Zero
-- statement:
--   Definitions and structural lemmas for Is Empty Cm Lat Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/IsEmptyCmLatZero.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_12.hex_2c.Thm_GlobalTheory_HostModel_unramified_of_isCoprime
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_IsSymplecticBasis_bijective
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_fd.hex_47.Thm_GlobalTheory_PureType_lat_eq_top
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk


set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
namespace GlobalTheory.CM.LatModel
section General
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem baseChange_neg_apply (D : Datum H) (x y : ℝ ⊗[ℤ] D.La) :
    (-D.EF).baseChange ℝ x y = -D.EF.baseChange ℝ x y := by
  induction x with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; ring
  | tmul r a =>
    induction y with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]; ring
    | tmul s b => simp
def negDatum (D : Datum H) : Datum H where
  La := D.La
  fin := D.fin
  proj := D.proj
  EF := -D.EF
  alt x := by simp [D.alt]
  unimod := by
    have : (⇑(-D.EF) : D.La → _) = (fun f => -f) ∘ D.EF := rfl
    rw [this]
    exact neg_involutive.bijective.comp D.unimod
  adj a x y := by simp [D.adj]
  p := D.q
  q := D.p
  rank := by rw [D.rank, add_comm]
  dom := by
    obtain ⟨J, h1, h2, h3, h4⟩ := D.dom
    refine ⟨-J, fun x => by simp [h1], fun x y => ?_, fun x hx => ?_, fun a A t hA ht => ?_⟩
    · simp [baseChange_neg_apply, h2]
    · simpa [baseChange_neg_apply] using h3 x hx
    · obtain ⟨e1, e2, e3⟩ := h4 a A (starRingEnd ℂ t) hA (by
        rw [ht, map_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp [add_comm])
      refine ⟨by rw [LinearMap.neg_comp, LinearMap.comp_neg, e1], by simpa using e2, ?_⟩
      rw [LinearMap.neg_comp, map_neg, e3]
      simp
def selfLat {D : Datum H} (hp : D.p = 1) (hq : D.q = 0) {g : ℕ} {ty : Fin g → (E →+* ℂ)}
    {Pe : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty Pe) (hty : IsTypeFn H 1 0 ty) : CMLat hP 1 0 where
  D₁ b := match b with
    | true => D
    | false => negDatum D
  sigP := ⟨hp, hq⟩
  sigM := ⟨hq, hp⟩
  f j := match j with
    | .inl _ => LinearMap.id
    | .inr k => k.elim0
  pure j a := match j, a with
    | .inl _, a => by
      have := PureType.lat_eq_top hP hty
      simp [this]
    | .inr k, _ => k.elim0
  hh _ := 1
  form j a b := match j, a, b with
    | .inl _, a, b => by rw [one_smul]; rfl
    | .inr k, _, _ => k.elim0
  span := ⟨1, one_pos, fun a => ⟨fun j => match j with
    | .inl _ => a
    | .inr k => k.elim0, by simp; rfl⟩⟩
def selfLatNeg {D : Datum H} (hp : D.p = 1) (hq : D.q = 0) {g : ℕ} {ty : Fin g → (E →+* ℂ)}
    {Pe : (negDatum D).La →+ (Fin g → ℂ)} (hP : IsPeriod (negDatum D) ty Pe) (hty : IsTypeFn H 0 1 ty) :
    CMLat hP 0 1 where
  D₁ b := match b with
    | true => D
    | false => negDatum D
  sigP := ⟨hp, hq⟩
  sigM := ⟨hq, hp⟩
  f j := match j with
    | .inl k => k.elim0
    | .inr _ => LinearMap.id
  pure j a := match j, a with
    | .inl k, _ => k.elim0
    | .inr _, a => fun j hj => by
      exfalso
      have h2 : ty j (H.rt : E) ^ 2 = H.rt0 ^ 2 := by
        rw [← map_pow, HostModel.coe_sq_eq_neg H.rt_sq, H.sqrt_neg_disc_sq, map_neg, map_natCast]
      have h3 := (sq_eq_sq_iff_eq_or_eq_neg.1 h2).resolve_right (by simpa using hj)
      have : Nonempty {i // ty i = ty j} := ⟨⟨j, rfl⟩⟩
      exact absurd ((hty (ty j)).1 h3) Nat.card_pos.ne'
  hh _ := 1
  form j a b := match j, a, b with
    | .inl k, _, _ => k.elim0
    | .inr _, a, b => by rw [one_smul]; rfl
  span := ⟨1, one_pos, fun a => ⟨fun j => match j with
    | .inl k => k.elim0
    | .inr _ => a, by simp; rfl⟩⟩
end General
abbrev CyclotomicFieldTwentyEight : Type := CyclotomicField 28 ℚ
instance isCyclotomicExtension_cyclotomicField28 : IsCyclotomicExtension {28} ℚ CyclotomicFieldTwentyEight := CyclotomicField.isCyclotomicExtension 28 ℚ
instance isCMField_cyclotomicField28 : IsCMField CyclotomicFieldTwentyEight := IsCyclotomicExtension.Rat.isCMField CyclotomicFieldTwentyEight (S := {28}) ⟨28, rfl, by norm_num⟩
theorem zeta_prim : IsPrimitiveRoot (IsCyclotomicExtension.zeta 28 ℚ CyclotomicFieldTwentyEight) 28 := IsCyclotomicExtension.zeta_spec 28 ℚ CyclotomicFieldTwentyEight
def z : 𝓞 CyclotomicFieldTwentyEight := zeta_prim.toInteger
theorem z_prim : IsPrimitiveRoot z 28 := zeta_prim.toInteger_isPrimitiveRoot
theorem z_pow_14 : z ^ 14 = -1 :=
  (z_prim.pow (by norm_num) (by norm_num : 28 = 14 * 2)).eq_neg_one_of_two_right
theorem z_root : z ^ 12 - z ^ 10 + z ^ 8 - z ^ 6 + z ^ 4 - z ^ 2 + 1 = 0 := by
  have h : IsPrimitiveRoot (z ^ 4) 7 := z_prim.pow (by norm_num) (by norm_num)
  have h2 := h.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  linear_combination h2 - (z ^ 2 + z ^ 6 + z ^ 10) * z_pow_14
def half : 𝓞 CyclotomicFieldTwentyEight := 1 - z ^ 2 + z ^ 4 + z ^ 8
theorem half_sq : half ^ 2 - half + 2 = 0 := by
  unfold half
  linear_combination 2 * z_root + z ^ 2 * z_pow_14
theorem rt_sq : (2 * half - 1) ^ 2 = -((7 : ℕ) : 𝓞 CyclotomicFieldTwentyEight) := by
  push_cast
  linear_combination 4 * half_sq
theorem unram : Algebra.Unramified (𝓞 (maximalRealSubfield CyclotomicFieldTwentyEight)) (𝓞 CyclotomicFieldTwentyEight) := by
  apply HostModel.unramified_of_isCoprime half (z ^ 7)
  have h1 : (z ^ 7) ^ 2 = -((1 : ℕ) : 𝓞 CyclotomicFieldTwentyEight) := by push_cast; linear_combination z_pow_14
  have h2 : IsCMField.ringOfIntegersComplexConj CyclotomicFieldTwentyEight (z ^ 7) = -z ^ 7 :=
    RingOfIntegers.ext (HostModel.complexConj_eq_neg_of_sq_eq_neg (HostModel.coe_sq_eq_neg h1))
  rw [HostModel.sub_complexConj_eq_of_two_mul rt_sq (by ring), h2]
  exact ⟨-(2 * half - 1), 3 * z ^ 7, by linear_combination -4 * half_sq + 6 * z_pow_14⟩
def host : Host CyclotomicFieldTwentyEight where
  d := 7
  d_mod := by norm_num
  d_prime := by norm_num
  rt := 2 * half - 1
  rt_sq := rt_sq
  w0 := half
  two_weight_eq_one_add_root := by ring
  bar := (IsCMField.ringOfIntegersComplexConj CyclotomicFieldTwentyEight).toRingEquiv
  bar_eq _ := rfl
  unram := unram
  rt0 := Complex.I * (Real.sqrt 7 : ℝ)
  sqrt_neg_disc_sq := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    ring
def dd : 𝓞 CyclotomicFieldTwentyEight := 12 * z ^ 11 - 10 * z ^ 9 + 8 * z ^ 7 - 6 * z ^ 5 + 4 * z ^ 3 - 2 * z
def bt : 𝓞 CyclotomicFieldTwentyEight := (1 + z ^ 7) * (1 - z ^ 4)
section Mixed
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end Mixed
end GlobalTheory.CM.LatModel


