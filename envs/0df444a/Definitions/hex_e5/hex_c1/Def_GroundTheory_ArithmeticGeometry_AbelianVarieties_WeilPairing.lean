-- Prove2me | Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:07.848434+00:00
-- url     : https://prove2.me/theorems/e5c1c48a-9e44-4111-8fd9-678dcae5e56b
-- title:
--   Weil Pairing
-- statement:
--   Definitions and structural lemmas for Weil Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Theorems.hex_75.hex_0f.Thm_GroundTheory_Arith_Abelian_card_zsmul_eq_zero
import Theorems.hex_40.hex_69.Thm_GroundTheory_Arith_Abelian_divisorOf_mulPullback
import Theorems.hex_da.hex_a0.Thm_GroundTheory_Arith_Abelian_exists_algebraMap_eq_of_pow_eq
import Theorems.hex_9d.hex_d5.Thm_GroundTheory_Arith_Abelian_exists_algebraMap_mul_eq_of_divisorOf_eq
import Theorems.hex_1f.hex_15.Thm_GroundTheory_Arith_Abelian_exists_zsmul_eq
import Theorems.hex_87.hex_e5.Thm_GroundTheory_Arith_Abelian_mulPullbackDivisor_apply
import Theorems.hex_fc.hex_ce.Thm_GroundTheory_Arith_Abelian_mulPullback_algebraMap
import Theorems.hex_1c.hex_e7.Thm_GroundTheory_Arith_Abelian_mulPullback_ne_zero
import Theorems.hex_58.hex_40.Thm_GroundTheory_Arith_Abelian_translate_algebraMap
import Theorems.hex_2d.hex_0e.Thm_GroundTheory_Arith_Abelian_translate_mulPullback_of_zsmul_eq_zero
import Theorems.hex_f5.hex_3b.Thm_GroundTheory_Arith_Abelian_translate_translate
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some


set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine AddSubgroup
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
theorem divisorOf_pow {f : W.toAffine.FunctionField} (hf : f ≠ 0) (k : ℕ) :
    divisorOf W (f ^ k) = k • divisorOf W f := by
  induction k with
  | zero => rw [pow_zero, divisorOf_one, zero_smul]
  | succ k ih => rw [pow_succ, divisorOf_mul W (pow_ne_zero k hf) hf, ih, succ_nsmul]
def IsWeilData (n : ℕ) (T : W.toAffine.Point) (f g : W.toAffine.FunctionField) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ divisorOf W f = (n : ℤ) • (Finsupp.single T 1 - Finsupp.single 0 1) ∧
    ∃ hn : (n : ℤ) ≠ 0, mulPullback W n hn f = g ^ n
open Classical in

noncomputable def weilPairing (n : ℕ) (S T : W.toAffine.Point) : F :=
  if h : ∃ ζ : F, ∃ f g, IsWeilData W n T f g ∧ translate W S g = ι ζ * g then h.choose else 1
variable {W}
theorem IsWeilData.exists_translate_eq {n : ℕ} {T : W.toAffine.Point} {f g : W.toAffine.FunctionField}
    (h : IsWeilData W n T f g) {S : W.toAffine.Point} (hS : n • S = 0) :
    ∃ ζ : F, ζ ^ n = 1 ∧ translate W S g = ι ζ * g := by
  obtain ⟨hf, hg, -, hn0, hpull⟩ := h
  have hn : n ≠ 0 := by exact_mod_cast hn0
  have hS' : (n : ℤ) • S = 0 := by rw [natCast_zsmul]; exact hS
  have hpow : (translate W S g / g) ^ n = ι 1 := by
    rw [div_pow, ← map_pow, ← hpull, translate_mulPullback_of_zsmul_eq_zero W hn0 hS', hpull,
      div_self (pow_ne_zero n hg), map_one]
  obtain ⟨d, hd⟩ := exists_algebraMap_eq_of_pow_eq W hn hpow
  refine ⟨d, ?_, ?_⟩
  · apply (algebraMap F W.toAffine.FunctionField).injective
    rw [map_pow, hd, hpow, map_one]
  · rw [hd, div_mul_cancel₀ _ hg]
theorem IsWeilData.exists_eq_mul {n : ℕ} {T : W.toAffine.Point} {f g f' g' : W.toAffine.FunctionField}
    (h : IsWeilData W n T f g) (h' : IsWeilData W n T f' g') : ∃ d : F, g' = ι d * g := by
  obtain ⟨hf, hg, hdiv, hn0, hpull⟩ := h
  obtain ⟨hf', hg', hdiv', hn0', hpull'⟩ := h'
  have hn : n ≠ 0 := by exact_mod_cast hn0
  obtain ⟨c, -, hc⟩ := exists_algebraMap_mul_eq_of_divisorOf_eq W hf hf' (hdiv.trans hdiv'.symm)
  have hpow : (g' / g) ^ n = ι c := by
    rw [div_pow, ← hpull', ← hc, map_mul, mulPullback_algebraMap, hpull,
      mul_div_cancel_right₀ _ (pow_ne_zero n hg)]
  obtain ⟨d, hd⟩ := exists_algebraMap_eq_of_pow_eq W hn hpow
  exact ⟨d, by rw [hd, div_mul_cancel₀ _ hg]⟩
theorem translate_eq_weilPairing_mul {n : ℕ} {S T : W.toAffine.Point}
    {f g : W.toAffine.FunctionField} (hS : n • S = 0) (h : IsWeilData W n T f g) :
    translate W S g = ι (weilPairing W n S T) * g := by
  obtain ⟨ζ, -, hζ⟩ := h.exists_translate_eq hS
  have hex : ∃ ζ : F, ∃ f g, IsWeilData W n T f g ∧ translate W S g = ι ζ * g := ⟨ζ, f, g, h, hζ⟩
  classical
  rw [weilPairing, dif_pos hex]
  obtain ⟨f₀, g₀, h₀, hζ₀⟩ := hex.choose_spec
  obtain ⟨d, rfl⟩ := h₀.exists_eq_mul h
  rw [map_mul, translate_algebraMap, hζ₀]
  ring
theorem weilPairing_eq_of_translate_eq {n : ℕ} {S T : W.toAffine.Point}
    {f g : W.toAffine.FunctionField} (hS : n • S = 0) (h : IsWeilData W n T f g) {ζ : F}
    (hζ : translate W S g = ι ζ * g) : weilPairing W n S T = ζ := by
  have := (translate_eq_weilPairing_mul hS h).symm.trans hζ
  exact (algebraMap F W.toAffine.FunctionField).injective (mul_right_cancel₀ h.2.1 this)
variable (W)
theorem exists_isWeilData {n : ℕ} (hn : (n : F) ≠ 0) {T : W.toAffine.Point} (hT : n • T = 0) :
    ∃ f g, IsWeilData W n T f g := by
  classical
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn'
  have hnF : ((n : ℤ) : F) ≠ 0 := by exact_mod_cast hn
  have hT' : (n : ℤ) • T = 0 := by rw [natCast_zsmul]; exact hT

  obtain ⟨f, hf, hdivf⟩ := (exists_divisorOf_eq_iff W
    ((n : ℤ) • (Finsupp.single T 1 - Finsupp.single 0 1))).mpr ⟨by simp, by simp [hT]⟩

  obtain ⟨T', hT''⟩ := exists_zsmul_eq W hn0 T
  set K : Finset W.toAffine.Point := (finite_setOf_zsmul_eq W hnF 0).toFinset with hK
  have hmemK : ∀ R, R ∈ K ↔ (n : ℤ) • R = 0 := fun R => by simp [hK]
  have hcardK : K.card = n ^ 2 := by
    have h := card_zsmul_eq_zero W hnF
    rw [Int.natAbs_natCast] at h
    rw [← h, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun R => hmemK R)
  set D : CurveDivisor W := ∑ R ∈ K, (Finsupp.single (T' + R) 1 - Finsupp.single R 1) with hD
  have hDpull : D = mulPullbackDivisor W hnF (Finsupp.single T 1 - Finsupp.single 0 1) := by
    ext P
    rw [mulPullbackDivisor_apply, hD, Finsupp.finsetSum_apply]
    simp only [Finsupp.sub_apply, Finsupp.single_apply, Finset.sum_sub_distrib]
    have h1 : ∑ R ∈ K, (if T' + R = P then (1 : ℤ) else 0) =
        if (n : ℤ) • P = T then 1 else 0 := by
      have e : ∀ R, (T' + R = P) ↔ (R = P - T') := fun R => by
        constructor
        · rintro rfl; abel
        · rintro rfl; abel
      simp_rw [e]
      rw [Finset.sum_ite_eq' K (P - T') (fun _ => (1 : ℤ))]
      simp only [hmemK, zsmul_sub, hT'', sub_eq_zero]
    have h2 : ∑ R ∈ K, (if R = P then (1 : ℤ) else 0) = if (n : ℤ) • P = 0 then 1 else 0 := by
      rw [Finset.sum_ite_eq' K P (fun _ => (1 : ℤ))]
      simp only [hmemK]
    rw [h1, h2]
    simp only [eq_comm]
  have hdegD : divisorDegree W D = 0 := by
    rw [hD, map_sum]
    simp
  have hsumD : divisorSum W D = 0 := by
    rw [hD, map_sum]
    simp only [map_sub, divisorSum_single, one_smul, add_sub_cancel_right, Finset.sum_const,
      hcardK]
    have hT3 : n • T' = T := by rw [← natCast_zsmul]; exact hT''
    rw [pow_two, mul_nsmul, hT3, hT]
  obtain ⟨g₀, hg₀, hdivg₀⟩ := (exists_divisorOf_eq_iff W D).mpr ⟨hdegD, hsumD⟩

  have hdiv : divisorOf W (g₀ ^ n) = divisorOf W (mulPullback W n hn0 f) := by
    rw [divisorOf_pow W hg₀, divisorOf_mulPullback W hnF hn0 hf, hdivf, map_zsmul, ← hDpull,
      hdivg₀, natCast_zsmul]
  obtain ⟨c, hc0, hc⟩ := exists_algebraMap_mul_eq_of_divisorOf_eq W (pow_ne_zero n hg₀)
    (mulPullback_ne_zero W hn0 hf) hdiv
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn')
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow hn'] at hd
    exact hc0 hd.symm
  refine ⟨f, ι d * g₀, hf, mul_ne_zero ((map_ne_zero_iff _ (algebraMap F W.toAffine.FunctionField).injective).mpr hd0) hg₀, hdivf, hn0, ?_⟩
  rw [← hc, mul_pow, ← map_pow, hd]
variable {W}
theorem weilPairing_pow_eq_one {n : ℕ} (hn : (n : F) ≠ 0) {S T : W.toAffine.Point}
    (hS : n • S = 0) (hT : n • T = 0) : weilPairing W n S T ^ n = 1 := by
  obtain ⟨f, g, h⟩ := exists_isWeilData W hn hT
  obtain ⟨ζ, hζn, hζ⟩ := h.exists_translate_eq hS
  rw [weilPairing_eq_of_translate_eq hS h hζ, hζn]
theorem weilPairing_ne_zero {n : ℕ} (hn : (n : F) ≠ 0) {S T : W.toAffine.Point}
    (hS : n • S = 0) (hT : n • T = 0) : weilPairing W n S T ≠ 0 := by
  intro h0
  have h := weilPairing_pow_eq_one hn hS hT
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  rw [h0, zero_pow hn'] at h
  exact zero_ne_one h
theorem weilPairing_add_left {n : ℕ} (hn : (n : F) ≠ 0) {S₁ S₂ T : W.toAffine.Point}
    (hS₁ : n • S₁ = 0) (hS₂ : n • S₂ = 0) (hT : n • T = 0) :
    weilPairing W n (S₁ + S₂) T = weilPairing W n S₁ T * weilPairing W n S₂ T := by
  obtain ⟨f, g, h⟩ := exists_isWeilData W hn hT
  apply weilPairing_eq_of_translate_eq (by rw [nsmul_add, hS₁, hS₂, add_zero]) h
  rw [← translate_translate, translate_eq_weilPairing_mul hS₂ h, map_mul, translate_algebraMap,
    translate_eq_weilPairing_mul hS₁ h, map_mul]
  ring
theorem weilPairing_add_right {n : ℕ} (hn : (n : F) ≠ 0) {S T₁ T₂ : W.toAffine.Point}
    (hS : n • S = 0) (hT₁ : n • T₁ = 0) (hT₂ : n • T₂ = 0) :
    weilPairing W n S (T₁ + T₂) = weilPairing W n S T₁ * weilPairing W n S T₂ := by
  obtain ⟨f₁, g₁, h₁⟩ := exists_isWeilData W hn hT₁
  obtain ⟨f₂, g₂, h₂⟩ := exists_isWeilData W hn hT₂
  obtain ⟨hf₁, hg₁, hdiv₁, hn0, hpull₁⟩ := h₁
  obtain ⟨hf₂, hg₂, hdiv₂, hn0', hpull₂⟩ := h₂
  have hS' : (n : ℤ) • S = 0 := by rw [natCast_zsmul]; exact hS

  obtain ⟨k, hk, hdivk⟩ := (exists_divisorOf_eq_iff W (Finsupp.single (T₁ + T₂) 1 -
    Finsupp.single T₁ 1 - Finsupp.single T₂ 1 + Finsupp.single 0 1)).mpr
    ⟨by simp, by simp⟩
  have hdata : IsWeilData W n (T₁ + T₂) (f₁ * f₂ * k ^ n) (g₁ * g₂ * mulPullback W n hn0 k) := by
    refine ⟨mul_ne_zero (mul_ne_zero hf₁ hf₂) (pow_ne_zero n hk),
      mul_ne_zero (mul_ne_zero hg₁ hg₂) (mulPullback_ne_zero W hn0 hk), ?_, hn0, ?_⟩
    · rw [divisorOf_mul W (mul_ne_zero hf₁ hf₂) (pow_ne_zero n hk), divisorOf_mul W hf₁ hf₂,
        divisorOf_pow W hk, hdiv₁, hdiv₂, hdivk, ← natCast_zsmul]
      simp only [smul_sub, smul_add]
      abel
    · rw [map_mul, map_mul, map_pow, hpull₁, hpull₂, mul_pow, mul_pow]
  apply weilPairing_eq_of_translate_eq hS hdata
  rw [map_mul, map_mul, translate_eq_weilPairing_mul hS ⟨hf₁, hg₁, hdiv₁, hn0, hpull₁⟩,
    translate_eq_weilPairing_mul hS ⟨hf₂, hg₂, hdiv₂, hn0', hpull₂⟩,
    translate_mulPullback_of_zsmul_eq_zero W hn0 hS', map_mul]
  ring
noncomputable def weilPairingRoot {n : ℕ} (hn : (n : F) ≠ 0)
    (S T : torsionBy W.toAffine.Point n) : rootsOfUnity n F :=
  ⟨Units.mk0 (weilPairing W n S T)
      (weilPairing_ne_zero hn (torsionBy.nsmul_iff.mp S.2) (torsionBy.nsmul_iff.mp T.2)), by
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    exact weilPairing_pow_eq_one hn (torsionBy.nsmul_iff.mp S.2) (torsionBy.nsmul_iff.mp T.2)⟩
@[simp]
theorem coe_weilPairingRoot {n : ℕ} (hn : (n : F) ≠ 0) (S T : torsionBy W.toAffine.Point n) :
    ((weilPairingRoot hn S T : Fˣ) : F) = weilPairing W n S T :=
  rfl
theorem weilPairingRoot_add_left {n : ℕ} (hn : (n : F) ≠ 0) (S₁ S₂ T : torsionBy W.toAffine.Point n) :
    weilPairingRoot hn (S₁ + S₂) T = weilPairingRoot hn S₁ T * weilPairingRoot hn S₂ T := by
  apply Subtype.ext
  apply Units.ext
  change weilPairing W n ((S₁ + S₂ : torsionBy W.toAffine.Point n) : W.toAffine.Point) T =
    weilPairing W n S₁ T * weilPairing W n S₂ T
  rw [AddSubgroup.coe_add]
  exact weilPairing_add_left hn (torsionBy.nsmul_iff.mp S₁.2) (torsionBy.nsmul_iff.mp S₂.2)
    (torsionBy.nsmul_iff.mp T.2)
theorem weilPairingRoot_add_right {n : ℕ} (hn : (n : F) ≠ 0) (S T₁ T₂ : torsionBy W.toAffine.Point n) :
    weilPairingRoot hn S (T₁ + T₂) = weilPairingRoot hn S T₁ * weilPairingRoot hn S T₂ := by
  apply Subtype.ext
  apply Units.ext
  change weilPairing W n S ((T₁ + T₂ : torsionBy W.toAffine.Point n) : W.toAffine.Point) =
    weilPairing W n S T₁ * weilPairing W n S T₂
  rw [AddSubgroup.coe_add]
  exact weilPairing_add_right hn (torsionBy.nsmul_iff.mp S.2) (torsionBy.nsmul_iff.mp T₁.2)
    (torsionBy.nsmul_iff.mp T₂.2)
noncomputable def weilPairingHom {n : ℕ} (hn : (n : F) ≠ 0) :
    torsionBy W.toAffine.Point n →+ torsionBy W.toAffine.Point n →+ Additive (rootsOfUnity n F) :=
  AddMonoidHom.mk' (fun S => AddMonoidHom.mk' (fun T => Additive.ofMul (weilPairingRoot hn S T))
      fun T₁ T₂ => by rw [weilPairingRoot_add_right]; rfl)
    fun S₁ S₂ => AddMonoidHom.ext fun T => by
      change Additive.ofMul (weilPairingRoot hn (S₁ + S₂) T) =
        Additive.ofMul (weilPairingRoot hn S₁ T) + Additive.ofMul (weilPairingRoot hn S₂ T)
      rw [weilPairingRoot_add_left]
      rfl
end GroundTheory.Arith.Abelian


