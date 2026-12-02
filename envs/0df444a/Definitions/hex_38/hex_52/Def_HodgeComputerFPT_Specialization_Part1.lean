-- Prove2me | Definitions.hex_38.hex_52.Def_HodgeComputerFPT_Specialization_Part1
-- name    : HodgeComputerFPT_Specialization_Part1
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:01:21.583726+00:00
-- url     : https://prove2.me/theorems/3852a0ef-57f0-53ed-a60a-948745f85cdf
-- title:
--   HodgeComputer definitions: Specialization Part1
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Specialization_Part1` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptSpecialization.lean

import Definitions.hex_8b.hex_ec.Def_HodgeComputerFPT_Suspension
import Definitions.hex_20.hex_96.Def_HodgeComputerFormal_FiniteDiff
import Definitions.hex_68.hex_80.Def_HodgeComputerFormal_Algebra
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

namespace FptSpecialization

open MvPolynomial HoldoutConstruction FptSuspension
open scoped BigOperators

abbrev CoreRat := FractionRing CorePoly
abbrev PolyS := Polynomial CorePoly
abbrev RatS := FractionRing PolyS

/-- Build a `ℤ`-derivation for any `Algebra ℤ R` instance from an additive map with Leibniz rule. -/
def mkIntDeriv {R : Type*} [CommRing R] [Algebra ℤ R]
    (f : R →+ R) (h1 : f 1 = 0) (hleib : ∀ a b, f (a * b) = a • f b + b • f a) :
    Derivation ℤ R R where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun n x => by
    rw [Algebra.smul_def, eq_intCast, ← zsmul_eq_mul, map_zsmul, RingHom.id_apply]
  map_one_eq_zero' := h1
  leibniz' := hleib

/-- Re-tag a `ℤ`-derivation between any two `Algebra ℤ R` instances. -/
def retagIntDeriv {R : Type*} [CommRing R] {i1 i2 : Algebra ℤ R}
    (D : @Derivation ℤ R R _ _ _ i1 _ _) : @Derivation ℤ R R _ _ _ i2 _ _ :=
  let _ : Algebra ℤ R := i1
  @mkIntDeriv R _ i2
    { toFun := D, map_zero' := D.map_zero, map_add' := D.map_add }
    D.map_one_eq_zero D.leibniz

/-- Partial derivative `∂_{z_i}` on `CorePoly` packaged with `Ring.toIntAlgebra CorePoly`. -/
def corePartialDeriv (i : Fin 4) :
    @Derivation ℤ CorePoly CorePoly _ _ _ (Ring.toIntAlgebra CorePoly) _ _ :=
  @retagIntDeriv CorePoly _ _ (Ring.toIntAlgebra CorePoly) (integerPartial (R := ℂ) i)

theorem corePartialDeriv_apply (i : Fin 4) (p : CorePoly) :
    corePartialDeriv i p = pderiv i p := rfl

/-- Spatial partial derivation `∂_{z_i}` extended coefficientwise to `(ℂ[z])[s]`,
packaged with `Ring.toIntAlgebra PolyS`. -/
def polySpatialDeriv (i : Fin 4) :
    @Derivation ℤ PolyS PolyS _ _ _ (Ring.toIntAlgebra PolyS) _ _ :=
  @retagIntDeriv PolyS _ _ (Ring.toIntAlgebra PolyS)
    (coefficientPolynomialDerivation (integerPartial (R := ℂ) i))

theorem polySpatialDeriv_coeff (i : Fin 4) (p : PolyS) (n : ℕ) :
    (polySpatialDeriv i p).coeff n = pderiv i (p.coeff n) := rfl

theorem polySpatialDeriv_C (i : Fin 4) (a : CorePoly) :
    polySpatialDeriv i (Polynomial.C a) = Polynomial.C (pderiv i a) :=
  coefficientPolynomialDerivation_C (integerPartial (R := ℂ) i) a

theorem polySpatialDeriv_X (i : Fin 4) :
    polySpatialDeriv i (Polynomial.X : PolyS) = 0 :=
  coefficientPolynomialDerivation_X (integerPartial (R := ℂ) i)

/-- Parameter derivation `∂_s` on `(ℂ[z])[s]`, packaged with `Ring.toIntAlgebra PolyS`. -/
def polyTimeDeriv :
    @Derivation ℤ PolyS PolyS _ _ _ (Ring.toIntAlgebra PolyS) _ _ :=
  @retagIntDeriv PolyS _ _ (Ring.toIntAlgebra PolyS) (timePolynomialDerivation (E := CorePoly))

theorem polyTimeDeriv_apply (p : PolyS) : polyTimeDeriv p = p.derivative := rfl

theorem polyTime_spatial_commute (i : Fin 4) :
    Function.Commute polyTimeDeriv (polySpatialDeriv i) :=
  time_coefficientPolynomialDerivation_commute (integerPartial (R := ℂ) i)

/-- Spatial partial derivation `∂_{z_i}` on `Frac((ℂ[z])[s])` (default `Algebra ℤ RatS`). -/
def ratSpatialDeriv (i : Fin 4) : Derivation ℤ RatS RatS :=
  retagIntDeriv (i1 := Ring.toIntAlgebra RatS)
    (extendRingDerivation (P := PolyS) (L := RatS) (polySpatialDeriv i))

/-- Parameter derivation `∂_s` on `Frac((ℂ[z])[s])` (default `Algebra ℤ RatS`). -/
def ratTimeDeriv : Derivation ℤ RatS RatS :=
  retagIntDeriv (i1 := Ring.toIntAlgebra RatS)
    (extendRingDerivation (P := PolyS) (L := RatS) polyTimeDeriv)

/-- Spatial partial derivation `∂_{z_i}` on `ℂ(z) = Frac(ℂ[z])` (default `Algebra ℤ CoreRat`). -/
def coreRatDeriv (i : Fin 4) : Derivation ℤ CoreRat CoreRat :=
  retagIntDeriv (i1 := Ring.toIntAlgebra CoreRat)
    (extendRingDerivation (P := CorePoly) (L := CoreRat) (corePartialDeriv i))

theorem ratTimeDeriv_commute_spatial (i : Fin 4) (x : RatS) :
    ratTimeDeriv (ratSpatialDeriv i x) = ratSpatialDeriv i (ratTimeDeriv x) :=
  extendRingDerivation_commute (P := PolyS) (L := RatS) polyTimeDeriv (polySpatialDeriv i)
    (polyTime_spatial_commute i) x

theorem ratSpatialDeriv_algebraMap (i : Fin 4) (p : PolyS) :
    ratSpatialDeriv i (algebraMap PolyS RatS p) = algebraMap PolyS RatS (polySpatialDeriv i p) :=
  extendRingDerivation_apply (P := PolyS) (L := RatS) (polySpatialDeriv i) p

theorem ratTimeDeriv_algebraMap (p : PolyS) :
    ratTimeDeriv (algebraMap PolyS RatS p) = algebraMap PolyS RatS p.derivative :=
  extendRingDerivation_apply (P := PolyS) (L := RatS) polyTimeDeriv p

theorem coreRatDeriv_algebraMap (i : Fin 4) (p : CorePoly) :
    coreRatDeriv i (algebraMap CorePoly CoreRat p) = algebraMap CorePoly CoreRat (pderiv i p) :=
  extendRingDerivation_apply (P := CorePoly) (L := CoreRat) (corePartialDeriv i) p

/-- Quotient rule for any `ℤ`-derivation on a field `F`. -/
theorem fieldDeriv_div {F : Type*} [Field F] {instA : Algebra ℤ F}
    (D : @Derivation ℤ F F _ _ _ instA _ _) (x y : F) (hy : y ≠ 0) :
    D (x / y) = (D x * y - x * D y) / y ^ 2 := by
  have h1 := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy] at h1
  simp only [smul_eq_mul] at h1
  have h2 : D x * y = x * D y + y ^ 2 * D (x / y) := by
    have hmul := congrArg (y * ·) h1
    rw [mul_add, show y * (x / y * D y) = (y * (x / y)) * D y by ring,
      mul_div_cancel₀ x hy] at hmul
    linear_combination hmul
  rw [eq_div_iff (pow_ne_zero 2 hy)]
  linear_combination -h2

/-- Twisted divergence operator `D_H(W) = ∑ ∂_i W_i - (5/3) * (∑ W_i ∂_i H) / H` on `Frac((ℂ[z])[s])`. -/
def twistedDivS (H : RatS) (W : Fin 4 → RatS) : RatS :=
  (∑ i : Fin 4, ratSpatialDeriv i (W i)) -
    ((5 : RatS) / 3) * (∑ i : Fin 4, W i * ratSpatialDeriv i H) / H

/-- Twisted parameter connection `∇_s(f) = ∂_s f - (5/3) * (∂_s H / H) * f` on `Frac((ℂ[z])[s])`. -/
def twistedNablaS (H : RatS) (f : RatS) : RatS :=
  ratTimeDeriv f - ((5 : RatS) / 3) * (ratTimeDeriv H / H) * f

/-- Twisted divergence operator `D_{H0}(W)` on `ℂ(z)`. -/
def twistedDivCore (H0 : CoreRat) (W : Fin 4 → CoreRat) : CoreRat :=
  (∑ i : Fin 4, coreRatDeriv i (W i)) -
    ((5 : CoreRat) / 3) * (∑ i : Fin 4, W i * coreRatDeriv i H0) / H0

theorem twistedNablaS_add (H f g : RatS) :
    twistedNablaS H (f + g) = twistedNablaS H f + twistedNablaS H g := by
  unfold twistedNablaS
  rw [map_add]
  ring

theorem twistedNablaS_mul (H a f : RatS) :
    twistedNablaS H (a * f) = ratTimeDeriv a * f + a * twistedNablaS H f := by
  unfold twistedNablaS
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

theorem polySpatialDeriv_X_pow (i : Fin 4) (m : ℕ) :
    polySpatialDeriv i (Polynomial.X ^ m : PolyS) = 0 := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact (polySpatialDeriv i).map_one_eq_zero
  | succ m ih =>
    rw [pow_succ, (polySpatialDeriv i).leibniz, ih, polySpatialDeriv_X]
    simp only [smul_eq_mul, mul_zero, add_zero]

theorem deriv_natCast_zero {R : Type*} [CommRing R] {instA : Algebra ℤ R}
    (D : @Derivation ℤ R R _ _ _ instA _ _) (n : ℕ) : D (n : R) = 0 := by
  have h : (n : R) = n • (1 : R) := by rw [nsmul_eq_mul, mul_one]
  rw [h, map_nsmul, D.map_one_eq_zero, smul_zero]

theorem deriv_five_div_three {F : Type*} [Field F] {instA : Algebra ℤ F}
    (D : @Derivation ℤ F F _ _ _ instA _ _) (h3 : (3 : F) ≠ 0) : D ((5 : F) / 3) = 0 := by
  have h5 : D (5 : F) = 0 := by
    rw [show (5 : F) = ((5 : ℕ) : F) by norm_num]
    exact deriv_natCast_zero D 5
  have hd3 : D (3 : F) = 0 := by
    rw [show (3 : F) = ((3 : ℕ) : F) by norm_num]
    exact deriv_natCast_zero D 3
  rw [fieldDeriv_div D 5 3 h3, h5, hd3]
  ring

theorem div_add_div_field {F : Type*} [Field F]
    (a1 b1 a2 b2 : F) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) :
    a1 / b1 + a2 / b2 = (a1 * b2 + a2 * b1) / (b1 * b2) := by
  field_simp [hb1, hb2]

theorem div_sub_div_field {F : Type*} [Field F]
    (a1 b1 a2 b2 : F) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) :
    a1 / b1 - a2 / b2 = (a1 * b2 - a2 * b1) / (b1 * b2) := by
  field_simp [hb1, hb2]

theorem frac4_0 {F : Type*} [Field F] (a b0 b1 b2 b3 : F)
    (h0 : b0 ≠ 0) (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) (h3 : b3 ≠ 0) :
    a / b0 = a * (b1 * b2 * b3) / (b0 * b1 * b2 * b3) := by
  field_simp [h0, h1, h2, h3]

theorem frac4_1 {F : Type*} [Field F] (a b0 b1 b2 b3 : F)
    (h0 : b0 ≠ 0) (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) (h3 : b3 ≠ 0) :
    a / b1 = a * (b0 * b2 * b3) / (b0 * b1 * b2 * b3) := by
  field_simp [h0, h1, h2, h3]

theorem frac4_2 {F : Type*} [Field F] (a b0 b1 b2 b3 : F)
    (h0 : b0 ≠ 0) (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) (h3 : b3 ≠ 0) :
    a / b2 = a * (b0 * b1 * b3) / (b0 * b1 * b2 * b3) := by
  field_simp [h0, h1, h2, h3]

theorem frac4_3 {F : Type*} [Field F] (a b0 b1 b2 b3 : F)
    (h0 : b0 ≠ 0) (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) (h3 : b3 ≠ 0) :
    a / b3 = a * (b0 * b1 * b2) / (b0 * b1 * b2 * b3) := by
  field_simp [h0, h1, h2, h3]

theorem clear_twisted_div_field {F : Type*} [Field F]
    (H G d e A : F) (hH : H ≠ 0) (hG : G ≠ 0) (h3 : (3 : F) ≠ 0)
    (h : d / G ^ 2 - (5 : F) / 3 * (e / G) / H = A) :
    3 * H * d - 5 * G * e = 3 * H * G ^ 2 * A := by
  field_simp [hH, hG, h3] at h
  linear_combination h

theorem twisted_div_of_cleared_field {F : Type*} [Field F]
    (H G d e A : F) (hH : H ≠ 0) (hG : G ≠ 0) (h3 : (3 : F) ≠ 0)
    (h : 3 * H * d - 5 * G * e = 3 * H * G ^ 2 * A) :
    d / G ^ 2 - (5 : F) / 3 * (e / G) / H = A := by
  field_simp [hH, hG, h3]
  linear_combination h

theorem clear_generic_twisted_div_field {F : Type*} [Field F]
    (H G d e A : F) (hH : H ≠ 0) (hG : G ≠ 0) (h3 : (3 : F) ≠ 0)
    (h : d / G ^ 2 - (5 : F) / (3 * H) * (e / G) = A) :
    3 * H * d - 5 * G * e = 3 * H * G ^ 2 * A := by
  field_simp [hH, hG, h3] at h
  linear_combination h

theorem homogRec_step_field {F : Type*} [Field F]
    (G G' P P' : F) (k : ℕ) (hG : G ≠ 0) :
    (P' * G ^ (k + 1) - P * (((k + 1 : ℕ) : F) * G ^ k * G')) / (G ^ (k + 1)) ^ 2 =
      (G * P' - ((k + 1 : ℕ) : F) * P * G') / G ^ (k + 1 + 1) := by
  have h1 : G ^ (k + 1) = G ^ k * G := pow_succ G k
  have h2 : G ^ (k + 1 + 1) = G ^ k * G ^ 2 := by rw [pow_succ, pow_succ]; ring
  rw [h1, h2]
  field_simp [hG, pow_ne_zero k hG]

theorem mul_prod_div_field {F : Type*} [Field F] (a b c : F) (ha : a ≠ 0) :
    a * b * (c / a) = c * b := by
  field_simp [ha]

theorem algebraMap_polyS_ne_zero {b : PolyS} (hb : b.coeff 0 ≠ 0) :
    algebraMap PolyS RatS b ≠ 0 := by
  intro h
  have hb0 : b = 0 := IsFractionRing.injective PolyS RatS (by simpa using h)
  exact hb (by simp [hb0])

theorem algebraMap_core_ne_zero {c : CorePoly} (hc : c ≠ 0) :
    algebraMap CorePoly CoreRat c ≠ 0 := by
  intro h
  exact hc (IsFractionRing.injective CorePoly CoreRat (by simpa using h))

theorem three_ne_zero_corePoly : (3 : CorePoly) ≠ 0 := by
  rw [show (3 : CorePoly) = C (3 : ℂ) from (map_ofNat C 3).symm]
  exact C_ne_zero.mpr (by norm_num)

theorem three_ne_zero_coreRat : (3 : CoreRat) ≠ 0 := by
  rw [show (3 : CoreRat) = algebraMap CorePoly CoreRat 3 from (map_ofNat _ 3).symm]
  exact algebraMap_core_ne_zero three_ne_zero_corePoly

theorem three_ne_zero_ratS : (3 : RatS) ≠ 0 := by
  rw [show (3 : RatS) = algebraMap PolyS RatS (Polynomial.C 3) by
    rw [show (Polynomial.C (3 : CorePoly) : PolyS) = 3 from map_ofNat Polynomial.C 3, map_ofNat]]
  exact algebraMap_polyS_ne_zero (by rw [Polynomial.coeff_C_zero]; exact three_ne_zero_corePoly)

theorem natCast_ne_zero_coreRat {n : ℕ} (hn : n ≠ 0) : (n : CoreRat) ≠ 0 := by
  rw [show (n : CoreRat) = algebraMap CorePoly CoreRat (MvPolynomial.C (n : ℂ)) by
    simp only [map_natCast]]
  exact algebraMap_core_ne_zero (MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))

/-- Abstract commutator identity for twisted divergence and twisted parameter connection
over any field `F` with `3 ≠ 0` and commuting `ℤ`-derivations `Dx`, `Dt`. -/
theorem twistedDiv_twistedNabla_abstract {F : Type*} [Field F] {instA : Algebra ℤ F}
    (h3 : (3 : F) ≠ 0)
    (Dx : Fin 4 → @Derivation ℤ F F _ _ _ instA _ _)
    (Dt : @Derivation ℤ F F _ _ _ instA _ _)
    (hcomm : ∀ i x, Dt (Dx i x) = Dx i (Dt x))
    (H : F) (hH : H ≠ 0) (W : Fin 4 → F) :
    (∑ i : Fin 4, Dx i (Dt (W i) - ((5 : F) / 3) * (Dt H / H) * W i)) -
      ((5 : F) / 3) * (∑ i : Fin 4, (Dt (W i) - ((5 : F) / 3) * (Dt H / H) * W i) * Dx i H) / H =
    Dt ((∑ i : Fin 4, Dx i (W i)) - ((5 : F) / 3) * (∑ i : Fin 4, W i * Dx i H) / H) -
      ((5 : F) / 3) * (Dt H / H) *
        ((∑ i : Fin 4, Dx i (W i)) - ((5 : F) / 3) * (∑ i : Fin 4, W i * Dx i H) / H) := by
  have hd53_t : Dt ((5 : F) / 3) = 0 := deriv_five_div_three Dt h3
  have hd53_x (i : Fin 4) : Dx i ((5 : F) / 3) = 0 := deriv_five_div_three (Dx i) h3
  have h1 (i : Fin 4) :
      Dx i (Dt (W i) - (5 : F) / 3 * (Dt H / H) * W i) -
      (5 : F) / 3 * ((Dt (W i) - (5 : F) / 3 * (Dt H / H) * W i) * Dx i H) / H =
      Dt (Dx i (W i)) -
      (5 : F) / 3 * (Dt (W i) * Dx i H + W i * Dt (Dx i H)) / H +
      (5 : F) / 3 * (W i * Dx i H * Dt H) / H ^ 2 -
      (5 : F) / 3 * (Dt H / H) * (Dx i (W i) - (5 : F) / 3 * (W i * Dx i H) / H) := by
    rw [map_sub, (Dx i).leibniz, (Dx i).leibniz, hd53_x i, fieldDeriv_div (Dx i) (Dt H) H hH,
      ← hcomm i (W i), ← hcomm i H]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp [hH]
    ring
  have hdt_sum : Dt ((5 : F) / 3 * (∑ i : Fin 4, W i * Dx i H) / H) =
      (5 : F) / 3 * (∑ i : Fin 4, (Dt (W i) * Dx i H + W i * Dt (Dx i H))) / H -
      (5 : F) / 3 * (∑ i : Fin 4, W i * Dx i H * Dt H) / H ^ 2 := by
    have hmul_sum : (∑ i : Fin 4, W i * Dx i H) * Dt H = ∑ i : Fin 4, W i * Dx i H * Dt H :=
      Finset.sum_mul ..
    have hsum_dt : Dt (∑ i : Fin 4, W i * Dx i H) =
        ∑ i : Fin 4, (Dt (W i) * Dx i H + W i * Dt (Dx i H)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Dt.leibniz]; simp only [smul_eq_mul]; ring
    rw [fieldDeriv_div Dt _ H hH, Dt.leibniz, hd53_t, hsum_dt]
    simp only [smul_eq_mul, mul_zero, add_zero]
    rw [mul_assoc ((5 : F) / 3) (∑ i : Fin 4, W i * Dx i H) (Dt H), hmul_sum]
    field_simp [hH]
    congr 2
    apply Finset.sum_congr rfl; intro i _; ring
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, map_sub, map_sum, hdt_sum]
  have hmul_div (a : F) (f : Fin 4 → F) (b : F) :
      a * (∑ i : Fin 4, f i) / b = ∑ i : Fin 4, a * f i / b := by
    rw [Finset.mul_sum, Finset.sum_div]
  rw [hmul_div, hmul_div, mul_sub, Finset.mul_sum, hmul_div, Finset.mul_sum]
  trans ∑ i : Fin 4, (Dt (Dx i (W i)) -
      (5 : F) / 3 * (Dt (W i) * Dx i H + W i * Dt (Dx i H)) / H +
      (5 : F) / 3 * (W i * Dx i H * Dt H) / H ^ 2 -
      (5 : F) / 3 * (Dt H / H) * (Dx i (W i) - (5 : F) / 3 * (W i * Dx i H) / H))
  · exact Finset.sum_congr rfl fun i _ => h1 i
  · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub]
    ring

/-- Fundamental commutator identity `D_H(∇_s W) = ∇_s(D_H(W))` on `Frac((ℂ[z])[s])`. -/
theorem twistedDivS_twistedNablaS (H : RatS) (hH : H ≠ 0) (W : Fin 4 → RatS) :
    twistedDivS H (fun i => twistedNablaS H (W i)) = twistedNablaS H (twistedDivS H W) :=
  twistedDiv_twistedNabla_abstract three_ne_zero_ratS ratSpatialDeriv ratTimeDeriv
    ratTimeDeriv_commute_spatial H hH W

theorem twistedDivS_iterate_twistedNablaS (H : RatS) (hH : H ≠ 0) (k : ℕ) (W : Fin 4 → RatS) :
    twistedDivS H (fun i => (twistedNablaS H)^[k] (W i)) =
      (twistedNablaS H)^[k] (twistedDivS H W) := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih (fun i => twistedNablaS H (W i)), twistedDivS_twistedNablaS H hH W]

/-- Elements of `Frac((ℂ[z])[s])` with a denominator nonzero at `s = 0`. -/
def RegularAtZero (x : RatS) : Prop :=
  ∃ a b : PolyS, b.coeff 0 ≠ 0 ∧ x = algebraMap PolyS RatS a / algebraMap PolyS RatS b

theorem regularAtZero_algebraMap (a : PolyS) : RegularAtZero (algebraMap PolyS RatS a) :=
  ⟨a, 1, by simp, by simp⟩

theorem regularAtZero_add {x y : RatS} (hx : RegularAtZero x) (hy : RegularAtZero y) :
    RegularAtZero (x + y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hb₁ hb₂, ?_⟩
  simp only [map_add, map_mul]
  exact div_add_div_field _ _ _ _ (algebraMap_polyS_ne_zero hb₁) (algebraMap_polyS_ne_zero hb₂)

theorem regularAtZero_sub {x y : RatS} (hx : RegularAtZero x) (hy : RegularAtZero y) :
    RegularAtZero (x - y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * b₂ - a₂ * b₁, b₁ * b₂, by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hb₁ hb₂, ?_⟩
  simp only [map_sub, map_mul]
  exact div_sub_div_field _ _ _ _ (algebraMap_polyS_ne_zero hb₁) (algebraMap_polyS_ne_zero hb₂)

theorem regularAtZero_mul {x y : RatS} (hx : RegularAtZero x) (hy : RegularAtZero y) :
    RegularAtZero (x * y) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := hx
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := hy
  refine ⟨a₁ * a₂, b₁ * b₂, by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hb₁ hb₂, ?_⟩
  simp only [map_mul, div_mul_div_comm]

theorem regularAtZero_natCast (n : ℕ) : RegularAtZero (n : RatS) :=
  ⟨(n : PolyS), 1, by rw [Polynomial.coeff_one]; simp,
    by simp only [map_natCast, map_one, div_one]⟩

theorem regularAtZero_rat53 : RegularAtZero ((5 : RatS) / 3) := by
  refine ⟨5, 3, ?_, by simp only [map_ofNat]⟩
  have h3 : (3 : CorePoly) ≠ 0 := by
    have : (3 : CorePoly) = C (3 : ℂ) := (map_ofNat C 3).symm
    rw [this]; exact C_ne_zero.mpr (by norm_num)
  have hc : (3 : PolyS).coeff 0 = (3 : CorePoly) := by
    rw [show (3 : PolyS) = Polynomial.C (3 : CorePoly) from (map_ofNat Polynomial.C 3).symm,
      Polynomial.coeff_C_zero]
  rw [hc]
  exact h3

theorem regularAtZero_div_poly {a b : PolyS} (hb : b.coeff 0 ≠ 0) :
    RegularAtZero (algebraMap PolyS RatS a / algebraMap PolyS RatS b) :=
  ⟨a, b, hb, rfl⟩

theorem regularAtZero_ratDeriv (D : Derivation ℤ RatS RatS) (d : PolyS → PolyS)
    (hd : ∀ p, D (algebraMap PolyS RatS p) = algebraMap PolyS RatS (d p))
    {x : RatS} (hx : RegularAtZero x) : RegularAtZero (D x) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  rw [fieldDeriv_div D _ _ (algebraMap_polyS_ne_zero hb), hd a, hd b]
  refine ⟨d a * b - a * d b, b ^ 2, ?_, ?_⟩
  · rw [pow_two, Polynomial.mul_coeff_zero]
    exact mul_ne_zero hb hb
  · simp only [map_sub, map_mul, map_pow]

theorem regularAtZero_ratSpatialDeriv (i : Fin 4) {x : RatS} (hx : RegularAtZero x) :
    RegularAtZero (ratSpatialDeriv i x) :=
  regularAtZero_ratDeriv (ratSpatialDeriv i) (polySpatialDeriv i) (ratSpatialDeriv_algebraMap i) hx

theorem regularAtZero_ratTimeDeriv {x : RatS} (hx : RegularAtZero x) :
    RegularAtZero (ratTimeDeriv x) :=
  regularAtZero_ratDeriv ratTimeDeriv Polynomial.derivative ratTimeDeriv_algebraMap hx

theorem regularAtZero_twistedNablaS {H : PolyS} (hH0 : H.coeff 0 ≠ 0) {x : RatS}
    (hx : RegularAtZero x) :
    RegularAtZero (twistedNablaS (algebraMap PolyS RatS H) x) := by
  unfold twistedNablaS
  refine regularAtZero_sub (regularAtZero_ratTimeDeriv hx) ?_
  rw [ratTimeDeriv_algebraMap]
  exact regularAtZero_mul (regularAtZero_mul regularAtZero_rat53 (regularAtZero_div_poly hH0)) hx

theorem regularAtZero_iterate_twistedNablaS {H : PolyS} (hH0 : H.coeff 0 ≠ 0) (k : ℕ)
    {x : RatS} (hx : RegularAtZero x) :
    RegularAtZero ((twistedNablaS (algebraMap PolyS RatS H))^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact regularAtZero_twistedNablaS hH0 ih

/-- Evaluation at `s = 0` for any `RegularAtZero` element of `Frac((ℂ[z])[s])`. -/
def evalAtZero (x : RatS) (hx : RegularAtZero x) : CoreRat :=
  algebraMap CorePoly CoreRat ((Classical.choose hx).coeff 0) /
    algebraMap CorePoly CoreRat ((Classical.choose (Classical.choose_spec hx)).coeff 0)

theorem evalAtZero_congr {x y : RatS} (hxy : x = y) (hx : RegularAtZero x) (hy : RegularAtZero y) :
    evalAtZero x hx = evalAtZero y hy := by
  subst hxy
  rfl

theorem evalAtZero_eq {x : RatS} (hx : RegularAtZero x) (a b : PolyS) (hb : b.coeff 0 ≠ 0)
    (heq : x = algebraMap PolyS RatS a / algebraMap PolyS RatS b) :
    evalAtZero x hx =
      algebraMap CorePoly CoreRat (a.coeff 0) / algebraMap CorePoly CoreRat (b.coeff 0) := by
  unfold evalAtZero
  set a₁ := Classical.choose hx
  set b₁ := Classical.choose (Classical.choose_spec hx)
  have hb₁ : b₁.coeff 0 ≠ 0 := (Classical.choose_spec (Classical.choose_spec hx)).1
  have heq₁ : x = algebraMap PolyS RatS a₁ / algebraMap PolyS RatS b₁ :=
    (Classical.choose_spec (Classical.choose_spec hx)).2
  have hb₁_ne := algebraMap_polyS_ne_zero hb₁
  have hb_ne := algebraMap_polyS_ne_zero hb
  have hcross : a₁ * b = a * b₁ := by
    apply IsFractionRing.injective PolyS RatS
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hb₁_ne hb_ne).mp (heq₁.symm.trans heq)
  have hcross0 : a₁.coeff 0 * b.coeff 0 = a.coeff 0 * b₁.coeff 0 := by
    have h0 := congrArg (fun p : PolyS => p.coeff 0) hcross
    simpa only [Polynomial.mul_coeff_zero] using h0
  have hb₁_core := algebraMap_core_ne_zero hb₁
  have hb_core := algebraMap_core_ne_zero hb
  rw [div_eq_div_iff hb₁_core hb_core, ← map_mul, ← map_mul, hcross0]

theorem evalAtZero_algebraMap (a : PolyS) :
    evalAtZero (algebraMap PolyS RatS a) (regularAtZero_algebraMap a) =
      algebraMap CorePoly CoreRat (a.coeff 0) := by
  rw [evalAtZero_eq _ a 1 (by simp) (by simp)]
  simp

theorem evalAtZero_add {x y : RatS} (hx : RegularAtZero x) (hy : RegularAtZero y) :
    evalAtZero (x + y) (regularAtZero_add hx hy) = evalAtZero x hx + evalAtZero y hy := by
  have ⟨a₁, b₁, hb₁, hx_eq⟩ := hx
  have ⟨a₂, b₂, hb₂, hy_eq⟩ := hy
  have hb₁_ne := algebraMap_polyS_ne_zero hb₁
  have hb₂_ne := algebraMap_polyS_ne_zero hb₂
  have hsum : x + y = algebraMap PolyS RatS (a₁ * b₂ + a₂ * b₁) /
      algebraMap PolyS RatS (b₁ * b₂) := by
    rw [hx_eq, hy_eq, map_add, map_mul, map_mul, map_mul]
    exact div_add_div_field _ _ _ _ hb₁_ne hb₂_ne
  rw [evalAtZero_eq _ _ _ (by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hb₁ hb₂) hsum,
      evalAtZero_eq hx a₁ b₁ hb₁ hx_eq, evalAtZero_eq hy a₂ b₂ hb₂ hy_eq]
  have hb₁c := algebraMap_core_ne_zero hb₁
  have hb₂c := algebraMap_core_ne_zero hb₂
  simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, map_add, map_mul]
  exact (div_add_div_field _ _ _ _ hb₁c hb₂c).symm

theorem evalAtZero_sub {x y : RatS} (hx : RegularAtZero x) (hy : RegularAtZero y) :
    evalAtZero (x - y) (regularAtZero_sub hx hy) = evalAtZero x hx - evalAtZero y hy := by
  have ⟨a₁, b₁, hb₁, hx_eq⟩ := hx
  have ⟨a₂, b₂, hb₂, hy_eq⟩ := hy
  have hb₁_ne := algebraMap_polyS_ne_zero hb₁
  have hb₂_ne := algebraMap_polyS_ne_zero hb₂
  have hsub : x - y = algebraMap PolyS RatS (a₁ * b₂ - a₂ * b₁) /
      algebraMap PolyS RatS (b₁ * b₂) := by
    rw [hx_eq, hy_eq, map_sub, map_mul, map_mul, map_mul]
    exact div_sub_div_field _ _ _ _ hb₁_ne hb₂_ne
  rw [evalAtZero_eq _ _ _ (by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hb₁ hb₂) hsub,
      evalAtZero_eq hx a₁ b₁ hb₁ hx_eq, evalAtZero_eq hy a₂ b₂ hb₂ hy_eq]
  have hb₁c := algebraMap_core_ne_zero hb₁
  have hb₂c := algebraMap_core_ne_zero hb₂
  simp only [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, map_sub, map_mul]
  exact (div_sub_div_field _ _ _ _ hb₁c hb₂c).symm

theorem evalAtZero_mul {x y : RatS} (hx : RegularAtZero x) (hy : RegularAtZero y) :
    evalAtZero (x * y) (regularAtZero_mul hx hy) = evalAtZero x hx * evalAtZero y hy := by
  have ⟨a₁, b₁, hb₁, hx_eq⟩ := hx
  have ⟨a₂, b₂, hb₂, hy_eq⟩ := hy
  have hmul : x * y = algebraMap PolyS RatS (a₁ * a₂) / algebraMap PolyS RatS (b₁ * b₂) := by
    rw [hx_eq, hy_eq, map_mul, map_mul, div_mul_div_comm]
  rw [evalAtZero_eq _ _ _ (by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hb₁ hb₂) hmul,
      evalAtZero_eq hx a₁ b₁ hb₁ hx_eq, evalAtZero_eq hy a₂ b₂ hb₂ hy_eq]
  simp only [Polynomial.mul_coeff_zero, map_mul, div_mul_div_comm]

theorem evalAtZero_spatialDeriv (i : Fin 4) {x : RatS} (hx : RegularAtZero x) :
    evalAtZero (ratSpatialDeriv i x) (regularAtZero_ratSpatialDeriv i hx) =
      coreRatDeriv i (evalAtZero x hx) := by
  have ⟨a, b, hb, hx_eq⟩ := hx
  have hdx : ratSpatialDeriv i x =
      algebraMap PolyS RatS (polySpatialDeriv i a * b - a * polySpatialDeriv i b) /
        algebraMap PolyS RatS (b ^ 2) := by
    rw [hx_eq, fieldDeriv_div (ratSpatialDeriv i) _ _ (algebraMap_polyS_ne_zero hb),
      ratSpatialDeriv_algebraMap, ratSpatialDeriv_algebraMap]
    simp only [map_sub, map_mul, map_pow]
  rw [evalAtZero_eq _ _ _ (by rw [pow_two, Polynomial.mul_coeff_zero]; exact mul_ne_zero hb hb) hdx,
      evalAtZero_eq hx a b hb hx_eq,
      fieldDeriv_div (coreRatDeriv i) _ _ (algebraMap_core_ne_zero hb),
      coreRatDeriv_algebraMap, coreRatDeriv_algebraMap]
  simp only [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, pow_two, polySpatialDeriv_coeff,
    map_sub, map_mul]

theorem evalAtZero_sum_fin4 (f : Fin 4 → RatS) (hf : ∀ i, RegularAtZero (f i)) :
    ∃ hreg : RegularAtZero (∑ i : Fin 4, f i),
      evalAtZero (∑ i : Fin 4, f i) hreg = ∑ i : Fin 4, evalAtZero (f i) (hf i) := by
  have h01 := regularAtZero_add (hf 0) (hf 1)
  have h012 := regularAtZero_add h01 (hf 2)
  have h0123 := regularAtZero_add h012 (hf 3)
  have hsum : (∑ i : Fin 4, f i) = ((f 0 + f 1) + f 2) + f 3 := by simp only [Fin.sum_univ_four]
  refine ⟨hsum.symm ▸ h0123, ?_⟩
  rw [evalAtZero_congr hsum (hsum.symm ▸ h0123) h0123,
    evalAtZero_add h012 (hf 3), evalAtZero_add h01 (hf 2), evalAtZero_add (hf 0) (hf 1),
    Fin.sum_univ_four]

/-- `evalAtZero` intertwines `twistedDivS` with `twistedDivCore` at `s = 0`. -/
theorem evalAtZero_twistedDivS {H : PolyS} (hH0 : H.coeff 0 ≠ 0) {W : Fin 4 → RatS}
    (hW : ∀ i, RegularAtZero (W i)) :
    ∃ hreg : RegularAtZero (twistedDivS (algebraMap PolyS RatS H) W),
      evalAtZero (twistedDivS (algebraMap PolyS RatS H) W) hreg =
        twistedDivCore (algebraMap CorePoly CoreRat (H.coeff 0))
          (fun i => evalAtZero (W i) (hW i)) := by
  obtain ⟨hsum1, hs1_raw⟩ := evalAtZero_sum_fin4 (fun i => ratSpatialDeriv i (W i))
    (fun i => regularAtZero_ratSpatialDeriv i (hW i))
  obtain ⟨hsum2, hs2_raw⟩ := evalAtZero_sum_fin4
    (fun i => W i * ratSpatialDeriv i (algebraMap PolyS RatS H))
    (fun i => regularAtZero_mul (hW i) (regularAtZero_ratSpatialDeriv i (regularAtZero_algebraMap H)))
  have hinvH : RegularAtZero ((algebraMap PolyS RatS H)⁻¹) :=
    ⟨1, H, hH0, by simp only [map_one, inv_eq_one_div]⟩
  have hdiv_eq : twistedDivS (algebraMap PolyS RatS H) W =
      (∑ i : Fin 4, ratSpatialDeriv i (W i)) -
        ((5 : RatS) / 3) * (∑ i : Fin 4, W i * ratSpatialDeriv i (algebraMap PolyS RatS H)) *
          (algebraMap PolyS RatS H)⁻¹ := by
    unfold twistedDivS; rw [div_eq_mul_inv]
  have hreg_r := regularAtZero_sub hsum1
    (regularAtZero_mul (regularAtZero_mul regularAtZero_rat53 hsum2) hinvH)
  have hreg : RegularAtZero (twistedDivS (algebraMap PolyS RatS H) W) := hdiv_eq.symm ▸ hreg_r
  refine ⟨hreg, ?_⟩
  have h53 : evalAtZero ((5 : RatS) / 3) regularAtZero_rat53 = (5 : CoreRat) / 3 := by
    have hc5 : (5 : PolyS).coeff 0 = (5 : CorePoly) := by
      rw [show (5 : PolyS) = Polynomial.C (5 : CorePoly) from (map_ofNat Polynomial.C 5).symm,
        Polynomial.coeff_C_zero]
    have hc3 : (3 : PolyS).coeff 0 = (3 : CorePoly) := by
      rw [show (3 : PolyS) = Polynomial.C (3 : CorePoly) from (map_ofNat Polynomial.C 3).symm,
        Polynomial.coeff_C_zero]
    rw [evalAtZero_eq regularAtZero_rat53 5 3 (by rw [hc3]; exact three_ne_zero_corePoly)
      (by simp only [map_ofNat]), hc5, hc3, map_ofNat, map_ofNat]
  have hinvH_ev : evalAtZero ((algebraMap PolyS RatS H)⁻¹) hinvH =
      (algebraMap CorePoly CoreRat (H.coeff 0))⁻¹ := by
    rw [evalAtZero_eq hinvH 1 H hH0 (by simp only [map_one, inv_eq_one_div]),
      Polynomial.coeff_one]
    simp only [↓reduceIte, map_one, inv_eq_one_div]
  have hs1 : evalAtZero (∑ i : Fin 4, ratSpatialDeriv i (W i)) hsum1 =
      ∑ i : Fin 4, coreRatDeriv i (evalAtZero (W i) (hW i)) := by
    rw [hs1_raw]
    exact Finset.sum_congr rfl fun i _ => evalAtZero_spatialDeriv i (hW i)
  have hs2 : evalAtZero (∑ i : Fin 4, W i * ratSpatialDeriv i (algebraMap PolyS RatS H)) hsum2 =
      ∑ i : Fin 4, evalAtZero (W i) (hW i) * coreRatDeriv i (algebraMap CorePoly CoreRat (H.coeff 0)) := by
    rw [hs2_raw]
    apply Finset.sum_congr rfl; intro i _
    rw [evalAtZero_mul (hW i) (regularAtZero_ratSpatialDeriv i (regularAtZero_algebraMap H)),
      evalAtZero_spatialDeriv i (regularAtZero_algebraMap H), evalAtZero_algebraMap]
  rw [evalAtZero_congr hdiv_eq hreg hreg_r,
    evalAtZero_sub hsum1 (regularAtZero_mul (regularAtZero_mul regularAtZero_rat53 hsum2) hinvH),
    evalAtZero_mul (regularAtZero_mul regularAtZero_rat53 hsum2) hinvH,
    evalAtZero_mul regularAtZero_rat53 hsum2,
    h53, hinvH_ev, hs1, hs2]
  rfl

/-- Inductive pole-cancellation lemma: `∇_s^k(s^m * A) = (m.descFactorial k) * s^(m - k) * A + s^(m - k + 1) * r`
with `RegularAtZero r`, for all `k ≤ m`. -/
theorem iterate_twistedNablaS_X_pow {H : PolyS} (hH0 : H.coeff 0 ≠ 0) (A : CorePoly) (m : ℕ) :
    ∀ k ≤ m, ∃ r : RatS, RegularAtZero r ∧
      (twistedNablaS (algebraMap PolyS RatS H))^[k]
        (algebraMap PolyS RatS (Polynomial.X ^ m * Polynomial.C A)) =
      (m.descFactorial k : RatS) * algebraMap PolyS RatS (Polynomial.X ^ (m - k) * Polynomial.C A) +
        algebraMap PolyS RatS (Polynomial.X ^ (m - k + 1)) * r := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, by simpa only [map_zero] using regularAtZero_algebraMap 0, ?_⟩
    simp
  | succ k ih =>
    intro hk
    obtain ⟨r, hr, heq⟩ := ih (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ_apply', heq, twistedNablaS_add]
    set s : RatS := algebraMap PolyS RatS Polynomial.X
    set A' : RatS := algebraMap PolyS RatS (Polynomial.C A)
    set H' : RatS := algebraMap PolyS RatS H
    have hmk_eq : m - k = (m - (k + 1)) + 1 := by omega
    have hds_pow (j : ℕ) : ratTimeDeriv (s ^ j) = (j : RatS) * s ^ (j - 1) := by
      have h1 : s ^ j = algebraMap PolyS RatS (Polynomial.X ^ j) := by rw [map_pow]
      rw [h1, ratTimeDeriv_algebraMap, Polynomial.derivative_X_pow]
      simp only [map_mul, map_natCast, map_pow, s]
    have hterm1 : twistedNablaS H' ((m.descFactorial k : RatS) *
        algebraMap PolyS RatS (Polynomial.X ^ (m - k) * Polynomial.C A)) =
        (m.descFactorial (k + 1) : RatS) *
          algebraMap PolyS RatS (Polynomial.X ^ (m - (k + 1)) * Polynomial.C A) +
        algebraMap PolyS RatS (Polynomial.X ^ (m - (k + 1) + 1)) *
          ((m.descFactorial k : RatS) * twistedNablaS H' A') := by
      have hrew : (m.descFactorial k : RatS) *
          algebraMap PolyS RatS (Polynomial.X ^ (m - k) * Polynomial.C A) =
          ((m.descFactorial k : RatS) * s ^ (m - k)) * A' := by
        rw [map_mul, map_pow, mul_assoc]
      rw [hrew, twistedNablaS_mul]
      have hd_const : ratTimeDeriv (m.descFactorial k : RatS) = 0 :=
        deriv_natCast_zero ratTimeDeriv (m.descFactorial k)
      rw [ratTimeDeriv.leibniz, hd_const, hds_pow (m - k)]
      simp only [smul_eq_mul, mul_zero, add_zero]
      have hsub_eq : m - k - 1 = m - (k + 1) := by omega
      have hdesc : (m.descFactorial (k + 1) : RatS) =
          (m.descFactorial k : RatS) * ((m - k : ℕ) : RatS) := by
        rw [Nat.descFactorial_succ]
        push_cast
        ring
      have hmap1 : algebraMap PolyS RatS (Polynomial.X ^ (m - (k + 1)) * Polynomial.C A) =
          s ^ (m - (k + 1)) * A' := by rw [map_mul, map_pow]
      have hmap2 : algebraMap PolyS RatS (Polynomial.X ^ (m - (k + 1) + 1)) =
          s ^ (m - (k + 1) + 1) := by rw [map_pow]
      rw [hsub_eq, hdesc, hmk_eq, hmap1, hmap2]
      ring
    have hterm2 : twistedNablaS H' (algebraMap PolyS RatS (Polynomial.X ^ (m - k + 1)) * r) =
        algebraMap PolyS RatS (Polynomial.X ^ (m - (k + 1) + 1)) *
          (((m - k + 1 : ℕ) : RatS) * r + s * twistedNablaS H' r) := by
      have hrew : algebraMap PolyS RatS (Polynomial.X ^ (m - k + 1)) = s ^ (m - k + 1) := by
        rw [map_pow]
      rw [hrew, twistedNablaS_mul, hds_pow (m - k + 1)]
      have hexp1 : m - k + 1 - 1 = m - (k + 1) + 1 := by omega
      have hexp2 : m - k + 1 = (m - (k + 1) + 1) + 1 := by omega
      rw [hexp1, hexp2, pow_succ, show algebraMap PolyS RatS (Polynomial.X ^ (m - (k + 1) + 1)) =
        s ^ (m - (k + 1) + 1) by rw [map_pow]]
      ring
    rw [hterm1, hterm2]
    refine ⟨(m.descFactorial k : RatS) * twistedNablaS H' A' +
        (((m - k + 1 : ℕ) : RatS) * r + s * twistedNablaS H' r), ?_, ?_⟩
    · refine regularAtZero_add
        (regularAtZero_mul (regularAtZero_natCast _)
          (regularAtZero_twistedNablaS hH0 (regularAtZero_algebraMap _)))
        (regularAtZero_add (regularAtZero_mul (regularAtZero_natCast _) hr)
          (regularAtZero_mul (regularAtZero_algebraMap _) (regularAtZero_twistedNablaS hH0 hr)))
    · ring

end FptSpecialization


