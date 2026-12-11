-- Prove2me | Definitions.hex_b1.hex_48.Def_RNotes_PartII_Chapter08_Entry_8_2_1_Proof
-- name    : RNotes_PartII_Chapter08_Entry_8_2_1_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:12:59.057884+00:00
-- url     : https://prove2.me/theorems/b14840a9-3afc-587c-a656-494b13beda78
-- title:
--   Lost Notebook formalization support module PartII.Chapter08.Entry_8_2_1_Proof
-- statement:
--   Support module `RNotes.PartII.Chapter08.Entry_8_2_1_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter08.Entry_8_2_1_Proof of the rnote repository at 0b235231.

import Definitions.hex_8b.hex_2f.Def_RNotes_PartII_Chapter08_Entry_8_2_1
import Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Definitions.hex_2c.hex_dd.Def_RNotes_PartII_Chapter02_Entry_2_3_4
import Definitions.hex_a8.hex_61.Def_RNotes_PartII_Chapter03_Entry_3_4_5

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 8.2.1: proof
-/

namespace RNotes.PartII.Chapter08.Entry_8_2_1

open RNotes

/-! ## General helpers -/

theorem norm_pow_lt_one' (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

/-- Jacobi triple product in the `f(-a,-b)` normalization. -/
theorem theta_neg_prod (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : ‖a * b‖ < 1) :
    ramanujanTheta (-a) (-b) =
      qPochhammerInfinity a (a * b) * qPochhammerInfinity b (a * b) *
        qPochhammerInfinity (a * b) (a * b) := by
  rw [ramanujanTheta_eq_thetaProduct (-a) (-b) (neg_ne_zero.mpr ha)
    (neg_ne_zero.mpr hb) (by simpa using hab)]
  simp [ramanujanThetaProduct]

theorem theta_neg_ne_zero (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ramanujanTheta (-a) (-b) ≠ 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [neg_zero, ramanujanTheta_right_zero]
    intro h
    have : a = 1 := by linear_combination -h
    rw [this] at ha
    simp at ha
  by_cases ha0 : a = 0
  · subst ha0
    rw [neg_zero, RNotes.PartII.Chapter02.Entry_2_3_4.ramanujanTheta_symm, ramanujanTheta_right_zero]
    intro h
    have : b = 1 := by linear_combination -h
    rw [this] at hb
    simp at hb
  have hab : ‖a * b‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg a, norm_nonneg b]
  rw [theta_neg_prod a b ha0 hb0 hab]
  exact mul_ne_zero (mul_ne_zero
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ ha hab)
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hb hab))
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hab hab)

theorem euler_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : eulerFunction q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq hq

/-- Products over the three cube roots of unity. -/
theorem poch_omega (ω x y : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (hy : ‖y‖ < 1) :
    qPochhammerInfinity x y * qPochhammerInfinity (ω * x) y *
        qPochhammerInfinity (ω ^ 2 * x) y =
      qPochhammerInfinity (x ^ 3) (y ^ 3) := by
  have h1 := (qPochhammer_converges x y hy).multipliable
  have h2 := (qPochhammer_converges (ω * x) y hy).multipliable
  have h3 := (qPochhammer_converges (ω ^ 2 * x) y hy).multipliable
  rw [qPochhammerInfinity, qPochhammerInfinity, qPochhammerInfinity,
    ← h1.tprod_mul h2, ← (h1.mul h2).tprod_mul h3, qPochhammerInfinity]
  apply tprod_congr
  intro n
  simp only [qPochhammerFactor]
  linear_combination (-(x * y ^ n) + ω * (x * y ^ n) ^ 2 + (1 - ω) * (x * y ^ n) ^ 3) * hω

/-! ## Quintuple product specializations -/

open RNotes.PartI.Chapter01.Entry_1_2_1 in
/-- Entry 1.2.1 at `λ = q²` and `x = ζ q` with `ζ³ = 1`. -/
theorem quintuple_twist (q ζ : ℂ) (hq : ‖q‖ < 1) (hζ : ζ ^ 3 = 1) :
    (A q + ζ * B q) * ramanujanTheta (-(ζ * q)) (-(ζ ^ 2 * q ^ 4)) =
      ramanujanTheta (-(ζ ^ 2 * q ^ 2)) (-(ζ * q ^ 3)) * eulerFunction (q ^ 5) := by
  have h := crossMultiplied (q ^ 2) (ζ * q) (by
    show ‖q ^ 2 * (ζ * q) ^ 3‖ < 1
    rw [show q ^ 2 * (ζ * q) ^ 3 = q ^ 5 by linear_combination q ^ 5 * hζ]
    exact norm_pow_lt_one' q hq 5 (by norm_num))
  simp only [crossMultipliedStatement, lhs, denominator, numerator] at h
  rw [show (q ^ 2) ^ 2 * (ζ * q) ^ 3 = q ^ 7 by linear_combination q ^ 7 * hζ,
    show q ^ 2 * (ζ * q) ^ 6 = q ^ 8 by linear_combination q ^ 8 * (ζ ^ 3 + 1) * hζ,
    show (q ^ 2) ^ 2 * (ζ * q) ^ 9 = q ^ 13 by
      linear_combination q ^ 13 * (ζ ^ 6 + ζ ^ 3 + 1) * hζ,
    show q ^ 2 * (ζ * q) ^ 2 = ζ ^ 2 * q ^ 4 by ring,
    show (ζ * q) ^ 2 = ζ ^ 2 * q ^ 2 by ring,
    show q ^ 2 * (ζ * q) = ζ * q ^ 3 by ring,
    show q ^ 2 * (ζ * q) ^ 3 = q ^ 5 by linear_combination q ^ 5 * hζ] at h
  rw [show RNotes.eulerFunction (q ^ 5) = eulerFunction (q ^ 5) from rfl] at h
  rw [A, B]
  linear_combination h

theorem part01 (q : ℂ) (hq : ‖q‖ < 1) : part01LiteralStatement q := by
  have h := quintuple_twist q 1 hq (by norm_num)
  simp only [one_mul, one_pow] at h
  have hden : ramanujanTheta (-q) (-q ^ 4) ≠ 0 :=
    theta_neg_ne_zero q (q ^ 4) hq (norm_pow_lt_one' q hq 4 (by norm_num))
  rw [part01LiteralStatement, div_mul_eq_mul_div, eq_div_iff hden]
  linear_combination h


/-! ## Cube roots of unity and product forms -/

theorem exists_omega : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
  refine ⟨(-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2, ?_⟩
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linear_combination (-(1:ℂ)/4) * h3 * 1 + (1/4 : ℂ) * (3 : ℂ) * Complex.I_sq * 0 +
    (-(3:ℂ)/4) * Complex.I_sq * 0 + ((Real.sqrt 3 : ℂ) ^ 2 / 4) * Complex.I_sq

theorem omega_cube (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- Denominator product for the twisted quintuple identity. -/
theorem twist_den_prod (q ζ : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hζ : ζ ^ 3 = 1) :
    ramanujanTheta (-(ζ * q)) (-(ζ ^ 2 * q ^ 4)) =
      qPochhammerInfinity (ζ * q) (q ^ 5) *
        qPochhammerInfinity (ζ ^ 2 * q ^ 4) (q ^ 5) * eulerFunction (q ^ 5) := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hab : ζ * q * (ζ ^ 2 * q ^ 4) = q ^ 5 := by linear_combination q ^ 5 * hζ
  rw [theta_neg_prod _ _ (mul_ne_zero hζ0 hq0) (mul_ne_zero (pow_ne_zero _ hζ0)
    (pow_ne_zero _ hq0)) (by rw [hab]; exact norm_pow_lt_one' q hq 5 (by norm_num)), hab]
  rfl

/-- Numerator product for the twisted quintuple identity. -/
theorem twist_num_prod (q ζ : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hζ : ζ ^ 3 = 1) :
    ramanujanTheta (-(ζ ^ 2 * q ^ 2)) (-(ζ * q ^ 3)) =
      qPochhammerInfinity (ζ ^ 2 * q ^ 2) (q ^ 5) *
        qPochhammerInfinity (ζ * q ^ 3) (q ^ 5) * eulerFunction (q ^ 5) := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hab : ζ ^ 2 * q ^ 2 * (ζ * q ^ 3) = q ^ 5 := by linear_combination q ^ 5 * hζ
  rw [theta_neg_prod _ _ (mul_ne_zero (pow_ne_zero _ hζ0) (pow_ne_zero _ hq0))
    (mul_ne_zero hζ0 (pow_ne_zero _ hq0))
    (by rw [hab]; exact norm_pow_lt_one' q hq 5 (by norm_num)), hab]
  rfl

theorem theta_pow_prod (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (i j : ℕ)
    (hj : i + j ≠ 0) :
    ramanujanTheta (-q ^ i) (-q ^ j) =
      qPochhammerInfinity (q ^ i) (q ^ (i + j)) *
        qPochhammerInfinity (q ^ j) (q ^ (i + j)) * eulerFunction (q ^ (i + j)) := by
  have h := theta_neg_prod (q ^ i) (q ^ j) (pow_ne_zero _ hq0) (pow_ne_zero _ hq0)
    (by rw [← pow_add]; exact norm_pow_lt_one' q hq _ hj)
  rw [← pow_add] at h
  exact h

theorem part03_of_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    part03LiteralStatement q := by
  obtain ⟨ω, hω⟩ := exists_omega
  have hω3 := omega_cube ω hω
  have hω23 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hω3, one_pow]
  have hω4 : (ω ^ 2) ^ 2 = ω := by linear_combination ω * hω3
  have hq5 := norm_pow_lt_one' q hq 5 (by norm_num)
  have hE5 := euler_ne_zero _ hq5
  have hE15 := euler_ne_zero _ (norm_pow_lt_one' q hq 15 (by norm_num))
  have hY : ramanujanTheta (-q ^ 3) (-q ^ 12) ≠ 0 :=
    theta_neg_ne_zero _ _ (norm_pow_lt_one' q hq 3 (by norm_num))
      (norm_pow_lt_one' q hq 12 (by norm_num))
  -- the three twisted quintuple identities, with denominators cancelled
  have h1 := quintuple_twist q 1 hq (by norm_num)
  have h2 := quintuple_twist q ω hq hω3
  have h3 := quintuple_twist q (ω ^ 2) hq hω23
  rw [twist_den_prod q 1 hq hq0 (by norm_num), twist_num_prod q 1 hq hq0 (by norm_num)] at h1
  rw [twist_den_prod q ω hq hq0 hω3, twist_num_prod q ω hq hq0 hω3] at h2
  rw [twist_den_prod q (ω ^ 2) hq hq0 hω23, twist_num_prod q (ω ^ 2) hq hq0 hω23, hω4] at h3
  simp only [one_mul, one_pow] at h1
  have h1' : (A q + B q) * (qPochhammerInfinity q (q ^ 5) * qPochhammerInfinity (q ^ 4) (q ^ 5)) =
      qPochhammerInfinity (q ^ 2) (q ^ 5) * qPochhammerInfinity (q ^ 3) (q ^ 5) *
        eulerFunction (q ^ 5) := by
    apply mul_right_cancel₀ hE5
    linear_combination h1
  have h2' : (A q + ω * B q) * (qPochhammerInfinity (ω * q) (q ^ 5) *
      qPochhammerInfinity (ω ^ 2 * q ^ 4) (q ^ 5)) =
      qPochhammerInfinity (ω ^ 2 * q ^ 2) (q ^ 5) * qPochhammerInfinity (ω * q ^ 3) (q ^ 5) *
        eulerFunction (q ^ 5) := by
    apply mul_right_cancel₀ hE5
    linear_combination h2
  have h3' : (A q + ω ^ 2 * B q) * (qPochhammerInfinity (ω ^ 2 * q) (q ^ 5) *
      qPochhammerInfinity (ω * q ^ 4) (q ^ 5)) =
      qPochhammerInfinity (ω * q ^ 2) (q ^ 5) * qPochhammerInfinity (ω ^ 2 * q ^ 3) (q ^ 5) *
        eulerFunction (q ^ 5) := by
    apply mul_right_cancel₀ hE5
    linear_combination h3
  have hS : (A q + B q) * (A q + ω * B q) * (A q + ω ^ 2 * B q) = A q ^ 3 + B q ^ 3 := by
    linear_combination (A q + B q) * (A q * B q + B q ^ 2 * (ω - 1)) * hω
  have hp1 := poch_omega ω q (q ^ 5) hω hq5
  have hp4 := poch_omega ω (q ^ 4) (q ^ 5) hω hq5
  have hp2 := poch_omega ω (q ^ 2) (q ^ 5) hω hq5
  have hp3 := poch_omega ω (q ^ 3) (q ^ 5) hω hq5
  have hYp := theta_pow_prod q hq hq0 3 12 (by norm_num)
  have hZp := theta_pow_prod q hq hq0 6 9 (by norm_num)
  simp only [← pow_mul] at hp1 hp4 hp2 hp3
  norm_num at hYp hZp hp1 hp4 hp2 hp3
  rw [part03LiteralStatement, div_mul_eq_mul_div, eq_div_iff hY, hYp, hZp,
    ← hp1, ← hp4, ← hp2, ← hp3, ← hS]
  linear_combination eulerFunction (q ^ 15) *
    (((A q + ω * B q) * (qPochhammerInfinity (ω * q) (q ^ 5) *
      qPochhammerInfinity (ω ^ 2 * q ^ 4) (q ^ 5))) *
      ((A q + ω ^ 2 * B q) * (qPochhammerInfinity (ω ^ 2 * q) (q ^ 5) *
      qPochhammerInfinity (ω * q ^ 4) (q ^ 5))) * h1' +
    (qPochhammerInfinity (q ^ 2) (q ^ 5) * qPochhammerInfinity (q ^ 3) (q ^ 5) *
        eulerFunction (q ^ 5)) *
      ((A q + ω ^ 2 * B q) * (qPochhammerInfinity (ω ^ 2 * q) (q ^ 5) *
      qPochhammerInfinity (ω * q ^ 4) (q ^ 5))) * h2' +
    (qPochhammerInfinity (q ^ 2) (q ^ 5) * qPochhammerInfinity (q ^ 3) (q ^ 5) *
        eulerFunction (q ^ 5)) *
      (qPochhammerInfinity (ω ^ 2 * q ^ 2) (q ^ 5) * qPochhammerInfinity (ω * q ^ 3) (q ^ 5) *
        eulerFunction (q ^ 5)) * h3')


/-! ## The 3-dissection of `f(a,b)` -/

theorem tsum_split_three (f : ℤ → ℂ) (hf : Summable f) :
    ∑' m : ℤ, f m = ∑' n : ℤ, f (3 * n) + ∑' n : ℤ, f (3 * n + 1) +
      ∑' n : ℤ, f (3 * n + 2) := by
  let e : Fin 3 × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv 3).symm
  have he : ∀ p : Fin 3 × ℤ, e p = 3 * p.2 + (p.1 : ℤ) := by
    intro p
    simp [e, Int.divModEquiv, mul_comm]
  have hs : Summable (f ∘ e) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f]
  change ∑' p : Fin 3 × ℤ, (f ∘ e) p = _
  rw [Summable.tsum_prod' hs (fun r => hs.prod_factor r), tsum_fintype, Fin.sum_univ_three]
  simp only [Function.comp_apply, he]
  norm_num

theorem term_zpow (a b : ℂ) (m : ℤ) :
    ramanujanThetaTerm a b m = a ^ (thetaForwardInteger m) * b ^ (thetaBackwardInteger m) := by
  rw [ramanujanThetaTerm, ← thetaForwardExponent_cast, ← thetaBackwardExponent_cast,
    zpow_natCast, zpow_natCast]

theorem term_monomial (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (i j k l : ℕ) (n : ℤ) :
    ramanujanThetaTerm (a ^ i * b ^ j) (a ^ k * b ^ l) n =
      a ^ ((i : ℤ) * thetaForwardInteger n + (k : ℤ) * thetaBackwardInteger n) *
        b ^ ((j : ℤ) * thetaForwardInteger n + (l : ℤ) * thetaBackwardInteger n) := by
  rw [term_zpow, mul_zpow, mul_zpow, ← zpow_natCast a i, ← zpow_natCast b j,
    ← zpow_natCast a k, ← zpow_natCast b l, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    zpow_add₀ ha, zpow_add₀ hb]
  ring

theorem theta_three_dissection (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b =
      ramanujanTheta (a ^ 6 * b ^ 3) (a ^ 3 * b ^ 6) +
        a * ramanujanTheta (a ^ 9 * b ^ 6) (a ^ 0 * b ^ 3) +
        b * ramanujanTheta (a ^ 3 * b ^ 0) (a ^ 6 * b ^ 9) := by
  have hs := thetaSummable_of_norm_mul_lt_one a b hab
  rw [ramanujanTheta, tsum_split_three _ hs]
  have c0 : ∀ n : ℤ, ramanujanThetaTerm a b (3 * n) =
      ramanujanThetaTerm (a ^ 6 * b ^ 3) (a ^ 3 * b ^ 6) n := by
    intro n
    rw [term_monomial a b ha hb, term_zpow]
    have e1 := two_mul_thetaForwardInteger (3 * n)
    have e2 := two_mul_thetaBackwardInteger (3 * n)
    have e3 := two_mul_thetaForwardInteger n
    have e4 := two_mul_thetaBackwardInteger n
    congr 2 <;> push_cast <;> linarith
  have c1 : ∀ n : ℤ, ramanujanThetaTerm a b (3 * n + 1) =
      a * ramanujanThetaTerm (a ^ 9 * b ^ 6) (a ^ 0 * b ^ 3) n := by
    intro n
    rw [term_monomial a b ha hb, term_zpow]
    have e1 := two_mul_thetaForwardInteger (3 * n + 1)
    have e2 := two_mul_thetaBackwardInteger (3 * n + 1)
    have e3 := two_mul_thetaForwardInteger n
    have e4 := two_mul_thetaBackwardInteger n
    have x1 : thetaForwardInteger (3 * n + 1) = 1 + ((9 : ℕ) * thetaForwardInteger n +
        (0 : ℕ) * thetaBackwardInteger n) := by push_cast; linarith
    have x2 : thetaBackwardInteger (3 * n + 1) = (6 : ℕ) * thetaForwardInteger n +
        (3 : ℕ) * thetaBackwardInteger n := by push_cast; linarith
    rw [x1, x2, zpow_add₀ ha, zpow_one]
    ring
  have c2 : ∀ n : ℤ, ramanujanThetaTerm a b (3 * n + 2) =
      b * ramanujanThetaTerm (a ^ 3 * b ^ 0) (a ^ 6 * b ^ 9) (n + 1) := by
    intro n
    rw [term_monomial a b ha hb, term_zpow]
    have e1 := two_mul_thetaForwardInteger (3 * n + 2)
    have e2 := two_mul_thetaBackwardInteger (3 * n + 2)
    have e3 := two_mul_thetaForwardInteger (n + 1)
    have e4 := two_mul_thetaBackwardInteger (n + 1)
    have x1 : thetaForwardInteger (3 * n + 2) = (3 : ℕ) * thetaForwardInteger (n + 1) +
        (6 : ℕ) * thetaBackwardInteger (n + 1) := by push_cast; linarith
    have x2 : thetaBackwardInteger (3 * n + 2) = 1 + ((0 : ℕ) * thetaForwardInteger (n + 1) +
        (9 : ℕ) * thetaBackwardInteger (n + 1)) := by push_cast; linarith
    rw [x1, x2, zpow_add₀ hb, zpow_one]
    ring
  simp only [c0, c1, c2]
  rw [tsum_mul_left, tsum_mul_left, ramanujanTheta, ramanujanTheta, ramanujanTheta]
  congr 2
  exact (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun n => ramanujanThetaTerm (a ^ 3 * b ^ 0) (a ^ 6 * b ^ 9) n)


/-! ## Part 2: the 3-dissection of `f(-r², -r³)` -/

theorem theta_zero_zero : ramanujanTheta 0 0 = 1 := by
  rw [ramanujanTheta_right_zero]; ring

theorem A_zero : A 0 = 1 := by
  simp [A, theta_zero_zero]

theorem B_zero : B 0 = 0 := by
  simp [B]

theorem norm_lt_one_of_cube (r q : ℂ) (hr : r ^ 3 = q) (hq : ‖q‖ < 1) : ‖r‖ < 1 := by
  have h : ‖r‖ ^ 3 < 1 := by rw [← norm_pow, hr]; exact hq
  by_contra hc
  push Not at hc
  have : 1 ≤ ‖r‖ ^ 3 := one_le_pow₀ hc
  linarith

theorem part02 (q r : ℂ) (h : printedDomain q r) : part02LiteralStatement q r := by
  obtain ⟨hq, hr⟩ := h
  have hrn := norm_lt_one_of_cube r q hr hq
  by_cases hr0 : r = 0
  · subst hr0
    subst hr
    simp [part02LiteralStatement, A_zero, B_zero, theta_zero_zero]
  subst hr
  have hd := theta_three_dissection (-r ^ 2) (-r ^ 3) (by simpa using hr0)
    (by simpa using hr0) (by
      rw [show -r ^ 2 * -r ^ 3 = r ^ 5 by ring]
      exact norm_pow_lt_one' r hrn 5 (by norm_num))
  rw [show (-r ^ 2) ^ 6 * (-r ^ 3) ^ 3 = -(r ^ 3) ^ 7 by ring,
    show (-r ^ 2) ^ 3 * (-r ^ 3) ^ 6 = -(r ^ 3) ^ 8 by ring,
    show (-r ^ 2) ^ 9 * (-r ^ 3) ^ 6 = -(r ^ 3) ^ 12 by ring,
    show (-r ^ 2) ^ 0 * (-r ^ 3) ^ 3 = -(r ^ 3) ^ 3 by ring,
    show (-r ^ 2) ^ 3 * (-r ^ 3) ^ 0 = -(r ^ 3) ^ 2 by ring,
    show (-r ^ 2) ^ 6 * (-r ^ 3) ^ 9 = -(r ^ 3) ^ 13 by ring,
    RNotes.PartII.Chapter02.Entry_2_3_4.ramanujanTheta_symm (-(r ^ 3) ^ 12)] at hd
  rw [part02LiteralStatement, A, B, hd]
  ring


theorem part03 (q : ℂ) (hq : ‖q‖ < 1) : part03LiteralStatement q := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [part03LiteralStatement, A_zero, B_zero, theta_zero_zero, eulerFunction,
      qPochhammerInfinity, qPochhammerFactor]
  exact part03_of_ne_zero q hq hq0

/-! ## Part 4 -/

theorem Xprod (q s t : ℂ) (hs : s ^ 3 = q) (ht : s ^ 2 = t) (hq : ‖q‖ < 1) (hs0 : s ≠ 0) :
    ramanujanTheta (-t) (-q) = ramanujanTheta (-q) (-q ^ 4) *
      (qPochhammerInfinity t (q ^ 5) * qPochhammerInfinity (q ^ 2 * s) (q ^ 5) *
        qPochhammerInfinity (q ^ 2 * t) (q ^ 5) * qPochhammerInfinity (q ^ 4 * s) (q ^ 5) *
        qPochhammerInfinity (q * t) (q ^ 5) * qPochhammerInfinity (q ^ 3 * s) (q ^ 5)) := by
  have hsn := norm_lt_one_of_cube s q hs hq
  subst ht
  subst hs
  have hQ : ‖s ^ 2 * s ^ 3‖ < 1 := by
    rw [← pow_add]; exact norm_pow_lt_one' s hsn 5 (by norm_num)
  have hQ2 : ‖s ^ 3 * (s ^ 3) ^ 4‖ < 1 := by
    rw [← pow_succ']
    exact norm_pow_lt_one' _ (norm_pow_lt_one' s hsn 3 (by norm_num)) (4 + 1) (by norm_num)
  rw [theta_neg_prod (s ^ 2) (s ^ 3) (pow_ne_zero _ hs0) (pow_ne_zero _ hs0) hQ,
    theta_neg_prod (s ^ 3) ((s ^ 3) ^ 4) (pow_ne_zero _ hs0) (pow_ne_zero _ (pow_ne_zero _ hs0))
      hQ2]
  simp only [RNotes.PartII.Chapter03.Entry_3_4_5.qPochhammerInfinity_parameter_mod_three _ (s ^ 2 * s ^ 3) hQ]
  ring_nf


theorem part04_of_ne_zero (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 3 = q) (hq0 : q ≠ 0) :
    part04LiteralStatement q := by
  obtain ⟨ω, hω⟩ := exists_omega
  have hω3 := omega_cube ω hω
  have hω0 : ω ≠ 0 := by
    intro h; rw [h] at hω3; norm_num at hω3
  have hr0 : r ≠ 0 := by
    intro h; apply hq0; rw [← hr, h]; ring
  have h5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one' q hq 5 (by norm_num)
  have c2 : (ω ^ 2 * r) ^ 3 = q := by linear_combination hr + r ^ 3 * (ω ^ 3 + 1) * hω3
  have c3 : (ω * r) ^ 3 = q := by linear_combination hr + r ^ 3 * hω3
  have e2 : (ω ^ 2 * r) ^ 2 = ω * r ^ 2 := by linear_combination ω * r ^ 2 * hω3
  have e3 : (ω * r) ^ 2 = ω ^ 2 * r ^ 2 := by ring
  have h1 := part02 q r ⟨hq, hr⟩
  have h2 := part02 q (ω ^ 2 * r) ⟨hq, c2⟩
  have h3 := part02 q (ω * r) ⟨hq, c3⟩
  unfold part02LiteralStatement at h1 h2 h3
  rw [e2] at h2
  rw [e3] at h3
  have X1 := Xprod q r (r ^ 2) hr rfl hq hr0
  have X2 := Xprod q (ω ^ 2 * r) (ω * r ^ 2) c2 e2 hq (mul_ne_zero (pow_ne_zero _ hω0) hr0)
  have X3 := Xprod q (ω * r) (ω ^ 2 * r ^ 2) c3 e3 hq (mul_ne_zero hω0 hr0)
  -- key 1: product of the three thetas
  have key1 : ramanujanTheta (-r ^ 2) (-q) * ramanujanTheta (-(ω * r ^ 2)) (-q) *
      ramanujanTheta (-(ω ^ 2 * r ^ 2)) (-q) =
      (A q - B q) ^ 3 - q ^ 2 * ramanujanTheta (-q ^ 3) (-q ^ 12) ^ 3 := by
    rw [show ramanujanTheta (-r ^ 2) (-q) = (A q - B q) - r ^ 2 *
        ramanujanTheta (-q ^ 3) (-q ^ 12) by linear_combination -h1,
      show ramanujanTheta (-(ω * r ^ 2)) (-q) = (A q - B q) - ω * r ^ 2 *
        ramanujanTheta (-q ^ 3) (-q ^ 12) by linear_combination -h2,
      show ramanujanTheta (-(ω ^ 2 * r ^ 2)) (-q) = (A q - B q) - ω ^ 2 * r ^ 2 *
        ramanujanTheta (-q ^ 3) (-q ^ 12) by linear_combination -h3, ← hr]
    linear_combination (-r ^ 2 * (A (r ^ 3) - B (r ^ 3)) ^ 2 *
        ramanujanTheta (-(r ^ 3) ^ 3) (-(r ^ 3) ^ 12) +
      r ^ 4 * ω * (A (r ^ 3) - B (r ^ 3)) * ramanujanTheta (-(r ^ 3) ^ 3) (-(r ^ 3) ^ 12) ^ 2 -
      (ω - 1) * r ^ 6 * ramanujanTheta (-(r ^ 3) ^ 3) (-(r ^ 3) ^ 12) ^ 3) * hω
  have om1 := poch_omega ω (r ^ 2) (q ^ 5) hω h5
  have om2 := poch_omega ω (q ^ 2 * r) (q ^ 5) hω h5
  have om3 := poch_omega ω (q ^ 2 * r ^ 2) (q ^ 5) hω h5
  have om4 := poch_omega ω (q ^ 4 * r) (q ^ 5) hω h5
  have om5 := poch_omega ω (q * r ^ 2) (q ^ 5) hω h5
  have om6 := poch_omega ω (q ^ 3 * r) (q ^ 5) hω h5
  have key2 : ramanujanTheta (-r ^ 2) (-q) * ramanujanTheta (-(ω * r ^ 2)) (-q) *
      ramanujanTheta (-(ω ^ 2 * r ^ 2)) (-q) =
      ramanujanTheta (-q) (-q ^ 4) ^ 3 *
        (qPochhammerInfinity ((r ^ 2) ^ 3) ((q ^ 5) ^ 3) *
          qPochhammerInfinity ((q ^ 2 * r) ^ 3) ((q ^ 5) ^ 3) *
          qPochhammerInfinity ((q ^ 2 * r ^ 2) ^ 3) ((q ^ 5) ^ 3) *
          qPochhammerInfinity ((q ^ 4 * r) ^ 3) ((q ^ 5) ^ 3) *
          qPochhammerInfinity ((q * r ^ 2) ^ 3) ((q ^ 5) ^ 3) *
          qPochhammerInfinity ((q ^ 3 * r) ^ 3) ((q ^ 5) ^ 3)) := by
    rw [X1, X2, X3, ← om1, ← om2, ← om3, ← om4, ← om5, ← om6]
    subst hr
    ring_nf
  have hq15 : ‖q ^ 5‖ < 1 := h5
  have key3 : ramanujanTheta (-q ^ 2) (-q ^ 3) =
      (qPochhammerInfinity ((r ^ 2) ^ 3) ((q ^ 5) ^ 3) *
          qPochhammerInfinity ((q ^ 2 * r) ^ 3) ((q ^ 5) ^ 3) *
          qPochhammerInfinity ((q ^ 2 * r ^ 2) ^ 3) ((q ^ 5) ^ 3) *
          qPochhammerInfinity ((q ^ 4 * r) ^ 3) ((q ^ 5) ^ 3) *
          qPochhammerInfinity ((q * r ^ 2) ^ 3) ((q ^ 5) ^ 3) *
          qPochhammerInfinity ((q ^ 3 * r) ^ 3) ((q ^ 5) ^ 3)) *
        ramanujanTheta (-q ^ 3) (-q ^ 12) := by
    rw [theta_pow_prod q hq hq0 2 3 (by norm_num), theta_pow_prod q hq hq0 3 12 (by norm_num)]
    rw [show (2 + 3 : ℕ) = 5 by norm_num, show (3 + 12 : ℕ) = 15 by norm_num]
    simp only [eulerFunction]
    rw [RNotes.PartII.Chapter03.Entry_3_4_5.qPochhammerInfinity_parameter_mod_three (q ^ 2) (q ^ 5) h5,
      RNotes.PartII.Chapter03.Entry_3_4_5.qPochhammerInfinity_parameter_mod_three (q ^ 3) (q ^ 5) h5,
      RNotes.PartII.Chapter03.Entry_3_4_5.qPochhammerInfinity_parameter_mod_three (q ^ 5) (q ^ 5) h5]
    subst hr
    ring_nf
  have hY : ramanujanTheta (-q ^ 3) (-q ^ 12) ≠ 0 :=
    theta_neg_ne_zero _ _ (norm_pow_lt_one' q hq 3 (by norm_num))
      (norm_pow_lt_one' q hq 12 (by norm_num))
  unfold part04LiteralStatement
  have hdiv : ∀ W F : ℂ, W * ramanujanTheta (-q ^ 3) (-q ^ 12) * F /
      ramanujanTheta (-q ^ 3) (-q ^ 12) = W * F := fun W F => by
    field_simp
  rw [key3, hdiv]
  linear_combination key2 - key1

theorem part04 (q r : ℂ) (h : printedDomain q r) : part04LiteralStatement q := by
  obtain ⟨hq, hr⟩ := h
  by_cases hq0 : q = 0
  · subst hq0
    simp [part04LiteralStatement, A_zero, B_zero, theta_zero_zero]
  exact part04_of_ne_zero q r hq hr hq0

theorem entry_8_2_1 (q r : ℂ) (h : printedDomain q r) :
    part01LiteralStatement q ∧ part02LiteralStatement q r ∧ part03LiteralStatement q ∧
      part04LiteralStatement q :=
  ⟨part01 q h.1, part02 q r h, part03 q h.1, part04 q r h⟩

end RNotes.PartII.Chapter08.Entry_8_2_1


