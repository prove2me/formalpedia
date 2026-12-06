-- Prove2me | Definitions.hex_5a.hex_03.Def_RNotes_PartI_Chapter05_Entry_5_4_2
-- name    : RNotes_PartI_Chapter05_Entry_5_4_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:19:50.419829+00:00
-- url     : https://prove2.me/theorems/5a03a7e4-da87-5363-aea1-3e1f4bc26844
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_4_2
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_4_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_4_2 of the rnote repository at 70aab5fc.

import Definitions.hex_d8.hex_36.Def_RNotes_PartI_Chapter05_ClassInvariantDefs
import Definitions.hex_d6.hex_cc.Def_RNotes_PartI_Chapter05_ClassInvariantAlgebra
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_78.hex_c2.Def_RNotes_PartI_Chapter05_ClassInvariantValues

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.4.2 (Lost Notebook p. 47)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 138,
one-based PDF page 146.

*Entry 5.4.2.* Let `K, K', L, L'` denote complete elliptic integrals of the first
kind associated with the moduli `k, k', ℓ, ℓ'`.  If `K'/K = √39`,
`L'/L = √(13/3)`, and `t := t_39 := (k_39 k'_39 / (ℓ_{13/3} ℓ'_{13/3}))^{1/12}`, then
`1 - t/(1 - t^2/(1 - t^3/1)) = 0`.                                   (5.4.10)
Moreover,
`t_39 = e^{-π√(13/3)/12} (-q_{13/3}; q_{13/3}^2)_∞ / (-q_{13/3}^3; q_{13/3}^6)_∞`, (5.4.11)
with `q_{13/3} = e^{-π√(13/3)}`.

Encoding: `k` is a singular modulus `k_39`, `l` a singular modulus `ℓ_{13/3}`;
`(a;b)_∞` is `RNotes.qPochhammerInfinity a b` over `ℂ`.

Numerical check (mpmath, 40 digits, theta-function moduli): (5.4.10) residual
`2.3e-41`, (5.4.11) residual `0` (to 40 digits).  Verdict: TRUE.

Proof: Via ClassInvariantAlgebra.cf39 (Q17639).
-/

namespace RNotes.PartI.Chapter05.Entry_5_4_2

open RNotes RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ClassInvariantAlgebra

/-- `t_39 = (k k' / (ℓ ℓ'))^{1/12}`. -/
noncomputable def t (k l : ℝ) : ℝ := (k * compl k / (l * compl l)) ^ ((1 : ℝ) / 12)

/-- `q_{13/3} = e^{-π√(13/3)}`. -/
noncomputable def q133 : ℝ := Real.exp (-Real.pi * Real.sqrt (13 / 3))

private theorem e542_radicand_pos (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (x : ℝ) : 0 < 1 - a ^ 2 * Real.sin x ^ 2 := by
  have ha2 : a ^ 2 < 1 := by
    simpa using (pow_lt_pow_left₀ ha1 ha0 (n := 2) (by decide))
  have hm : a ^ 2 * Real.sin x ^ 2 ≤ a ^ 2 := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one x) (sq_nonneg a))
  exact sub_pos.mpr (hm.trans_lt ha2)

private theorem e542_integrand_continuous (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Continuous (fun x : ℝ => 1 / Real.sqrt (1 - a ^ 2 * Real.sin x ^ 2)) := by
  have hs : Continuous (fun x : ℝ => Real.sqrt (1 - a ^ 2 * Real.sin x ^ 2)) := by
    fun_prop
  exact Continuous.div₀ continuous_const hs
    (fun x => (Real.sqrt_pos.2 (e542_radicand_pos a ha0 ha1 x)).ne')

private theorem e542_K_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < 1) : completeEllipticK a ≤ completeEllipticK b := by
  have hb0 : 0 ≤ b := ha.trans hab
  have ha1 : a < 1 := hab.trans_lt hb
  unfold completeEllipticK
  refine intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
    ((e542_integrand_continuous a ha ha1).intervalIntegrable _ _)
    ((e542_integrand_continuous b hb0 hb).intervalIntegrable _ _) ?_
  intro x _
  have hm : a ^ 2 * Real.sin x ^ 2 ≤ b ^ 2 * Real.sin x ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2) (sq_nonneg (Real.sin x))
  exact one_div_le_one_div_of_le
    (Real.sqrt_pos.2 (e542_radicand_pos b hb0 hb x))
    (Real.sqrt_le_sqrt (sub_le_sub_left hm 1))

private theorem e542_K_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 < completeEllipticK a := by
  have hm := e542_K_mono (a := 0) (b := a) (by norm_num) ha0 ha1
  have hzero : completeEllipticK 0 = Real.pi / 2 := by
    simp [completeEllipticK, intervalIntegral.integral_const, smul_eq_mul]
  rw [hzero] at hm
  exact lt_of_lt_of_le (by positivity) hm

private theorem e542_compl {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < compl a ∧ compl a < 1 ∧ compl a ^ 2 = 1 - a ^ 2 := by
  have ha2 : a ^ 2 < 1 := by
    simpa using (pow_lt_pow_left₀ ha1 ha0.le (n := 2) (by decide))
  have hrad : 0 < 1 - a ^ 2 := sub_pos.mpr ha2
  refine ⟨Real.sqrt_pos.2 hrad, ?_, Real.sq_sqrt hrad.le⟩
  unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
  have hlt : 1 - a ^ 2 < (1 : ℝ) := by
    linarith [pow_pos ha0 2]
  simpa using (Real.sqrt_lt_sqrt hrad.le hlt)

private theorem e542_small {n a : ℝ} (hn : 1 < n) (ha : IsSingularModulus n a) :
    a ^ 2 < 1 / 2 := by
  have hc := e542_compl ha.1 ha.2.1
  have hsqrt : 1 < Real.sqrt n := by
    simpa using (Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) hn)
  have hr : 1 < completeEllipticK (compl a) / completeEllipticK a := by
    rw [ha.2.2]
    exact hsqrt
  have hKlt : completeEllipticK a < completeEllipticK (compl a) :=
    (one_lt_div (e542_K_pos ha.1.le ha.2.1)).mp hr
  have hac : a < compl a := by
    by_contra! h
    exact (not_le_of_gt hKlt) (e542_K_mono hc.1.le h ha.2.1)
  have hs : a ^ 2 < compl a ^ 2 :=
    pow_lt_pow_left₀ hac ha.1.le (by decide)
  rw [hc.2.2] at hs
  linarith

/-- t_39 is positive and less than 1. -/
theorem t_pos (k l : ℝ) (hk : IsSingularModulus 39 k)
    (hl : IsSingularModulus (13 / 3) l) : 0 < t k l ∧ t k l < 1 := by
  have hkc := e542_compl hk.1 hk.2.1
  have hlc := e542_compl hl.1 hl.2.1
  have hkK := e542_K_pos hk.1.le hk.2.1
  have hlK := e542_K_pos hl.1.le hl.2.1
  have hlcK := e542_K_pos hlc.1.le hlc.2.1
  have hkl : k < l := by
    by_contra! h
    have hcomp : compl k ≤ compl l := by
      unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
      exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hl.1.le h 2) 1)
    have hnum := e542_K_mono hkc.1.le hcomp hlc.2.1
    have hden := e542_K_mono hl.1.le h hk.2.1
    have hr : completeEllipticK (compl k) / completeEllipticK k ≤
        completeEllipticK (compl l) / completeEllipticK l := by
      calc
        _ ≤ completeEllipticK (compl l) / completeEllipticK k :=
          div_le_div_of_nonneg_right hnum hkK.le
        _ ≤ _ := div_le_div_of_nonneg_left hlcK.le hlK hden
    rw [hk.2.2, hl.2.2] at hr
    exact (not_le_of_gt (Real.sqrt_lt_sqrt
      (show (0 : ℝ) ≤ 13 / 3 by norm_num)
      (show (13 / 3 : ℝ) < 39 by norm_num))) hr
  have hks := e542_small (show (1 : ℝ) < 39 by norm_num) hk
  have hls := e542_small (show (1 : ℝ) < 13 / 3 by norm_num) hl
  have hkl2 : k ^ 2 < l ^ 2 := pow_lt_pow_left₀ hkl hk.1.le (by decide)
  have hkp : 0 < k * compl k := mul_pos hk.1 hkc.1
  have hlp : 0 < l * compl l := mul_pos hl.1 hlc.1
  have hd : 0 < (l ^ 2 - k ^ 2) * (1 - k ^ 2 - l ^ 2) :=
    mul_pos (sub_pos.mpr hkl2) (by linarith)
  have hp2 : (k * compl k) ^ 2 < (l * compl l) ^ 2 := by
    calc
      (k * compl k) ^ 2 = k ^ 2 * (1 - k ^ 2) := by rw [mul_pow, hkc.2.2]
      _ < l ^ 2 * (1 - l ^ 2) := by nlinarith only [hd]
      _ = (l * compl l) ^ 2 := by rw [mul_pow, hlc.2.2]
  have hp : k * compl k < l * compl l := lt_of_pow_lt_pow_left₀ 2 hlp.le hp2
  have hr : 0 < k * compl k / (l * compl l) := div_pos hkp hlp
  have hr1 : k * compl k / (l * compl l) < 1 := (div_lt_one hlp).mpr hp
  unfold t
  exact ⟨Real.rpow_pos_of_pos hr _, Real.rpow_lt_one hr.le hr1 (by norm_num)⟩

private theorem e542_cancel_products {c a b P Q U V : ℂ}
    (hc : c ≠ 0) (hb : b ≠ 0)
    (hP : P * V = 1) (hQ : Q * U = 1) :
    (c * a * P) / (c * b * Q) = (a / b) * U / V := by
  have hQ0 : Q ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hQ
    exact zero_ne_one hQ
  have hV0 : V ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hP
    exact zero_ne_one hP
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hc hb) hQ0) hV0).2
  calc
    (c * a * P) * V = (c * a) * (P * V) := by ring
    _ = c * a := by rw [hP, mul_one]
    _ = (c * a) * (Q * U) := by rw [hQ, mul_one]
    _ = (a / b * U) * (c * b * Q) := by
      field_simp [hb] <;> ring

/-- Entry 5.4.2, (5.4.11). -/
theorem entry_5_4_2_product (k l : ℝ) (hk : IsSingularModulus 39 k)
    (hl : IsSingularModulus (13 / 3) l) :
    ((t k l : ℝ) : ℂ) =
      (Real.exp (-Real.pi * Real.sqrt (13 / 3) / 12) : ℂ) *
        qPochhammerInfinity (-(q133 : ℂ)) ((q133 : ℂ) ^ 2) /
          qPochhammerInfinity (-(q133 : ℂ) ^ 3) ((q133 : ℂ) ^ 6) := by
  have hkp : 0 < k * compl k :=
    mul_pos hk.1 (e542_compl hk.1 hk.2.1).1
  have hlp : 0 < l * compl l :=
    mul_pos hl.1 (e542_compl hl.1 hl.2.1).1
  have hratio :
      ((t k l : ℝ) : ℂ) =
        (((k * compl k) ^ ((1 : ℝ) / 12) : ℝ) : ℂ) /
        (((l * compl l) ^ ((1 : ℝ) / 12) : ℝ) : ℂ) := by
    unfold t
    rw [Real.div_rpow hkp.le hlp.le, Complex.ofReal_div]
  have hsqrt : Real.sqrt (39 : ℝ) = 3 * Real.sqrt (13 / 3) := by
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = (3 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show (39 : ℝ) = 9 * (13 / 3) by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), h9]
  have hnomeR : Real.exp (-Real.pi * Real.sqrt 39) = q133 ^ (3 : ℕ) := by
    unfold q133
    rw [hsqrt, show -Real.pi * (3 * Real.sqrt (13 / 3)) =
      (3 : ℝ) * (-Real.pi * Real.sqrt (13 / 3)) by ring]
    exact Real.exp_nat_mul (-Real.pi * Real.sqrt (13 / 3)) 3
  have hnomeC : (Real.exp (-Real.pi * Real.sqrt 39) : ℂ) =
      (q133 : ℂ)^3 := by
    rw [← Complex.ofReal_pow]
    exact congrArg Complex.ofReal hnomeR
  have hq0 : 0 < q133 := Real.exp_pos _
  have hq1 : q133 < 1 := by
    unfold q133
    apply Real.exp_lt_one_iff.mpr
    have hr : 0 < Real.sqrt (13 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hp := mul_pos Real.pi_pos hr
    rw [neg_mul]
    exact neg_neg_of_pos hp
  have hq : ‖(q133 : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hq3 : ‖(q133 : ℂ)^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hP := RNotes.PartI.Chapter05.ThetaConstants.alternating_product_mul
    ((q133 : ℂ)^3) hq3
  rw [show ((q133 : ℂ)^3)^2 = (q133 : ℂ)^6 by ring] at hP
  have hQ := RNotes.PartI.Chapter05.ThetaConstants.alternating_product_mul
    (q133 : ℂ) hq
  have hkprod := RNotes.PartI.Chapter05.ClassInvariantBridge.singular_modulus_product
    39 k (by norm_num) hk
  rw [hnomeC] at hkprod
  have hlprod := RNotes.PartI.Chapter05.ClassInvariantBridge.singular_modulus_product
    (13 / 3) l (by norm_num) hl
  change Complex.ofReal ((l * compl l) ^ ((1 : ℝ) / 12)) =
    Complex.ofReal ((2 : ℝ) ^ ((1 : ℝ) / 6)) *
      Complex.ofReal (Real.exp (-Real.pi * Real.sqrt (13 / 3) / 24)) *
      qPochhammerInfinity (q133 : ℂ) (-(q133 : ℂ)) at hlprod
  have hscalar :
      (Real.exp (-Real.pi * Real.sqrt 39 / 24) : ℂ) /
        (Real.exp (-Real.pi * Real.sqrt (13 / 3) / 24) : ℂ) =
      (Real.exp (-Real.pi * Real.sqrt (13 / 3) / 12) : ℂ) := by
    rw [← Complex.ofReal_div, ← Real.exp_sub, hsqrt]
    rw [show -Real.pi * (3 * Real.sqrt (13 / 3)) / 24 -
      (-Real.pi * Real.sqrt (13 / 3) / 24) =
        -Real.pi * Real.sqrt (13 / 3) / 12 by ring]
  have hc : Complex.ofReal ((2 : ℝ) ^ ((1 : ℝ) / 6)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  have hb : (Real.exp (-Real.pi * Real.sqrt (13 / 3) / 24) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [hratio, hkprod, hlprod, ← hscalar]
  exact e542_cancel_products hc hb hP hQ

/-- t_39 satisfies the algebraic equation u^4 - u^3 - u^2 - u + 1 = 0. -/
theorem t_eqn (k l : ℝ) (hk : IsSingularModulus 39 k)
    (hl : IsSingularModulus (13 / 3) l) :
    t k l ^ 4 - t k l ^ 3 - t k l ^ 2 - t k l + 1 = 0 := by
  have hq0 : 0 < q133 := Real.exp_pos _
  have hq1 : q133 < 1 := by
    unfold q133
    apply Real.exp_lt_one_iff.mpr
    have hr : 0 < Real.sqrt (13 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hp := mul_pos Real.pi_pos hr
    rw [neg_mul]
    exact neg_neg_of_pos hp
  have hqabs : |q133| < 1 := by
    simpa only [abs_of_pos hq0] using hq1
  have hq2 : |q133 ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hqabs (by decide)
  have hq6 : |q133 ^ 6| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hqabs (by decide)
  have hnum := RNotes.PartI.Chapter05.ThetaConstants.ofReal_realQPoch
    (-q133) (q133 ^ 2) hq2
  have hden := RNotes.PartI.Chapter05.ThetaConstants.ofReal_realQPoch
    (-(q133 ^ 3)) (q133 ^ 6) hq6
  simp only [RNotes.PartI.Chapter05.ThetaConstants.realQPoch,
    Complex.ofReal_neg, Complex.ofReal_pow] at hnum hden
  have hcast := entry_5_4_2_product k l hk hl
  rw [← hnum, ← hden, ← Complex.ofReal_mul, ← Complex.ofReal_div] at hcast
  have hval : t k l = RNotes.PartI.Chapter05.ClassInvariantValues.productRatio39 := by
    change t k l =
      Real.exp (-Real.pi * Real.sqrt (13 / 3) / 12) *
        (qPochhammerInfinity (-(q133 : ℂ)) ((q133 : ℂ) ^ 2)).re /
          (qPochhammerInfinity (-((q133 : ℂ) ^ 3)) ((q133 : ℂ) ^ 6)).re
    exact Complex.ofReal_injective hcast
  rw [hval]
  exact RNotes.PartI.Chapter05.ClassInvariantValues.productRatio39_eqn

/-- Entry 5.4.2, (5.4.10). -/
theorem entry_5_4_2_cf (k l : ℝ) (hk : IsSingularModulus 39 k)
    (hl : IsSingularModulus (13 / 3) l) :
    1 - t k l / (1 - t k l ^ 2 / (1 - t k l ^ 3 / 1)) = 0 := by
  have hpos := t_pos k l hk hl
  have heq := t_eqn k l hk hl
  exact cf39 (t k l) hpos.1 hpos.2 heq

end RNotes.PartI.Chapter05.Entry_5_4_2


