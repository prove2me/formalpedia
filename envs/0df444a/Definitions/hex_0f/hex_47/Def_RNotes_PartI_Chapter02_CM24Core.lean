-- Prove2me | Definitions.hex_0f.hex_47.Def_RNotes_PartI_Chapter02_CM24Core
-- name    : RNotes_PartI_Chapter02_CM24Core
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:35:46.469843+00:00
-- url     : https://prove2.me/theorems/0f4703cb-872e-5d0c-a3bf-f3184fc71e47
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.CM24Core
-- statement:
--   Support module `RNotes.PartI.Chapter02.CM24Core` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.CM24Core of the rnote repository at 10f18208.

import Definitions.hex_6b.hex_a6.Def_RNotes_PartI_Chapter02_AlgebraicReciprocity
import Definitions.hex_d0.hex_74.Def_RNotes_PartI_Chapter02_RRQuinticProduct
import Definitions.hex_a2.hex_7c.Def_RNotes_PartI_Chapter02_RRRealConvergence
import Definitions.hex_96.hex_56.Def_RNotes_PartI_Chapter02_SpecialValueReduction
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# CM value machinery for Entry 2.4.1-2.4.4

This file provides the core infrastructure for proving Entry 2.4.1-2.4.4,
which evaluate S(q) at CM points with discriminants involving 5.

Key components:
1. signedRRAt: the signed RR fifth-power identity at real q
2. K_eq_P: relates AlgebraicReciprocity.K to SpecialValueReduction.P
3. entry_of_K: extracts S value from a known K value
4. K_self5: the K value at a = 1/sqrt(5) for Entry 2.4.1
-/

namespace RNotes.PartI.Chapter02.CM24Core

open Filter
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.SpecialValueReduction
open RNotes.PartI.Chapter01.Entry_1_3_1_Products (U residueProduct)
open RNotes.PartI.Chapter03.RRThetaBridge
  (S_eq_rrUnit rrUnitR_cast rrUnitC qPochR_cast)

private lemma euler_cast (x : ℝ) (hx : |x| < 1) :
    (qPochR x x : ℂ) = RNotes.eulerFunction (x : ℂ) :=
  qPochR_cast x x hx

private lemma unitC_eq_U (z : ℂ) : rrUnitC z = U z := by
  unfold rrUnitC U residueProduct
  simp only [pow_one]

private lemma fifth_root (x : ℝ) (hx : 0 < x) :
    (x ^ ((1 : ℝ)/5))^5 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

/-- The signed RR fifth-power identity at real q in (0,1). -/
theorem signedRRAt (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    SpecialValueReduction.SignedRRAt x := by
  let r : ℝ := x^((1 : ℝ)/5)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hx _
  have hr1 : r < 1 := Real.rpow_lt_one hx.le hx1 (by norm_num)
  have hr5 : r^5 = x := fifth_root x hx
  have hr25 : r^25 = x^5 := by
    calc
      r^25 = (r^5)^5 := by ring
      _ = x^5 := by rw [hr5]
  have h5 : (-r : ℂ)^5 = -(x : ℂ) := by
    have h : (-r)^5 = -x := by rw [show (-r)^5 = -(r^5) by ring, hr5]
    exact_mod_cast h
  have h25 : (-r : ℂ)^25 = ((-(x^5) : ℝ) : ℂ) := by
    have h : (-r)^25 = -(x^5) := by
      rw [show (-r)^25 = -(r^25) by ring, hr25]
    exact_mod_cast h
  have hxc : |-x| < 1 := by simpa [abs_of_pos hx] using hx1
  have hx5 : x^5 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  have hx5c : |-(x^5)| < 1 := by
    simpa [abs_of_pos (pow_pos hx 5)] using hx5
  have hrc : ‖(-r : ℂ)‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0] using hr1
  have hrc0 : (-r : ℂ) ≠ 0 := by
    have hr : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    exact neg_ne_zero.mpr hr
  have hs : (S x : ℂ) = (r : ℂ)*U (-(x : ℂ)) := by
    rw [S_eq_rrUnit x hx hx1, Complex.ofReal_mul,
      rrUnitR_cast (-x) hxc, unitC_eq_U, Complex.ofReal_neg]
  have hsneg : ((-S x : ℝ) : ℂ) = (-r : ℂ)*U (-(x : ℂ)) := by
    rw [Complex.ofReal_neg, hs, neg_mul]
  have hc := RRQuinticProduct.rr_quintic_product_mul_pow
    (-r : ℂ) hrc hrc0
  rw [h5,h25, ← hsneg] at hc
  rw [← Complex.ofReal_neg x] at hc
  rw [← euler_cast (-x) hxc,
    ← euler_cast (-(x^5)) hx5c] at hc
  -- Normalize the remaining cast of -x before descending to ℝ.
  have hh :
      1/(-S x)^5 - (-S x)^5 =
        11 + qPochR (-x) (-x)^6 /
          ((-x)*qPochR (-(x^5)) (-(x^5))^6) := by
    exact_mod_cast hc
  rw [show (-S x)^5 = -(S x^5) by ring] at hh
  simp only [div_neg, neg_mul, sub_neg_eq_add] at hh
  unfold SpecialValueReduction.SignedRRAt SpecialValueReduction.P f
  linarith only [hh]

-- Use qualified AlgebraicReciprocity names to avoid the two A/P notations.
local notation "qN" => AlgebraicReciprocity.q
local notation "K" => AlgebraicReciprocity.K
local notation "AA" => AlgebraicReciprocity.A

theorem nome_pos (a : ℝ) : 0 < qN a := Real.exp_pos _
theorem nome_lt_one (a : ℝ) (ha : 0 < a) : qN a < 1 := by
  unfold AlgebraicReciprocity.q
  apply Real.exp_lt_one_iff.mpr
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) ha

private theorem nome_five (a : ℝ) : qN (5*a) = qN a^5 := by
  unfold AlgebraicReciprocity.q
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num <;> ring

/-- Relates AlgebraicReciprocity.K to SpecialValueReduction.P. -/
theorem K_eq_P (a : ℝ) (ha : 0 < a) :
    K a = SpecialValueReduction.P (qN a) := by
  have hq0 := nome_pos a
  have hq1 := nome_lt_one a ha
  have h5 : qN a^5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hf5 := SpecialValueReduction.f_pos (qN a^5) (pow_pos hq0 _) h5
  have he :
      Real.exp (-Real.pi*(5*a)/24)^6 =
        qN a*Real.exp (-Real.pi*a/24)^6 := by
    unfold AlgebraicReciprocity.q
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num <;> ring
  unfold AlgebraicReciprocity.K AlgebraicReciprocity.A
    AlgebraicReciprocity.F SpecialValueReduction.P
  rw [nome_five a]
  simp only [div_pow, mul_pow]
  rw [he]
  field_simp [hq0.ne', hf5.ne', Real.exp_ne_zero] <;> ring

/-- The radical extraction: 1/s^5 - s^5 = c implies s^5 = sqrt(c^2+1) - c. -/
noncomputable def radical (c : ℝ) : ℝ := Real.sqrt (c^2+1)-c

/-- Extract S value from a known K value at a CM point. -/
theorem entry_of_K (a k : ℝ) (ha : 0 < a)
    (hk : K a = k) :
    ∃ s : ℝ, Tendsto (srApprox (qN a)) atTop (nhds s) ∧
      s^5 = radical ((k-11)/2) := by
  have hq0 := nome_pos a
  have hq1 := nome_lt_one a ha
  obtain ⟨ht, hp⟩ := RRRealConvergence.srApprox_tendsto_S (qN a) hq0 hq1
  have hd := signedRRAt (qN a) hq0 hq1
  unfold SpecialValueReduction.SignedRRAt at hd
  rw [← K_eq_P a ha, hk] at hd
  refine ⟨S (qN a), ht, ?_⟩
  unfold radical
  exact positive_root_of_inv_sub ((k-11)/2) (S (qN a)^5)
    (pow_pos hp 5) (by linarith only [hd])

/-- The special parameter a = 1/sqrt(5) for Entry 2.4.1. -/
noncomputable def self5 : ℝ := 1/Real.sqrt 5
theorem self5_pos : 0 < self5 := one_div_pos.mpr (Real.sqrt_pos.2 (by norm_num))

theorem self5_fixed : 1/(5*self5) = self5 := by
  have hs : 0 < Real.sqrt (5:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt (5:ℝ))^2=5 := Real.sq_sqrt (by norm_num)
  unfold self5
  field_simp [hs.ne'] <;> nlinarith

/-- A(1/sqrt(5))^2 = sqrt(5) via A_reciprocity. -/
theorem A_self5_sq : AA self5^2 = Real.sqrt 5 := by
  have h := AlgebraicReciprocity.A_reciprocity self5 self5_pos
  rw [self5_fixed] at h
  simpa only [pow_two] using h

/-- K(1/sqrt(5)) = 5*sqrt(5). -/
theorem K_self5 : K self5 = 5*Real.sqrt 5 := by
  unfold AlgebraicReciprocity.K
  rw [show (6:ℕ)=2*3 by decide,pow_mul,A_self5_sq]
  calc
    Real.sqrt (5:ℝ)^3 = Real.sqrt 5^2 * Real.sqrt 5 := by ring
    _ = 5*Real.sqrt 5 := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

/-- q(1/sqrt(5)) = exp(-pi/sqrt(5)). -/
theorem nome_self5 : qN self5 = Real.exp (-Real.pi / Real.sqrt 5) := by
  unfold AlgebraicReciprocity.q self5
  congr 1
  ring

/-- Entry 2.4.1 via the K value at a = 1/sqrt(5). -/
theorem entry_self5 :
    ∃ s : ℝ, Tendsto (srApprox (Real.exp (-Real.pi / Real.sqrt 5)))
      atTop (nhds s) ∧
      s^5 = radical ((5*Real.sqrt 5-11)/2) := by
  rw [← nome_self5]
  exact entry_of_K self5 (5*Real.sqrt 5) self5_pos K_self5

end RNotes.PartI.Chapter02.CM24Core


