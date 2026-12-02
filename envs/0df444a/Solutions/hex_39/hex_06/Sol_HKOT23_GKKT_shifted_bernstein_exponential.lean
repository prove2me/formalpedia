-- Prove2me | solution 1 for HKOT23.GKKT.shifted_bernstein_exponential
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:36:29.618099+00:00
-- url     : https://prove2.me/submissions/8b73411b-b4de-424b-b963-b6718aca900d

import Mathlib
import Theorems.hex_65.hex_1f.Thm_HKOT23_GKKT_exponential_moment_of_tail
section
set_option autoImplicit false

namespace HKOT23.GKKT

open MeasureTheory Set






theorem bernstein_shift_bound {Ω : Type*} (R : Ω → ℝ) (B a : ℝ)
    (ha : 0 ≤ a) (hB : ∀ x, R x ≤ B) (n : ℕ) (x : Ω) :
    4*max 0 (a*min ((R x)^2) (R x)-320*(n:ℝ)) ≤ 4*(a*max B 0) := by
  have hm : min ((R x)^2) (R x) ≤ max B 0 :=
    (min_le_right _ _).trans ((hB x).trans (le_max_left _ _))
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  apply max_le (mul_nonneg ha (le_max_right _ _))
  nlinarith [mul_le_mul_of_nonneg_left hm ha, Nat.cast_nonneg (α := ℝ) n]



/-- Inverting the quadratic/linear part of a Bernstein exponent. -/
theorem min_square_linear_inverse (a : ℝ) (ha : 0 ≤ a) :
    min ((max (Real.sqrt a) a)^2) (max (Real.sqrt a) a)=a := by
  have hs := Real.sq_sqrt ha
  have hs0 := Real.sqrt_nonneg a
  by_cases h : Real.sqrt a ≤ a
  · rw [max_eq_right h]
    apply min_eq_right
    nlinarith
  · rw [max_eq_left (le_of_not_ge h)]
    rw [hs]
    exact min_eq_left (le_of_not_ge h)








end HKOT23.GKKT

end
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open MeasureTheory Set
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (hRm : Measurable R)
    (B : ℝ) (hB : ∀ x, R x ≤ B) (n : ℕ) (hn : 0 < n)
    (a : ℝ) (ha : 0 < a)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {x | r < R x} ≤
      (81:ℝ)^n*Real.exp (-a*min (r^2) r)) :
    (∫ x, Real.exp ((4*max 0 (a*min ((R x)^2) (R x)-320*(n:ℝ)))/512) ∂μ) ≤ 2 := by
  let Z := fun x => 4*max 0 (a*min ((R x)^2) (R x)-320*(n:ℝ))
  have hZ (x : Ω) : 0 ≤ Z x := mul_nonneg (by norm_num) (le_max_left _ _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hZtail : ∀ t : ℝ, 0 ≤ t → μ.real {x | t ≤ Z x} ≤ 3*Real.exp (-t/4) := by
    intro t ht
    by_cases ht0 : t=0
    · subst t
      simpa using (measureReal_le_one (μ:=μ) (s:={x | (0:ℝ) ≤ Z x})).trans
        (by norm_num : (1:ℝ) ≤ 3)
    have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let L := (320*(n:ℝ)+t/4-1)/a
    have hL : 0 < L := div_pos (by nlinarith) ha
    let r := max (Real.sqrt L) L
    have hr : 0 ≤ r := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
    have hmin : min (r^2) r=L := HKOT23.GKKT.min_square_linear_inverse L hL.le
    have haL : a*L=320*(n:ℝ)+t/4-1 := by dsimp [L]; field_simp
    have hcontain : {x | t ≤ Z x} ⊆ {x | r < R x} := by
      intro x hx
      change t ≤ 4*max 0 (a*min ((R x)^2) (R x)-320*(n:ℝ)) at hx
      have hbase : 0 ≤ a*min ((R x)^2) (R x)-320*(n:ℝ) := by
        by_contra hh
        rw [max_eq_left (le_of_not_ge hh)] at hx
        linarith
      rw [max_eq_right hbase] at hx
      by_contra hh
      change ¬r < R x at hh
      have hsmall : R x ≤ r := le_of_not_gt hh
      have hm := min_le_min (pow_le_pow_left₀ (hR x) hsmall 2) hsmall
      rw [hmin] at hm
      have he := mul_le_mul_of_nonneg_left hm ha.le
      nlinarith
    have h81 : (81:ℝ) ≤ Real.exp 80 := by
      have he := Real.add_one_le_exp (80:ℝ)
      linarith
    calc
      _ ≤ μ.real {x | r < R x} := measureReal_mono hcontain (measure_ne_top μ _)
      _ ≤ (81:ℝ)^n*Real.exp (-a*min (r^2) r) := htail r hr
      _ ≤ (Real.exp 80)^n*Real.exp (-a*L) := by
        rw [hmin]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h81 n)
          (Real.exp_pos _).le
      _ = Real.exp (80*(n:ℝ)-a*L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-t/4) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ ≤ 3*Real.exp (-t/4) := by nlinarith [Real.exp_pos (-t/4)]
  have hZm : Measurable Z := by dsimp [Z]; fun_prop
  have hZB (x : Ω) : Z x ≤ 4*(a*max B 0) := HKOT23.GKKT.bernstein_shift_bound R B a ha.le hB n x
  have he := HKOT23.GKKT.exponential_moment_of_tail μ Z hZ hZm (4*(a*max B 0)) hZB hZtail
  change (∫ x, Real.exp (Z x/512) ∂μ) ≤ 2
  linarith
