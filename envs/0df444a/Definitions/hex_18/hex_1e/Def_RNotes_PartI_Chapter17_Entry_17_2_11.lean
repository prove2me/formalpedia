-- Prove2me | Definitions.hex_18.hex_1e.Def_RNotes_PartI_Chapter17_Entry_17_2_11
-- name    : RNotes_PartI_Chapter17_Entry_17_2_11
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:06:53.48998+00:00
-- url     : https://prove2.me/theorems/181ecd39-b304-5c7b-ac92-5cfe5062f64c
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_11
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_11` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_11 of the rnote repository at 10f18208.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_d0.hex_74.Def_RNotes_PartI_Chapter02_RRQuinticProduct
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.11

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.11.
The statement is the proposition `RNotes.PartI.Chapter17.e17211` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_11

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter01.Entry_1_3_1_Products
  (U U_ne_zero reciprocal_identity norm_power_lt_one)
open RNotes.PartI.Chapter02.RRQuinticProduct (rr_quintic_product_mul_pow)
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable)

-- The real part in the statement is the actual positive real product.
private theorem euler_real_cast (x : ℝ) (hx : |x| < 1) :
    (qPochR x x : ℂ) = eulerFunction (x : ℂ) := by
  have hm := (qPochR_multipliable x x hx).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  calc
    (qPochR x x : ℂ) =
        ∏' n : ℕ, Complex.ofRealHom (1 - x * x^n) := hm
    _ = eulerFunction (x : ℂ) := by
      unfold eulerFunction qPochhammerInfinity
      apply tprod_congr
      intro n
      simp only [qPochhammerFactor, Complex.ofRealHom_eq_coe,
        Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_pow]

private theorem f_bridge (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (f x : ℂ) = eulerFunction (x : ℂ) ∧ 0 < f x := by
  have hx : |x| < 1 := by simpa only [abs_of_pos hx0] using hx1
  have hc := euler_real_cast x hx
  have he : f x = qPochR x x := by
    simpa only [f, eulerFunction, Complex.ofReal_re] using
      (congrArg Complex.re hc).symm
  rw [he]
  exact ⟨hc, qPochR_pos x x hx hx⟩

-- Polynomial consequence of the first and fifth reciprocal RR identities.
private theorem inverse_fifth_poly (z : ℂ) (hz : z ≠ 0) :
    1 / z^5 - z^5 - 11 =
      (1/z-1-z)^5 + 5*(1/z-1-z)^4 + 15*(1/z-1-z)^3 +
        25*(1/z-1-z)^2 + 25*(1/z-1-z) := by
  field_simp [hz] <;> ring

private theorem euler_ratio_poly (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let p := f q / (q * f (q^25))
    f (q^5)^6 / (q^5 * f (q^25)^6) =
      p^5 + 5*p^4 + 15*p^3 + 25*p^2 + 25*p := by
  let p : ℝ := f q / (q * f (q^25))
  change f (q^5)^6 / (q^5 * f (q^25)^6) =
    p^5 + 5*p^4 + 15*p^3 + 25*p^2 + 25*p
  have hq : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have h5 : q^5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have h25 : q^25 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hf := f_bridge q hq0 hq1
  have hf5 := f_bridge (q^5) (pow_pos hq0 5) h5
  have hf25 := f_bridge (q^25) (pow_pos hq0 25) h25
  have hc5 : (f (q^5) : ℂ) = eulerFunction ((q : ℂ)^5) := by
    simpa only [Complex.ofReal_pow] using hf5.1
  have hc25 : (f (q^25) : ℂ) = eulerFunction ((q : ℂ)^25) := by
    simpa only [Complex.ofReal_pow] using hf25.1
  have he25 : eulerFunction ((q : ℂ)^25) ≠ 0 := by
    rw [← hc25]
    exact_mod_cast hf25.2.ne'
  have hU : U ((q : ℂ)^5) ≠ 0 :=
    U_ne_zero _ (norm_power_lt_one _ hq 5 (by decide))
  let z : ℂ := (q : ℂ) * U ((q : ℂ)^5)
  have hz : z ≠ 0 := mul_ne_zero hqC hU
  have hrec := reciprocal_identity (q : ℂ) hq
  have hp : (p : ℂ) = 1/z-1-z := by
    have hpc : (p : ℂ) =
        eulerFunction (q : ℂ) / ((q : ℂ) * eulerFunction ((q : ℂ)^25)) := by
      dsimp [p]
      push_cast
      rw [hf.1, hc25]
    rw [hpc, hrec]
    dsimp [z]
    field_simp [hqC, hU, he25] <;> ring
  have hquint := rr_quintic_product_mul_pow (q : ℂ) hq hqC
  change 1/z^5-z^5 = 11 + eulerFunction ((q : ℂ)^5)^6 /
    ((q : ℂ)^5 * eulerFunction ((q : ℂ)^25)^6) at hquint
  have hpoly := inverse_fifth_poly z hz
  rw [← hp] at hpoly
  have hfin : eulerFunction ((q : ℂ)^5)^6 /
      ((q : ℂ)^5 * eulerFunction ((q : ℂ)^25)^6) =
      (p : ℂ)^5 + 5*(p : ℂ)^4 + 15*(p : ℂ)^3 +
        25*(p : ℂ)^2 + 25*(p : ℂ) := by
    calc
      _ = 1/z^5-z^5-11 := by rw [hquint]; ring
      _ = _ := hpoly
  rw [← hc5, ← hc25] at hfin
  exact_mod_cast hfin

private theorem scalar_finish (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b^6 = (a*b)^5 + 5*(a*b)^4 + 15*(a*b)^3 +
      25*(a*b)^2 + 25*(a*b)) :
    (a*b)^2 + (5/(a*b))^2 + 5*(a*b+5/(a*b)) + 15 = (b/a)^3 := by
  apply mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero ha hb))
  calc
    _ = (a*b)^5 + 5*(a*b)^4 + 15*(a*b)^3 +
        25*(a*b)^2 + 25*(a*b) := by
      field_simp [ha, hb] <;> ring
    _ = b^6 := h.symm
    _ = _ := by field_simp [ha, hb] <;> ring

/-- Entry 17.2.11: `e17211` holds for all parameters. -/
theorem entry_17_2_11 (q : ℝ) : RNotes.PartI.Chapter17.e17211 q := by
  unfold RNotes.PartI.Chapter17.e17211
  intro hq
  obtain ⟨hq0, hq1⟩ := hq
  let a : ℝ := set3u q 5
  let b : ℝ := set3v q 5
  change (a*b)^2 + (5/(a*b))^2 + 5*(a*b+5/(a*b)) + 15 = (b/a)^3
  have h5 : q^5 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have h25 : q^25 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hf0 := (f_bridge q hq0 hq1).2
  have hf5 := (f_bridge (q^5) (pow_pos hq0 5) h5).2
  have hf25 := (f_bridge (q^25) (pow_pos hq0 25) h25).2
  have ha : a = f q / (q ^ (1/6 : ℝ) * f (q^5)) := by
    dsimp only [a, set3u, rp]
    norm_num
  have hb : b = f (q^5) / (q ^ (5/6 : ℝ) * f (q^25)) := by
    dsimp only [b, set3v, rp]
    norm_num
  have hr1 := Real.rpow_pos_of_pos hq0 (1/6 : ℝ)
  have hr5 := Real.rpow_pos_of_pos hq0 (5/6 : ℝ)
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact (div_pos hf0 (mul_pos hr1 hf5)).ne'
  have hb0 : b ≠ 0 := by
    rw [hb]
    exact (div_pos hf5 (mul_pos hr5 hf25)).ne'
  have hroot : q ^ (1/6 : ℝ) * q ^ (5/6 : ℝ) = q := by
    rw [← Real.rpow_add hq0]
    norm_num
  have hroot6 : (q ^ (5/6 : ℝ))^6 = q^5 := by
    rw [← Real.rpow_mul_natCast hq0.le]
    norm_num
  have hab : a*b = f q / (q*f (q^25)) := by
    rw [ha, hb]
    calc
      _ = f q / ((q ^ (1/6 : ℝ) * q ^ (5/6 : ℝ))*f (q^25)) := by
        field_simp [hr1.ne', hr5.ne', hf5.ne', hf25.ne'] <;> ring
      _ = _ := by rw [hroot]
  have hb6 : b^6 = f (q^5)^6 / (q^5 * f (q^25)^6) := by
    rw [hb, div_pow, mul_pow, hroot6]
  have h := euler_ratio_poly q hq0 hq1
  change f (q^5)^6 / (q^5 * f (q^25)^6) =
    (f q/(q*f (q^25)))^5 + 5*(f q/(q*f (q^25)))^4 +
      15*(f q/(q*f (q^25)))^3 + 25*(f q/(q*f (q^25)))^2 +
      25*(f q/(q*f (q^25))) at h
  rw [← hb6, ← hab] at h
  exact scalar_finish a b ha0 hb0 h

end RNotes.PartI.Chapter17.Entry_17_2_11


