-- Prove2me | solution 1 for RoulletRioul2026.lem_entropy_order3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T01:37:12.155094+00:00
-- url     : https://prove2.me/submissions/52b1c288-3057-4285-ad70-fbabc3f019b3

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

open Real Set RoulletRioul2026
noncomputable section
namespace Ternary

lemma sum3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := by
  have e : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [e]
  simp [show (1 : ZMod 3) ≠ 2 by decide, show (0 : ZMod 3) ≠ 2 by decide, add_assoc]

lemma vals (a t : ℝ) :
    cosPert a t 0 = a * cos t ∧
    cosPert a t 1 = -(a * cos t)/2 - √3 / 2 * (a * sin t) ∧
    cosPert a t 2 = -(a * cos t)/2 + √3 / 2 * (a * sin t) := by
  have v : (2 : ZMod 3).val = 2 := by decide
  have c : cos (2 * π / 3) = -(1/2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have s : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  simp only [cosPert, ZMod.val_zero, ZMod.val_one, v, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, mul_zero, zero_div, zero_add, mul_one]
  refine ⟨trivial, ?_, ?_⟩
  · rw [cos_add, c, s]; ring
  · rw [show 2 * π * 2 / 3 = 2 * π - 2 * π / 3 by ring, cos_add, cos_two_pi_sub,
        sin_two_pi_sub, c, s]
    ring

def poly (x : ℝ) := (1/3+x)*log 3 - x - 3/2*x^2 + 3/2*x^3

lemma remainder (x : ℝ) (hx : |x| ≤ 1/6) :
    |negMulLog (1/3+x) - poly x| ≤ 171 * x^4 := by
  have h : |-(3*x)| ≤ 1/2 := by rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]; linarith
  let z := -(3*x)
  let e := z + z^2/2 + z^3/3 + log (1-z)
  have he : |e| ≤ 162*x^4 := by
    have a := abs_log_sub_add_sum_range_le (x := z) (by unfold z; linarith) 3
    norm_num [Finset.sum_range_succ] at a
    refine a.trans ?_
    apply (div_le_iff₀ (by unfold z; linarith : 0 < 1 - |z|)).mpr
    calc
      |z|^4 = 81*x^4 := by rw [Even.pow_abs (by decide : Even 4)]; unfold z; ring
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ 1/2 - |z| by unfold z; linarith) (show 0 ≤ x^4 by positivity)]
  have ha := abs_le.mp hx
  have hb : |1/3+x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have eq : negMulLog (1/3+x) - poly x = -(1/3+x)*e - 9*x^4 := by
    have hl : log (1/3+x) = log (1-z) - log 3 := by
      rw [← log_div (by unfold z; linarith : 1-z ≠ 0) (by norm_num)]
      congr 1
      unfold z
      ring
    rw [negMulLog_eq_neg]
    simp only [hl,poly,e]
    unfold z
    ring
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 9 * x^4)]
  nlinarith [mul_le_mul hb he (abs_nonneg _) zero_le_one]

lemma poly_sum (a t : ℝ) :
    (∑ j, poly (cosPert a t j)) = log 3 - 9/4*a^2 + 9/8*a^3*cos (3*t) := by
  rw [sum3, (vals a t).1, (vals a t).2.1, (vals a t).2.2, cos_three_mul]
  unfold poly
  linear_combination
    -(9/4*a^2 + 27/8*a^3*cos t) * (sin_sq_add_cos_sq t) -
    (3/4*a^2 + 9/8*a^3*cos t)*sin t^2 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

end Ternary
open Ternary

theorem solution :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ A ∈ Ioo 0 δ, ∀ θ : ℝ,
      |ent (unif3 + cosPert A θ) - (log 3 - 9 / 4 * A ^ 2 + 9 / 8 * A ^ 3 * cos (3 * θ))| ≤
        K * A ^ 4 := by
  refine ⟨513,1/6,by norm_num,?_⟩
  intro A hA θ
  rw [← poly_sum,ent,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ j, |negMulLog ((unif3 + cosPert A θ) j) - poly (cosPert A θ j)| ≤ 171*A^4 := by
    intro j
    have hle : |cosPert A θ j| ≤ A := by
      unfold cosPert
      rw [abs_mul,abs_of_pos hA.1]
      exact mul_le_of_le_one_right hA.1.le (abs_cos_le_one _)
    apply (remainder _ (hle.trans hA.2.le)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hh := pow_le_pow_left₀ (abs_nonneg _) hle 4
    rwa [Even.pow_abs (by decide : Even 4)] at hh
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [sum3]
  ring_nf
  exact le_rfl

end
