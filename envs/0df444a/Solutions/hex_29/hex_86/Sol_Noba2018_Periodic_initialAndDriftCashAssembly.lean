-- Prove2me | solution 1 for Noba2018.Periodic.initialAndDriftCashAssembly
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:40:22.338411+00:00
-- url     : https://prove2.me/submissions/7adcd05d-45d2-4c07-9c53-639392a00a06

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T B : ℕ → Ω → ℝ) (q r c x : ℝ)
    (hq : 0 < q) (hr : 0 < r) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hT0 : Measurable (T 0)) (hB : ∀ n ω, B n ω ≤ T n ω)
    (h0 : (∫⁻ ω, ENNReal.ofReal (Real.exp (-q*T 0 ω)) ∂P) =
      ENNReal.ofReal (r/(q+r)))
    (hG : (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal
      (Real.exp (-q*T n ω)*(T n ω-B n ω)) ∂P) =
      ENNReal.ofReal (r/(q+r)/q)) :
    (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-q*T n ω)*
      ((if n=0 then x else 0)+c*(T n ω-B n ω))) ∂P) =
      ENNReal.ofReal (r/(q+r)*(x+c/q)) := by
  let w := fun n ω => Real.exp (-q*T n ω)
  let A := fun ω => ENNReal.ofReal x*ENNReal.ofReal (w 0 ω)
  let G := fun ω => ∑' n : ℕ, ENNReal.ofReal (w n ω*(T n ω-B n ω))
  have hA : Measurable A := measurable_const.mul
    (((Real.continuous_exp.measurable.comp (measurable_const.mul hT0))).ennreal_ofReal)
  have he (ω : Ω) :
      (∑' n : ℕ, ENNReal.ofReal (w n ω*((if n=0 then x else 0)+c*(T n ω-B n ω)))) =
        A ω+ENNReal.ofReal c*G ω := by
    have H (n : ℕ) : ENNReal.ofReal
        (w n ω*((if n=0 then x else 0)+c*(T n ω-B n ω))) =
        (if n=0 then A ω else 0)+ENNReal.ofReal c*ENNReal.ofReal (w n ω*(T n ω-B n ω)) := by
      have hw : 0 ≤ w n ω := (Real.exp_pos _).le
      have hΔ : 0 ≤ T n ω-B n ω := sub_nonneg.mpr (hB n ω)
      have h1 : 0 ≤ if n=0 then x else 0 := by split_ifs <;> simp [hx]
      rw [mul_add, ENNReal.ofReal_add (mul_nonneg hw h1)
        (mul_nonneg hw (mul_nonneg hc hΔ))]
      congr 1
      · by_cases hn : n=0
        · subst n
          rw [if_pos rfl,if_pos rfl]
          change ENNReal.ofReal (w 0 ω*x) = ENNReal.ofReal x*ENNReal.ofReal (w 0 ω)
          rw [mul_comm (w 0 ω) x,ENNReal.ofReal_mul hx]
        · simp [hn]
      · rw [← ENNReal.ofReal_mul hc]
        congr 1
        ring
    simp_rw [H,ENNReal.tsum_add,ENNReal.tsum_mul_left]
    rw [tsum_eq_single 0 (fun n hn => if_neg hn)]
    simp [G]
  change (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (w n ω*
    ((if n=0 then x else 0)+c*(T n ω-B n ω))) ∂P) = _
  simp_rw [he]
  rw [lintegral_add_left hA]
  unfold A
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h0,hG,
    ← ENNReal.ofReal_mul hx,← ENNReal.ofReal_mul hc]
  have hp : 0 ≤ r/(q+r) := div_nonneg hr.le (add_pos hq hr).le
  rw [← ENNReal.ofReal_add (mul_nonneg hx hp) (mul_nonneg hc (div_nonneg hp hq.le))]
  congr 1
  ring

#print axioms solution
