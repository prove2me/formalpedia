-- Prove2me | solution 1 for HKOT23.GKKT.scalar_bernstein_upper_tail
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:59.943439+00:00
-- url     : https://prove2.me/submissions/29b221ec-29b6-4012-9e77-28aac30de42b

import Mathlib
import Theorems.hex_56.hex_64.Thm_HKOT23_GKKT_independent_sum_chernoff
import Theorems.hex_68.hex_dd.Thm_HKOT23_GKKT_scalar_bernstein_mgf
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (hmean : (∫ ω, Y ω ∂μ)=0)
    (hm : ∀ p : ℕ, 2 ≤ p → (∫ ω, |Y ω|^p ∂μ) ≤
      27*(6:ℝ)^(p-2)*(p.factorial:ℝ))
    (hExp : ∀ t : ℝ, Integrable (fun ω => Real.exp |t*Y ω|) μ)
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | r ≤ ∑ i, Y (x i)} ≤
      Real.exp (-r^2/(108*(n:ℝ)+12*r)) := by
  let t : ℝ := r/(54*(n:ℝ)+6*r)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hden : 0 < 54*(n:ℝ)+6*r := by positivity
  have ht : 0 < t := div_pos hr hden
  have ht6 : 6*|t| < 1 := by
    rw [abs_of_pos ht]
    dsimp only [t]
    rw [← mul_div_assoc]
    apply (div_lt_one hden).mpr
    linarith
  have hMGF := HKOT23.GKKT.scalar_bernstein_mgf μ Y hY hmean hm t ht6 (hExp t)
  have he : Integrable (fun ω => Real.exp (t*Y ω)) μ :=
    (hExp t).mono' ((hY.const_mul t).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun ω => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (le_abs_self _)))
  calc
    _ ≤ Real.exp (-t*r)*(∫ ω, Real.exp (t*Y ω) ∂μ)^n :=
      HKOT23.GKKT.independent_sum_chernoff μ Y n t r ht he
    _ ≤ Real.exp (-t*r)*(Real.exp (27*t^2/(1-6*|t|)))^n := by
      gcongr
    _ = Real.exp (-r^2/(108*(n:ℝ)+12*r)) := by
      rw [← Real.exp_nat_mul,← Real.exp_add,abs_of_pos ht]
      congr 1
      dsimp only [t]
      field_simp
      <;> ring
