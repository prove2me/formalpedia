-- Prove2me | solution 1 for HKOT23.GKKT.scalar_bernstein_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:52.666028+00:00
-- url     : https://prove2.me/submissions/5b8fd551-9277-4203-94b6-af8fdbb54bcb

import Mathlib
import Theorems.hex_20.hex_91.Thm_HKOT23_GKKT_scalar_bernstein_upper_tail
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
    (Measure.pi (fun _ : Fin n => μ)).real {x | r ≤ |∑ i, Y (x i)|} ≤
      2*Real.exp (-r^2/(108*(n:ℝ)+12*r)) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hp := HKOT23.GKKT.scalar_bernstein_upper_tail μ Y hY hmean hm hExp n hn r hr
  have hmN : (∫ ω, -Y ω ∂μ)=0 := by rw [integral_neg,hmean,neg_zero]
  have hmomN : ∀ p : ℕ, 2 ≤ p → (∫ ω, |-Y ω|^p ∂μ) ≤
      27*(6:ℝ)^(p-2)*(p.factorial:ℝ) := by simpa only [abs_neg] using hm
  have hExpN : ∀ t : ℝ, Integrable (fun ω => Real.exp |t*(-Y ω)|) μ := by
    intro t
    simpa only [mul_neg,abs_neg] using hExp t
  have hneg := HKOT23.GKKT.scalar_bernstein_upper_tail μ (fun ω => -Y ω) hY.neg hmN hmomN hExpN n hn r hr
  have hs : {x : Fin n → Ω | r ≤ |∑ i, Y (x i)|} ⊆
      {x | r ≤ ∑ i, Y (x i)} ∪ {x | r ≤ ∑ i, -Y (x i)} := by
    intro x hx
    change r ≤ ∑ i, Y (x i) ∨ r ≤ ∑ i, -Y (x i)
    rw [Finset.sum_neg_distrib]
    exact le_abs.mp hx
  calc
    _ ≤ ν.real ({x | r ≤ ∑ i, Y (x i)} ∪ {x | r ≤ ∑ i, -Y (x i)}) :=
      measureReal_mono hs (measure_ne_top ν _)
    _ ≤ ν.real {x | r ≤ ∑ i, Y (x i)}+ν.real {x | r ≤ ∑ i, -Y (x i)} :=
      measureReal_union_le _ _
    _ ≤ _ := by linarith
