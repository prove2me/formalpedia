-- Prove2me | solution 1 for RefractedLevy2010.Bridges.exponentialScaleDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:42:52.201468+00:00
-- url     : https://prove2.me/submissions/e047165c-bd96-4983-88ed-741c6c729ec1

import Mathlib

open Set Filter
open scoped BigOperators Topology
noncomputable section

theorem solution {ι : Type*} [Fintype ι] (D θ : ι → ℝ) (W : ℝ → ℝ)
    (hW : ∀ t ≥ (0:ℝ), W t = ∑ i,D i*Real.exp (θ i*t)) (t : ℝ) (ht : 0 < t) :
    deriv W t = ∑ i,D i*θ i*Real.exp (θ i*t) := by
  have hEq : W =ᶠ[𝓝 t] fun s => ∑ i,D i*Real.exp (θ i*s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hW s (mem_Ioi.mp hs).le
  have hD : HasDerivAt (fun s => ∑ i,D i*Real.exp (θ i*s))
      (∑ i,D i*θ i*Real.exp (θ i*t)) t := by
    apply HasDerivAt.fun_sum
    intro i hi
    have h := (((hasDerivAt_id t).const_mul (θ i)).exp).const_mul (D i)
    have H : D i*(Real.exp (θ i*t)*θ i)= D i*θ i*Real.exp (θ i*t) := by ring
    simpa only [id_eq,mul_one,H] using h
  exact (hD.congr_of_eventuallyEq hEq).deriv
