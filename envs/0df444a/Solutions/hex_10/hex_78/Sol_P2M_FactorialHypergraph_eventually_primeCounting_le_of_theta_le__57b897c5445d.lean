-- Prove2me | solution 1 for P2M_FactorialHypergraph_eventually_primeCounting_le_of_theta_le__57b897c5445d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:55.309327+00:00
-- url     : https://prove2.me/submissions/81d65e73-968d-4ca0-a8a7-5bd43fe3c3f2

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution {b c : ℝ} (hc : c < b)
    (hθ : ∀ᶠ x : ℝ in atTop, θ x ≤ c * x) :
    ∀ᶠ x : ℝ in atTop, ((⌊x⌋₊.primeCounting : ℝ)) ≤ b * x / Real.log x := by
  set ε : ℝ := (b - c) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hI := Chebyshev.integral_theta_div_log_sq_isLittleO.bound hεpos
  filter_upwards [eventually_ge_atTop (2 : ℝ), hθ, hI] with x hx hθx hIx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hx0 : (0 : ℝ) < x := by linarith
  rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ x / Real.log x by positivity)] at hIx
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  have h1 : θ x / Real.log x ≤ c * x / Real.log x := by gcongr
  have h2 : (∫ t in (2 : ℝ)..x, θ t / (t * Real.log t ^ 2)) ≤ ε * (x / Real.log x) :=
    le_trans (Real.le_norm_self _) hIx
  have h3 : c * x / Real.log x + ε * (x / Real.log x) = (c + ε) * x / Real.log x := by
    field_simp
  have h4 : (c + ε) * x / Real.log x ≤ b * x / Real.log x := by
    gcongr
    rw [hε]; linarith
  linarith
end FactorialHypergraph
