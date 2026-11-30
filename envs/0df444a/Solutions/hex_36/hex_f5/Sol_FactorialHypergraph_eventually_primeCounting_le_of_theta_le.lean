-- Prove2me | solution 1 for FactorialHypergraph.eventually_primeCounting_le_of_theta_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:09:29.417867+00:00
-- url     : https://prove2.me/submissions/c4becfc6-e071-4d61-9ea6-a6f9f20d6943

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Theorems.hex_10.hex_78.Thm_P2M_FactorialHypergraph_eventually_primeCounting_le_of_theta_le__57b897c5445d

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution {c : ℝ} (hc : c < 1.02)
    (hθ : ∀ᶠ x : ℝ in atTop, θ x ≤ c * x) :
    ∀ᶠ x : ℝ in atTop, ((⌊x⌋₊.primeCounting : ℝ)) ≤ 1.02 * x / Real.log x :=
  eventually_primeCounting_le_of_theta_le' hc hθ
end FactorialHypergraph
