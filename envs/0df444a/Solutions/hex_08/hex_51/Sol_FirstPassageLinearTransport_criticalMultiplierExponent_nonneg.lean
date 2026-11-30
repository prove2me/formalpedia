-- Prove2me | solution 1 for FirstPassageLinearTransport.criticalMultiplierExponent_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:28:41.448945+00:00
-- url     : https://prove2.me/submissions/b1141145-9b39-4e9f-869b-f4065fd9cebd

import Definitions.hex_56.hex_25.Def_FirstPassageLinearTransport_TimeoutEndpointNaturalDensity
import Definitions.hex_a0.hex_67.Def_FirstPassageLinearTransport_PolylogExceptionalCount
import Definitions.hex_c3.hex_c0.Def_FirstPassageLinearTransport_CriticalEndpointConsequences

set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution (U : ℕ → ℝ) (M : ℕ) :
    0 ≤ criticalMultiplierExponent U M := by
  unfold criticalMultiplierExponent
  have hlogb : 0 < Real.logb 2 ((M : ℝ) + 2) := by
    apply Real.logb_pos (by norm_num)
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  positivity
end FirstPassageLinearTransport
