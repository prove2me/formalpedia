-- Prove2me | solution 1 for FirstPassageLinearTransport.normalized_card_shellMultiplicativeHit_reciprocal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:41:22.438442+00:00
-- url     : https://prove2.me/submissions/c5940fac-21bf-4635-9e2c-77612c31b759

import Definitions.hex_fb.hex_b8.Def_FirstPassageLinearTransport_NaturalDensityDescent
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Definitions.hex_15.hex_c5.Def_FirstPassageLinearTransport_RawDynamics
import Definitions.hex_7d.hex_6f.Def_FirstPassageLinearTransport_OrbitCeiling
import Theorems.hex_93.hex_98.Thm_FirstPassageLinearTransport_card_shellMultiplicativeHit
import Theorems.hex_cc.hex_22.Thm_FirstPassageLinearTransport_reciprocal_finite_multiplicative_maximum


set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    {u : ℝ} (hu : 1 ≤ u) {M : ℕ} (hM : 0 < M)
    (hlog : Real.log u ≤
      reciprocalMaximumEpsilon * (M : ℝ) * Real.log 3) :
    (2 / (3 * u)) *
        (1 - reciprocalMaximumConstant / (M : ℝ)) ≤
      ((shellMultiplicativeHit M u).card : ℝ) / (2 : ℝ) ^ M ∧
    ((shellMultiplicativeHit M u).card : ℝ) / (2 : ℝ) ^ M ≤ u⁻¹ := by
  rw [card_shellMultiplicativeHit]
  exact reciprocal_finite_multiplicative_maximum hu hM hlog
end FirstPassageLinearTransport
