-- Prove2me | solution 1 for FD1D.V5.Balanced.law_finite_transport_energy_estimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:01:00.988274+00:00
-- url     : https://prove2.me/submissions/fd170d03-3286-46a4-9630-b3a5d1daa541

import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
import Theorems.hex_7c.hex_1e.Thm_FD1D_V5_Balanced_statePotential_le_law_expect
import Theorems.hex_c0.hex_59.Thm_FD1D_V5_Balanced_finite_transport_energy_estimate_of_maximal_potential

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Balanced
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Balanced
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 2000 * (L : ℝ) ≤ a)
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((Dynamics.kernel a ha hm).iterate t (law L m a)).expect
          (Dynamics.stateTransportEnergy a)) / (T : ℝ) ≤
      501 * a ^ 2 / (m : ℝ) ^ 2 :=
  finite_transport_energy_estimate_of_maximal_potential
    a ha hm haL (law L m a)
    (statePotential_le_law_expect L m a) T hT
end FD1D.V5.Balanced
