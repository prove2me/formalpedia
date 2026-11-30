-- Prove2me | solution 1 for FD1D.V5.Balanced.law_average_rms_squaredCostEnvelope_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:42:28.260054+00:00
-- url     : https://prove2.me/submissions/bae73a37-684e-4791-967a-817e6948a622

import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
import Theorems.hex_0c.hex_45.Thm_FD1D_V5_Balanced_lawInvariant_inventorySwap
import Theorems.hex_35.hex_f1.Thm_FD1D_V5_Balanced_law_finite_transport_energy_estimate
import Theorems.hex_ef.hex_a0.Thm_FD1D_V5_Transport_iterate_lawInvariant_of_swapInvariant
import Theorems.hex_c8.hex_f2.Thm_FD1D_V5_Transport_sqrt_average_stateSquaredCostEnvelope_le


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
    Real.sqrt
        ((∑ t ∈ Finset.range T,
          ((Dynamics.kernel a ha hm).iterate t (law L m a)).expect
            (Transport.stateSquaredCostEnvelope a)) / (T : ℝ)) ≤
      dyadicCellWidth L +
        Real.sqrt ((1 / 12) *
          (501 * a ^ 2 / (m : ℝ) ^ 2)) := by
  have hrms :=
    Transport.sqrt_average_stateSquaredCostEnvelope_le
      a (fun t => (Dynamics.kernel a ha hm).iterate t (law L m a))
      T hT
      (by
        intro t d v
        exact Transport.iterate_lawInvariant_of_swapInvariant
          a ha hm (law L m a)
          (fun d v => lawInvariant_inventorySwap d.isLt v a)
          t d v)
  calc
    Real.sqrt
        ((∑ t ∈ Finset.range T,
          ((Dynamics.kernel a ha hm).iterate t (law L m a)).expect
            (Transport.stateSquaredCostEnvelope a)) / (T : ℝ)) ≤
      dyadicCellWidth L +
        Real.sqrt ((1 / 12) *
          ((∑ t ∈ Finset.range T,
            ((Dynamics.kernel a ha hm).iterate t (law L m a)).expect
              (Dynamics.stateTransportEnergy a)) / (T : ℝ))) := hrms
    _ ≤ dyadicCellWidth L +
        Real.sqrt ((1 / 12) *
          (501 * a ^ 2 / (m : ℝ) ^ 2)) := by
      exact add_le_add le_rfl
        (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left
            (law_finite_transport_energy_estimate a ha hm haL T hT)
            (by norm_num)))
end FD1D.V5.Balanced
