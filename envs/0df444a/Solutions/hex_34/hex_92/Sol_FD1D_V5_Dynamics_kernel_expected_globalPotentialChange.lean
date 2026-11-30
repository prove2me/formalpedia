-- Prove2me | solution 1 for FD1D.V5.Dynamics.kernel_expected_globalPotentialChange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:19:50.534724+00:00
-- url     : https://prove2.me/submissions/44b5cec1-6332-404c-9150-aaa31f949054

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_e6.hex_5a.Thm_FD1D_V5_Dynamics_kernel_expected_nodePotentialChange
import Theorems.hex_06.hex_2e.Thm_FD1D_HierarchicalDynamics_kernel_expected_nodePotentialChange


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    ∑ y, kernel a ha hm x y *
        (statePotential a y - statePotential a x) =
      expectedGlobalPotentialChange L (a / 2)
        (countLabel x) (deletionLabel a x) := by
  have hpoint (y : InventoryState (DyadicNode L) m) :
      statePotential a y - statePotential a x =
        ∑ d ∈ Finset.range L, ∑ v : DyadicNode (d + 1),
          (nodeMass (d + 1) v) ^ 2 *
            (harmonicPotential (a / 2)
                ((aggregatedInventory y).count (d + 1) v) -
              harmonicPotential (a / 2)
                ((aggregatedInventory x).count (d + 1) v)) := by
    unfold statePotential globalHarmonicPotential countLabel
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  simp_rw [hpoint, Finset.mul_sum]
  calc
    ∑ y, ∑ d ∈ Finset.range L, ∑ v : DyadicNode (d + 1),
        kernel a ha hm x y *
          ((nodeMass (d + 1) v) ^ 2 *
            (harmonicPotential (a / 2)
                ((aggregatedInventory y).count (d + 1) v) -
              harmonicPotential (a / 2)
                ((aggregatedInventory x).count (d + 1) v))) =
        ∑ d ∈ Finset.range L, ∑ v : DyadicNode (d + 1),
          (nodeMass (d + 1) v) ^ 2 *
            (∑ y, kernel a ha hm x y *
              (harmonicPotential (a / 2)
                  ((aggregatedInventory y).count (d + 1) v) -
                harmonicPotential (a / 2)
                  ((aggregatedInventory x).count (d + 1) v))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = expectedGlobalPotentialChange L (a / 2)
          (countLabel x) (deletionLabel a x) := by
      unfold expectedGlobalPotentialChange countLabel deletionLabel
      apply Finset.sum_congr rfl
      intro d hd
      have hdL : d < L := Finset.mem_range.mp hd
      apply Finset.sum_congr rfl
      intro v hv
      rw [kernel_expected_nodePotentialChange a ha hm x
        (show d + 1 ≤ L by omega) v]
end FD1D.V5.Dynamics
