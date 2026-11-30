-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.concrete_transport_equation_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:27:59.59232+00:00
-- url     : https://prove2.me/submissions/c22209e3-525a-4c6b-8018-06b865e03801

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Theorems.hex_27.hex_58.Thm_FD1D_HierarchicalDynamics_expected_equation_two
import Theorems.hex_fc.hex_e7.Thm_FD1D_HierarchicalDynamics_expected_hazard_gap_nonneg
import Theorems.hex_a6.hex_18.Thm_FD1D_haarNodeWidth_pos
import Theorems.hex_68.hex_b9.Thm_FD1D_transport_cost_equation_three


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open Set MeasureTheory
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω)
    (state : Ω → InventoryState (DyadicNode L) m)
    (cost : Ω → ℝ)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hcost : ∀ ω, cost ω ≤ 1 / ((2 ^ L : ℕ) : ℝ) +
      cdfTransportArea
        (haarCombination (haarNodeLeft (L := L))
          (haarNodeWidth (L := L))
          (stateHaarCoefficient a (state ω))))
    (hsym : ∀ i j : CompleteHaarNode L, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun ω =>
          stateHaarCoefficient a (state ω) i *
            stateHaarCoefficient a (state ω) j)) :
    μ.expect cost ≤ 1 / ((2 ^ L : ℕ) : ℝ) +
      a / Real.sqrt 6 *
        Real.sqrt
          (μ.expect (fun ω => stateHazardEnergy a (state ω) L) -
            1 / (m : ℝ) ^ 2) := by
  let gap :=
    μ.expect (fun ω => stateHazardEnergy a (state ω) L) -
      1 / (m : ℝ) ^ 2
  exact transport_cost_equation_three
    μ (haarNodeLeft (L := L)) (haarNodeWidth (L := L))
    (fun ω => stateHaarCoefficient a (state ω)) cost
    (((2 ^ L : ℕ) : ℝ)) a gap
    (by positivity) ha.le
    (expected_hazard_gap_nonneg μ state a ha)
    (fun i => haarNodeWidth_pos i)
    hcost hsym (expected_equation_two μ state a ha hm)
end FD1D.HierarchicalDynamics
