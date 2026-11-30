-- Prove2me | Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
-- name    : FD1D_V5_CostBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:28:50.487456+00:00
-- url     : https://prove2.me/theorems/660a1c7c-d603-52ae-9a22-411c54148e77
-- title:
--   Cost Bounds
-- statement:
--   Definitions and structural lemmas for Cost Bounds, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_18.hex_63.Def_FD1D_V5_Parameters
import Definitions.hex_05.hex_2d.Def_FD1D_FiniteConvergence
import Theorems.hex_13.hex_4d.Thm_FD1D_V5_parameterA_cast_pos
import Theorems.hex_98.hex_a3.Thm_FD1D_parameterA_cast_pos

set_option autoImplicit true
namespace FD1D.V5
noncomputable section
open Filter
open MeasureTheory
open scoped BigOperators Topology
variable {L m : ℕ}
namespace Transport
end Transport
def parameterizedKernel (m : ℕ) (hm : 1 ≤ m) :
    FiniteKernel
      (InventoryState (DyadicNode (treeDepth m)) m) :=
  Dynamics.kernel
    (L := treeDepth m) (parameterA m : ℝ)
    (parameterA_cast_pos hm) (by omega)
def parameterizedTransportEnergy (m : ℕ)
    (x : InventoryState (DyadicNode (treeDepth m)) m) : ℝ :=
  Dynamics.stateTransportEnergy (parameterA m : ℝ) x
def parameterizedSquaredCostEnvelope (m : ℕ)
    (x : InventoryState (DyadicNode (treeDepth m)) m) : ℝ :=
  Transport.stateSquaredCostEnvelope (parameterA m : ℝ) x
def refreshedIterate (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m) :=
  (parameterizedKernel m hm).iterate t
    (refreshedLaw (treeDepth m) m)
def rmsSquaredCostExpectation
    (m : ℕ) (hm : 1 ≤ m)
    (mu0 : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m))
    (t : ℕ) : ℝ :=
  Real.sqrt
    (((parameterizedKernel m hm).iterate t mu0).expect
      (parameterizedSquaredCostEnvelope m))
end
end FD1D.V5


