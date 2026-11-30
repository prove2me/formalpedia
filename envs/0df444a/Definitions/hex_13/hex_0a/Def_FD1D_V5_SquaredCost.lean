-- Prove2me | Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
-- name    : FD1D_V5_SquaredCost
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:14:00.608027+00:00
-- url     : https://prove2.me/theorems/130a3611-d08c-56ea-a8f3-f5d9066d4809
-- title:
--   Squared Cost
-- statement:
--   Definitions and structural lemmas for Squared Cost, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/SquaredCost.lean

import Definitions.hex_66.hex_7b.Def_FD1D_V5_QuantileSquared
set_option autoImplicit true
namespace FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
def expectedActualSquaredDistance
    (C : SupplyConfiguration L m) (q : DyadicMass L)
    (fallback : Fin m) : ℝ :=
  ∫ u in Icc (0 : ℝ) 1,
    (C.selectedSupplyPoint q fallback u - u) ^ 2
def stateSquaredCostEnvelope
    (a : ℝ) (x : InventoryState (DyadicNode L) m) : ℝ :=
  (dyadicCellWidth L +
    Real.sqrt
      (haarL2 (haarNodeLeft (L := L)) (haarNodeWidth (L := L))
        (stateHaarCoefficient a x))) ^ 2
end
end FD1D.V5.Transport


