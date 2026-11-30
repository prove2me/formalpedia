-- Prove2me | Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
-- name    : FD1D_FinalArithmetic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T08:12:47.116905+00:00
-- url     : https://prove2.me/theorems/2f63b30d-563b-5ea6-a0cf-a86833992bf8
-- title:
--   Final Arithmetic
-- statement:
--   Definitions and structural lemmas for Final Arithmetic, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/FinalArithmetic.lean

import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_84.hex_53.Def_FD1D_Parameters
import Definitions.hex_25.hex_1b.Def_FD1D_Arithmetic
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Theorems.hex_98.hex_a3.Thm_FD1D_parameterA_cast_pos

set_option autoImplicit true
namespace FD1D
noncomputable section
open scoped BigOperators
def parameterizedKernel (m : ℕ) (hm : 1 ≤ m) :
    FiniteKernel
      (InventoryState (DyadicNode (treeDepth m)) m) :=
  HierarchicalDynamics.kernel
    (L := treeDepth m) (parameterA m : ℝ)
    (parameterA_cast_pos hm) (by omega)
def parameterizedHazardEnergy (m : ℕ)
    (x : InventoryState (DyadicNode (treeDepth m)) m) : ℝ :=
  HierarchicalDynamics.stateHazardEnergy
    (parameterA m : ℝ) x (treeDepth m)
def refreshedIterate (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m) :=
  (parameterizedKernel m hm).iterate t
    (refreshedLaw (treeDepth m) m)
end
end FD1D


