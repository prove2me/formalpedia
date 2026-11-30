-- Prove2me | Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
-- name    : FD1D_InvariantTransport
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T08:59:16.202047+00:00
-- url     : https://prove2.me/theorems/77b8824e-6945-4e48-93f1-702d2f453776
-- title:
--   Invariant Transport
-- statement:
--   Definitions and structural lemmas for Invariant Transport, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/InvariantTransport.lean

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
set_option autoImplicit true
namespace FD1D
noncomputable section
open scoped BigOperators
namespace FiniteLaw
end FiniteLaw
namespace TreeSymmetry
end TreeSymmetry
namespace HierarchicalDynamics
end HierarchicalDynamics
end
end FD1D


