-- Prove2me | Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
-- name    : FD1D_V5_Symmetry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T08:14:46.313448+00:00
-- url     : https://prove2.me/theorems/5ef528bc-47ae-4e28-bfc7-d2380f6300b5
-- title:
--   Symmetry
-- statement:
--   Definitions and structural lemmas for Symmetry, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
namespace FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
end
end FD1D.V5.TreeSymmetry


