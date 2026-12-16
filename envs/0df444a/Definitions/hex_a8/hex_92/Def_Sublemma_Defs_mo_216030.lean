-- Prove2me | Definitions.hex_a8.hex_92.Def_Sublemma_Defs_mo_216030
-- name    : Sublemma_Defs_mo_216030
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:25.508057+00:00
-- url     : https://prove2.me/theorems/a8926550-cacc-5475-8528-3c4f65954659
-- title:
--   Definitions for Counting pairs of units with a small residue
-- statement:
--   Supporting definitions for Counting pairs of units with a small residue.
-- source:
--   https://mathoverflow.net/questions/216030

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace Sublemma.Defs.mo_216030
noncomputable def smallResidueUnits (α N : ℕ) [NeZero α] :
    Finset ((ZMod α)ˣ) := by
  classical
  exact Finset.univ.filter (fun u : (ZMod α)ˣ => u.val.val < N)
end Sublemma.Defs.mo_216030


