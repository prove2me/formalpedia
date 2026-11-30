-- Prove2me | Definitions.hex_5f.hex_87.Def_Sensitivity213981Formal_Packed5591Check13
-- name    : Sensitivity213981Formal_Packed5591Check13
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T21:08:36.906741+00:00
-- url     : https://prove2.me/theorems/5f87c42e-99c9-4d69-9392-6e07047e86e5
-- title:
--   Packed5591 Check13 — sensitivity certificate definitions
-- statement:
--   The definitions for Packed5591 Check13 in the Boolean sensitivity construction. This interface preserves the data, predicates, finite structures, and essential constructor facts of the verified source module. All variables, indexing types, and numerical constants have the meanings specified by these definitions. The subsequent certificate theorems establish the required bounds; this interface adds no unproved assumptions.
--
--   The principal source declarations are `Sensitivity5591Packed.checked_13`.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; Packed5591Check13.lean, lines 1–11.

import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_0c.hex_eb.Def_Sensitivity213981Formal_Packed5591Data
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
set_option exponentiation.threshold 200000
namespace Sensitivity5591Packed

theorem checked_13:checkRange 1664 128=true:=by decide +kernel
end Sensitivity5591Packed


end
end Sensitivity213981Formal


