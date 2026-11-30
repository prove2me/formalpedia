-- Prove2me | Definitions.hex_03.hex_a7.Def_ClassicalSVK_Pushout
-- name    : ClassicalSVK_Pushout
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:57:13.595284+00:00
-- url     : https://prove2.me/theorems/03a73b36-75c5-5e79-b6d0-5e5f50aa72cb
-- title:
--   Pushout
-- statement:
--   Definitions and structural lemmas for Pushout, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Pushout.lean

import Definitions.hex_0c.hex_75.Def_Lean4_path_descent_helpers
import Definitions.hex_dc.hex_c0.Def_ClassicalSVK_Bridge_Iso
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open CategoryTheory.Limits
open scoped unitInterval FundamentalCategory
universe u
namespace ClassicalSVK
end ClassicalSVK


