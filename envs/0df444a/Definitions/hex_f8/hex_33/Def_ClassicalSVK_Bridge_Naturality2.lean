-- Prove2me | Definitions.hex_f8.hex_33.Def_ClassicalSVK_Bridge_Naturality2
-- name    : ClassicalSVK_Bridge_Naturality2
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:55:08.061343+00:00
-- url     : https://prove2.me/theorems/f8337e67-99be-5e06-8499-d208fa4446c4
-- title:
--   Naturality2
-- statement:
--   Definitions and structural lemmas for Naturality2, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Naturality2.lean

import Definitions.hex_00.hex_f3.Def_ClassicalSVK_Bridge_Naturality
set_option autoImplicit true
open CategoryTheory
open scoped unitInterval FundamentalCategory
universe u
namespace ClassicalSVK
section
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
local instance _p2m_local_instance_24940d04b6_12 : Preorder X := universalPreorder X
local instance _p2m_local_instance_24940d04b6_13 : Preorder Y := universalPreorder Y
local instance _p2m_local_instance_24940d04b6_14 : DirectedSpace X := DirectedSpace.Preorder X
local instance _p2m_local_instance_24940d04b6_15 : DirectedSpace Y := DirectedSpace.Preorder Y
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid
end
end ClassicalSVK


