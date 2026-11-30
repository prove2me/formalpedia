-- Prove2me | Definitions.hex_dc.hex_c0.Def_ClassicalSVK_Bridge_Iso
-- name    : ClassicalSVK_Bridge_Iso
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:55:26.11557+00:00
-- url     : https://prove2.me/theorems/dcc0134e-da17-5ea6-bcc9-28e73e2f4c41
-- title:
--   Iso
-- statement:
--   Definitions and structural lemmas for Iso, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Iso.lean

import Definitions.hex_f8.hex_33.Def_ClassicalSVK_Bridge_Naturality2
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped FundamentalCategory
universe u
namespace ClassicalSVK
section
variable {X : Type u} [TopologicalSpace X]
local instance _p2m_local_instance_e26e69fcde_14 : Preorder X := universalPreorder X
local instance _p2m_local_instance_e26e69fcde_15 : DirectedSpace X := DirectedSpace.Preorder X
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid
end
end ClassicalSVK


