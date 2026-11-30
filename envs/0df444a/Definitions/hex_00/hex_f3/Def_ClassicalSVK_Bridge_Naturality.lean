-- Prove2me | Definitions.hex_00.hex_f3.Def_ClassicalSVK_Bridge_Naturality
-- name    : ClassicalSVK_Bridge_Naturality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:54:43.929657+00:00
-- url     : https://prove2.me/theorems/00f35e18-1143-5a39-8bee-d9329584fe7c
-- title:
--   Naturality
-- statement:
--   Definitions and structural lemmas for Naturality, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Naturality.lean

import Definitions.hex_17.hex_d3.Def_ClassicalSVK_Bridge_Categories
set_option autoImplicit true
open CategoryTheory
open scoped unitInterval FundamentalCategory
universe u
namespace ClassicalSVK
section
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
local instance _p2m_local_instance_c9e55bf4e7_12 : Preorder X := universalPreorder X
local instance _p2m_local_instance_c9e55bf4e7_13 : Preorder Y := universalPreorder Y
local instance _p2m_local_instance_c9e55bf4e7_14 : DirectedSpace X := DirectedSpace.Preorder X
local instance _p2m_local_instance_c9e55bf4e7_15 : DirectedSpace Y := DirectedSpace.Preorder Y
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid
end
end ClassicalSVK


