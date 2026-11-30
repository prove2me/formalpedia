-- Prove2me | Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
-- name    : OneMfld_GlueCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T16:22:06.656372+00:00
-- url     : https://prove2.me/theorems/aa7f61e0-8d90-4dbb-a4bd-8d62320d548c
-- title:
--   Glue Core
-- statement:
--   Definitions and structural lemmas for Glue Core, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueCore.lean

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]


