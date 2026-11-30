-- Prove2me | Definitions.hex_b8.hex_c8.Def_OneMfld_TwoComponents
-- name    : OneMfld_TwoComponents
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T16:22:59.848396+00:00
-- url     : https://prove2.me/theorems/b8c84cb5-3af2-4706-8998-27e9ea5695fd
-- title:
--   Two Components
-- statement:
--   Definitions and structural lemmas for Two Components, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TwoComponents.lean

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]


