-- Prove2me | Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
-- name    : OneMfld_ClosureOverlap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:34:47.343408+00:00
-- url     : https://prove2.me/theorems/506346d9-e998-4f4f-b7d5-8ebab7b06f5f
-- title:
--   Closure Overlap
-- statement:
--   Definitions and structural lemmas for Closure Overlap, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClosureOverlap.lean

import Mathlib
set_option autoImplicit true
open Set TopologicalSpace
universe u
variable {α : Type u}
variable {X : Type u} [TopologicalSpace X]
variable {U V : Set X}


