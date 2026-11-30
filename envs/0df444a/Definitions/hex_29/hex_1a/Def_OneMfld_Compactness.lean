-- Prove2me | Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
-- name    : OneMfld_Compactness
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T16:35:59.564329+00:00
-- url     : https://prove2.me/theorems/291a69f5-e476-456f-bd5d-86e5a4caea7c
-- title:
--   Compactness
-- statement:
--   Definitions and structural lemmas for Compactness, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]


