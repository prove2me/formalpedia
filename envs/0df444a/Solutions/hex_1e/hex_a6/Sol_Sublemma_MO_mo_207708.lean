-- Prove2me | solution 1 for Sublemma.MO.mo_207708
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:41:05.669848+00:00
-- url     : https://prove2.me/submissions/d0df57e3-a65c-4e95-a504-dedea1995b04

import Mathlib
import Definitions.hex_3b.hex_40.Def_Sublemma_Rem_mo_207708

set_option autoImplicit false

open Problem

/-! A finite computation in the integers modulo three. -/
theorem solution : B ≠ ∅ ∧
    ((B.image (fun b => 1+b)) \ (B.image (fun b => 2+b))) ∪
    ((B.image (fun b => 2+b)) \ (B.image (fun b => 1+b))) = B := by
  decide
