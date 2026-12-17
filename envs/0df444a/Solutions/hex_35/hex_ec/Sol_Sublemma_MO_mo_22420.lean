-- Prove2me | solution 1 for Sublemma.MO.mo_22420
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:41:38.588339+00:00
-- url     : https://prove2.me/submissions/f66fc820-2daf-4df4-8292-1dff48f134a1

import Mathlib
import Definitions.hex_82.hex_f5.Def_Sublemma_Rem_mo_22420

set_option autoImplicit false

open Problem

open Problem in
theorem solution : ∀ n ∈ Finset.Icc 1 4, ∀ p ∈ Finset.range 4,
    (Matrix.of fun (i j : Fin n) => a ((i : ℕ) + j + p)).det = (H n 0 p 0).det := by
  decide +kernel
