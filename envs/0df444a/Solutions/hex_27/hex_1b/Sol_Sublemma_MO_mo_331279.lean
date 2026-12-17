-- Prove2me | solution 1 for Sublemma.MO.mo_331279
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:47.074861+00:00
-- url     : https://prove2.me/submissions/d2a802e0-941e-4209-a5b4-79a5cff60b52

import Mathlib
import Definitions.hex_da.hex_d5.Def_Sublemma_Rem_mo_331279

set_option autoImplicit false

open Problem

open Problem in
theorem solution : ∀ k ∈ Finset.Icc 1 4, ∀ a ∈ Finset.range 4, Formula k a := by
  decide +kernel
