-- Prove2me | solution 1 for Sublemma.MO.mo_442447
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:06:32.033483+00:00
-- url     : https://prove2.me/submissions/0ea6b4ad-4bba-4ba8-9082-46d3eb03fdd5

import Mathlib
import Definitions.hex_9d.hex_35.Def_Sublemma_Rem_mo_442447

set_option autoImplicit false

open Problem

theorem solution : Pbar.card = 3 ∧ ∀ I ∈ Pbar, ∀ J ∈ Pbar, I ⊆ J ∨ J ⊆ I := by
  decide +kernel
