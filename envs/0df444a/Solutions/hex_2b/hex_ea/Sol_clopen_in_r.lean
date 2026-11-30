-- Prove2me | solution 1 for clopen_in_r
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:38:12.919638+00:00
-- url     : https://prove2.me/submissions/9fec5fb1-4f98-4a22-a520-70a5db87e1d7

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness

set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]
theorem _root_.solution (s : Set NNReal) : (s ≠ ∅ ∧ s ≠ Set.univ) → ¬ IsClopen s := by
  intro h12
  by_contra h'
  have h1 := isClopen_iff.mp h'
  tauto
