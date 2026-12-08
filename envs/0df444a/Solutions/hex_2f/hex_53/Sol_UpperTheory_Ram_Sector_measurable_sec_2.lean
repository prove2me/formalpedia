-- Prove2me | solution 2 for UpperTheory.Ram.Sector.measurable_sec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:12.443021+00:00
-- url     : https://prove2.me/submissions/6c124bbb-542c-46b9-ab39-a141ec6a381c

import Mathlib
import Definitions.hex_30.hex_14.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_Sector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open UpperTheory UpperTheory.Ram UpperTheory.Ram.Sector
theorem solution (w : ℕ) : Measurable (sec w) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold sec; first | fun_prop | continuity | measurability | simp_all | aesop)
