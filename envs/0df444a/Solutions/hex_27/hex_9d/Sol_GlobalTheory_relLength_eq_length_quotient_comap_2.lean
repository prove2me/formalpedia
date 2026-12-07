-- Prove2me | solution 2 for GlobalTheory.relLength_eq_length_quotient_comap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:42:34.789206+00:00
-- url     : https://prove2.me/submissions/024349d0-cd86-4840-87af-6e7ab8133402

import Mathlib
import Definitions.hex_10.hex_73.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_LengthCommensurableMapIffOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
theorem solution (A B : Submodule R V) :
    relLength A B = Module.length R (A ⧸ B.comap A.subtype) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
