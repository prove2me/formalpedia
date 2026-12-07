-- Prove2me | solution 2 for KStar.Cstarloc.mem_perp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:24.507645+00:00
-- url     : https://prove2.me/submissions/5a569b0a-793f-496f-9dc5-ad1eb1996a55

import Mathlib
import Definitions.hex_ed.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_StarRingOfInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Cstarloc
variable {R : Type*} [CommRing R] [StarRing R] {M : Type*} [AddCommGroup M] [Module R M]
theorem solution (h : Sesq R M) (x y : M) : y ∈ perp h x ↔ h y x = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
