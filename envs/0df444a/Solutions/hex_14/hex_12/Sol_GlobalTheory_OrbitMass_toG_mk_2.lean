-- Prove2me | solution 2 for GlobalTheory.OrbitMass.toG_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:07:39.617001+00:00
-- url     : https://prove2.me/submissions/dc5c6301-0783-4626-8f4e-e22b12012f80

import Mathlib
import Definitions.hex_25.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitMassFormulaFiniteIndexSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open GlobalTheory GlobalTheory.OrbitMass
variable {G H D : Type} [Group G] [Group H] [MulAction G D] [MulAction H D]
theorem solution (ι : H →* G) (hc : ∀ (h : H) (d : D), ι h • d = h • d) (y : D) :
    toG ι hc (Quotient.mk'' y) = Quotient.mk'' y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
