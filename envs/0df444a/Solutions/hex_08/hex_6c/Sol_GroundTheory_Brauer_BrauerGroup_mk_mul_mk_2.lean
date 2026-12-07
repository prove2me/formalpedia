-- Prove2me | solution 2 for GroundTheory.Brauer.BrauerGroup.mk_mul_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:29.821794+00:00
-- url     : https://prove2.me/submissions/55fa65e0-81db-4cfc-9923-d9c9be4c4eb5

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open TensorProduct
universe u v w
variable (K : Type u) [Field K]
variable {K}
theorem solution (A B : CSA.{u, u} K) :
    (⟦A⟧ * ⟦B⟧ : BrauerGroup.{u, u} K) = ⟦tensorCSA A B⟧ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
