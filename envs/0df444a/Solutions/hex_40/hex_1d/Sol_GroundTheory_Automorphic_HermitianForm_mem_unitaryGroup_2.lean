-- Prove2me | solution 2 for GroundTheory.Automorphic.HermitianForm.mem_unitaryGroup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:22.402299+00:00
-- url     : https://prove2.me/submissions/741496c0-607b-4348-96a3-fc837751b822

import Mathlib
import Definitions.hex_2f.hex_b6.Def_GroundTheory_AutomorphicForms_QuadraticConj
import Definitions.hex_0d.hex_1f.Def_GroundTheory_AutomorphicForms_HermitianSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module Matrix
variable (F E : Type*) [Field F] [CommRing E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable (V : Type*) [AddCommGroup V] [Module E V]
variable {F E V}
open GroundTheory.Automorphic.HermitianForm
theorem solution {h : HermitianForm F E V} {g : V ≃ₗ[E] V} :
    g ∈ h.unitaryGroup ↔ ∀ x y, h.toSesq (g x) (g y) = h.toSesq x y := by 
  exact Iff.rfl
