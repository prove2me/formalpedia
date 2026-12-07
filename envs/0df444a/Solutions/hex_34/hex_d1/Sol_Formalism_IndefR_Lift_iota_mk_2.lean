-- Prove2me | solution 2 for Formalism.IndefR.Lift.iota_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:22:48.695482+00:00
-- url     : https://prove2.me/submissions/e36b1586-faca-48fe-88d9-f4f25c5ece51

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Lift
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
theorem solution (dn : M →ₗ[ℂ] N) (V0 : Submodule ℂ M) (x : V0) :
    iota dn V0 (Submodule.Quotient.mk x) = dn x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
