-- Prove2me | solution 2 for PositivityTheory.Rg.Tf.Loc.sigmaGL_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:46:50.911166+00:00
-- url     : https://prove2.me/submissions/3599f7f1-b6da-426d-a23e-75d2acea581e

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial
open scoped ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Tf PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
theorem solution : (sigmaGL (1 : E ≃ₐ[k] E) : Monoid.End (GL n E)) = 1 := by 
  first | rfl | exact map_one _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
