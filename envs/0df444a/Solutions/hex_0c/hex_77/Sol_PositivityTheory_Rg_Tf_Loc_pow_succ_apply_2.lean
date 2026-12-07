-- Prove2me | solution 2 for PositivityTheory.Rg.Tf.Loc.pow_succ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:34:41.841277+00:00
-- url     : https://prove2.me/submissions/edd5295c-1938-47ae-b8d1-d814bb847e77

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
variable {G : Type*} [Group G]
theorem solution (θ : Monoid.End G) (m : ℕ) (g : G) :
    (θ ^ (m + 1)) g = (θ ^ m) (θ g) := by 
  rfl
