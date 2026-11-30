-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.UnitOrd.map_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:14:21.526361+00:00
-- url     : https://prove2.me/submissions/db2de7dd-a472-4af7-9787-dace8199d20e

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open GroundTheory.PAdicHodge.PhiModule.UnitOrd
variable (v : UnitOrd R φ)
namespace GroundTheory.PAdicHodge.PhiModule.UnitOrd
theorem _root_.solution : v.ord 1 = 0 := by
  have := v.map_mul 1 1
  rw [mul_one] at this
  omega
end GroundTheory.PAdicHodge.PhiModule.UnitOrd
