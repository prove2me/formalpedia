-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.UnitOrd.ord_unit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:14:54.923499+00:00
-- url     : https://prove2.me/submissions/69e1ad01-7d4e-411b-97f7-d8f248688f81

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
theorem _root_.solution {x y : R} (hx : IsUnit x) (hy : IsUnit y) (h : x = y) :
    v.ord hx.unit = v.ord hy.unit := by
  congr 1; ext; simp [h]
end GroundTheory.PAdicHodge.PhiModule.UnitOrd
