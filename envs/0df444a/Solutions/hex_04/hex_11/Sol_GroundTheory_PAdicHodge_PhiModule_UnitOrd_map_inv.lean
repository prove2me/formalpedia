-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.UnitOrd.map_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:22:45.388298+00:00
-- url     : https://prove2.me/submissions/0c42f01d-bf30-4c88-95dc-e2d66d39f48e

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one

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
theorem _root_.solution (a : Rˣ) : v.ord a⁻¹ = -v.ord a := by
  have := v.map_mul a a⁻¹
  rw [mul_inv_cancel, v.map_one] at this
  omega
end GroundTheory.PAdicHodge.PhiModule.UnitOrd
