-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.UnitOrd.map_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:45:27.754641+00:00
-- url     : https://prove2.me/submissions/7271bfa5-d209-43a0-89f0-5c619576eeb4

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
theorem _root_.solution (a : Rˣ) (n : ℕ) : v.ord (a ^ n) = n * v.ord a := by
  induction n with
  | zero => simp [v.map_one]
  | succ n ih => rw [pow_succ, v.map_mul, ih]; push_cast; ring
end GroundTheory.PAdicHodge.PhiModule.UnitOrd
