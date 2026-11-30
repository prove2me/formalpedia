-- Prove2me | solution 1 for GlobalTheory.AnPer.Hol.ev_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:18:41.577833+00:00
-- url     : https://prove2.me/submissions/48d469b9-0516-4b15-aafc-7cd2dad9b052

import Mathlib
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FderivFnCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace Filter Topology
open GlobalTheory GlobalTheory.AnPer
variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E'']
open GlobalTheory.AnPer.Hol
variable {W : Opens E} {W' : Opens E'} {W'' : Opens E''}
set_option autoImplicit false
open TopologicalSpace Filter Topology
variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E'']
variable {W : Opens E} {W' : Opens E'} {W'' : Opens E''}
namespace GlobalTheory.AnPer.Hol
namespace _root_.GlobalTheory.AnPer.Hol
theorem _root_.solution (p : E) (hp : p ∈ W) (f : _root_.GlobalTheory.AnPer.Hol W) :
    _root_.GlobalTheory.AnPer.Hol.ev p hp f = f.fn p := by
  rw [_root_.GlobalTheory.AnPer.Hol.fn_of_mem f hp]
  rfl
end _root_.GlobalTheory.AnPer.Hol
end GlobalTheory.AnPer.Hol
