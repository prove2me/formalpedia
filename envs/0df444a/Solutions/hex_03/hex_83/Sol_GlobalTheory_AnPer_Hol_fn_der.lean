-- Prove2me | solution 1 for GlobalTheory.AnPer.Hol.fn_der
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:18:47.068257+00:00
-- url     : https://prove2.me/submissions/dce9680f-ffff-468d-ade5-e32b03b8f3b8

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
theorem _root_.solution (v : E) (f : _root_.GlobalTheory.AnPer.Hol W) {p : E} (hp : p ∈ W) :
    (_root_.GlobalTheory.AnPer.Hol.der v f).fn p =
      fderiv ℂ f.fn p v :=
  _root_.GlobalTheory.AnPer.Hol.fn_derFun v f hp
end _root_.GlobalTheory.AnPer.Hol
end GlobalTheory.AnPer.Hol
