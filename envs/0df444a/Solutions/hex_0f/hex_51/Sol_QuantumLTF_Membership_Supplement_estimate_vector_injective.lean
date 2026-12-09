-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.estimate_vector_injective
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:20:05.59973+00:00
-- url     : https://prove2.me/submissions/8dcc46d5-f475-425a-a76f-45eb9a0df6a4

import Mathlib
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Section5OrientationLayout

theorem solution (n a f : ℕ) :
    Function.Injective (estimateVector (n:=n) (a:=a) f) := by
  intro x y he
  funext i j
  have H := congrFun (congrArg WithLp.ofLp he) i
  change fpVal (a+1) f (section5_lsb_to_msb (x i)) =
    fpVal (a+1) f (section5_lsb_to_msb (y i)) at H
  have Hval : bitsToNat (section5_lsb_to_msb (x i)) = bitsToNat (section5_lsb_to_msb (y i)) := by
    unfold fpVal at H
    have Hpos : 0 < (2:ℝ)^f := by positivity
    have HC := (div_left_inj' Hpos.ne').mp H
    exact_mod_cast sub_left_inj.mp HC
  have E : section5_lsb_to_msb (x i) = section5_lsb_to_msb (y i) := by
    apply (bitsEquivFin (a+1)).injective
    apply Fin.ext
    simpa only [bitsEquivFin_apply] using Hval
  have Hj := congrFun E j.rev
  simpa only [section5_lsb_to_msb,Fin.rev_rev] using Hj
