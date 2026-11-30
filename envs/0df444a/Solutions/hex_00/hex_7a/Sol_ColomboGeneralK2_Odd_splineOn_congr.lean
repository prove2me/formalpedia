-- Prove2me | solution 1 for ColomboGeneralK2.Odd.splineOn_congr
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:18:12.861457+00:00
-- url     : https://prove2.me/submissions/d6eac897-e7b8-475b-a906-b50225538264

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {n : Nat} [NeZero n] {K K' : Fin n → ℝ}
    (h : knotAt K = knotAt K') (i k : Nat) (y : ℝ) :
    splineOn K i k y = splineOn K' i k y := by
  induction k generalizing i with
  | zero => simp [splineOn, h]
  | succ k ih =>
    unfold splineOn wLK wRK
    rw [h, ih i, ih (i + 1)]
