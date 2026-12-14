-- Prove2me | Definitions.hex_fc.hex_65.Def_TG24E3c1C3Pub
-- name    : TG24E3c1C3Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T03:24:57.076372+00:00
-- url     : https://prove2.me/theorems/fc6516bc-bcc2-5eb0-8efe-285982f0d70b
-- title:
--   TG24E3c1C3 (public mirror)
-- statement:
--   Public mirror of TG24E3c1C3.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_79.hex_8b.Def_TG24E3aC3Pub
open MeasureTheory
open scoped BigOperators Classical
open Finset
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K

def outerCs (tv : Tr (ℕ × ℕ)) (dl : List ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => outerCs tv dl start i + termC tv dl (2 * (start + i) + 1)

theorem outerCs_nil (tv : Tr (ℕ × ℕ)) (dl : List ℕ) (s : ℕ) : outerCs tv dl s 0 = 0 := rfl

theorem outerCs_zero (tv : Tr (ℕ × ℕ)) (dl : List ℕ) (n : ℕ) : outerCs tv dl 0 n = outerC tv dl n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [outerCs, ih, outerC]
    have h2 : 2 * (0 + n) + 1 = 2 * n + 1 := by omega
    rw [h2]

theorem outerCs_add (tv : Tr (ℕ × ℕ)) (dl : List ℕ) (a : ℕ) : ∀ b c,
    outerCs tv dl a (b + c) = outerCs tv dl a b + outerCs tv dl (a + b) c := by
  intro b c
  induction c with
  | zero => rw [Nat.add_zero, outerCs_nil, Nat.add_zero]
  | succ c ih =>
    have hidx : 2 * (a + (b + c)) + 1 = 2 * ((a + b) + c) + 1 := by omega
    rw [Nat.add_succ, outerCs, ih, hidx, Nat.add_succ, outerCs, Nat.add_assoc]

set_option maxHeartbeats 0 in
theorem c1 : outerCs sV.tv sV.dl.reverse 0 2 = 13470413274866585192333114566591345432588041034168991379095552 := by
  unfold sV
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum


