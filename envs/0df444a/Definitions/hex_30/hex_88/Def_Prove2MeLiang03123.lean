-- Prove2me | Definitions.hex_30.hex_88.Def_Prove2MeLiang03123
-- name    : Prove2MeLiang03123
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:32.938486+00:00
-- url     : https://prove2.me/theorems/30880eb7-1dc6-5f7b-828c-cf58c0d9cc5d
-- title:
--   Complete bulk and normalized edge rule for Liang’s $0.3123$ slice — definitions
-- statement:
--   Positions are lists of nonnegative heap sizes, with zero serving as an inert place holder. A move replaces exactly one size according to the specified rule. The player with no legal move wins in misère play. Every move decreases the sum, which is a sufficient recursion bound. Whole heaps of size 1, 2, or 4 may be removed. The allowed positive remainder comes from a subtraction of 1, 3, or 4.
-- source:
--   Kai Liang, Open Problem 6.2, https://arxiv.org/pdf/2611.29198#page=13

import Mathlib

namespace Prove2MeLiang03123

def Allowed (h h' : ℕ) : Prop :=
  (h'=0 ∧ (h=1 ∨ h=2 ∨ h=4)) ∨
  (0 < h' ∧ (h=h'+1 ∨ h=h'+3 ∨ h=h'+4))

def Step (P Q : List ℕ) : Prop :=
  ∃ l r : List ℕ, ∃ h h' : ℕ, P=l++h::r ∧ Q=l++h'::r ∧ Allowed h h'

def winsUpTo : ℕ → List ℕ → Prop
  | 0, _ => True
  | fuel+1, P => (¬ ∃ Q, Step P Q) ∨ ∃ Q, Step P Q ∧ ¬ winsUpTo fuel Q

def winning (P : List ℕ) : Prop := winsUpTo P.sum P

def LosesPair (m d : ℕ) : Prop :=
  match d%7 with
  | 0 => m%7=1
  | 1 => m%7=5
  | 2 => m%7=0 ∨ m%7=1
  | 3 => m%7=3 ∨ m%7=4
  | 5 => m%7=2 ∨ m%7=3 ∨ m%7=6
  | _ => False

def normalize (b x : ℕ) : ℕ := if x < b then x else b+(x-b)%7

end Prove2MeLiang03123


