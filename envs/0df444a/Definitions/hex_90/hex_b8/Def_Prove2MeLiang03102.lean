-- Prove2me | Definitions.hex_90.hex_b8.Def_Prove2MeLiang03102
-- name    : Prove2MeLiang03102
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:34.662427+00:00
-- url     : https://prove2.me/theorems/90b8c6d2-42fb-5b42-8bd9-0fc0f8fe178e
-- title:
--   Liang’s fixed slice-period conjecture fails for the $0.3102$ misère game — definitions
-- statement:
--   Positions are lists of nonnegative heap sizes, with zero serving as an inert place holder. A move replaces exactly one size according to the specified rule. The player with no legal move wins in misère play. Every move decreases the sum, which is a sufficient recursion bound. Whole heaps of size 1 or 2 may be removed; a subtraction of 1 or 4 must leave a positive heap. The fixed zero heap is omitted.
-- source:
--   Kai Liang, Conjecture 4.3 and Definition 4.2, three-heap slice of game 0.3102, https://arxiv.org/pdf/2611.29198v1#page=9

import Mathlib

namespace Prove2MeLiang03102

def Allowed (h h' : ℕ) : Prop :=
  (h'=0 ∧ (h=1 ∨ h=2)) ∨ (0 < h' ∧ (h=h'+1 ∨ h=h'+4))

def Step (P Q : List ℕ) : Prop :=
  ∃ l r : List ℕ, ∃ h h' : ℕ, P=l++h::r ∧ Q=l++h'::r ∧ Allowed h h'

def winsUpTo : ℕ → List ℕ → Prop
  | 0, _ => True
  | fuel+1, P => (¬ ∃ Q, Step P Q) ∨ ∃ Q, Step P Q ∧ ¬ winsUpTo fuel Q

def winning (P : List ℕ) : Prop := winsUpTo P.sum P

def DiagonalPeriod (p : ℕ) : Prop :=
  ∃ b : ℕ, ∀ m g : ℕ, b ≤ m → (winning [2,m,m+g] ↔ winning [2,m+p,m+g+p])

def EdgePeriod (p : ℕ) : Prop :=
  ∃ b : ℕ, ∀ g : ℕ, b ≤ g → (winning [2,2,2+g] ↔ winning [2,2,2+g+p])

end Prove2MeLiang03102


