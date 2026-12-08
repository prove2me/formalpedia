-- Prove2me | Definitions.hex_c1.hex_e9.Def_Prove2MePlambeckSiegel03312
-- name    : Prove2MePlambeckSiegel03312
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T07:18:36.911485+00:00
-- url     : https://prove2.me/theorems/c1e98d8e-98fa-537b-ac32-ea5b6ab7b446
-- title:
--   The infinite misère quotient for Plambeck–Siegel game $0.3312$ — definitions
-- statement:
--   A move chooses one heap and either removes a whole heap of size 1, 2 or 3, or subtracts 1, 2 or 4 leaving a positive heap. Positions are lists, and size zero serves as an inert heap. The sum bounds play length, and no legal move is a win for the player to move under misère convention.
-- source:
--   Plambeck–Siegel, Appendix A.4 and Figure 7; restated as Liang Open Problem 6.1 (https://arxiv.org/abs/2611.29198v1), https://arxiv.org/abs/math/0609825

import Mathlib

namespace Prove2MePlambeckSiegel03312

def Step (P Q : List ℕ) : Prop :=
  ∃ l r : List ℕ, ∃ h h' : ℕ,
    P=l++h::r ∧ Q=l++h'::r ∧
    ((h'=0 ∧ (h=1 ∨ h=2 ∨ h=3)) ∨
      (0 < h' ∧ (h=h'+1 ∨ h=h'+2 ∨ h=h'+4)))

def winsUpTo : ℕ → List ℕ → Prop
  | 0, _ => True
  | fuel+1, P => (¬ ∃ Q, Step P Q) ∨ ∃ Q, Step P Q ∧ ¬ winsUpTo fuel Q

def winning (P : List ℕ) : Prop := winsUpTo P.sum P

def equivalent (P Q : List ℕ) : Prop := ∀ C, winning (C++P) ↔ winning (C++Q)

def heap (j : ℕ) : ℕ := 21+6*j

def normalize (b p x : ℕ) : ℕ := if x < b then x else b+(x-b)%p

def triple (a d e : ℕ) : List ℕ := [a,a+d,a+d+e]

end Prove2MePlambeckSiegel03312


