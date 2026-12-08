-- Prove2me | Definitions.hex_16.hex_bd.Def_Prove2MePlanarSubtraction
-- name    : Prove2MePlanarSubtraction
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T07:18:34.234659+00:00
-- url     : https://prove2.me/theorems/16bdcd18-0a77-5f19-aea8-36b3561178dd
-- title:
--   A finite planar subtraction game with nonsemilinear outcomes — definitions
-- statement:
--   A legal move subtracts one of the listed vectors while keeping both coordinates nonnegative. The player to move wins precisely when some legal move reaches a losing position. Semilinearity means a finite union of base points plus nonnegative integer combinations of finitely many vectors.
-- source:
--   Larsson, Saha and Yokoo, Definition 56 and Conjecture 57, and Gurvich and Vyalyi, Conjecture 2, https://arxiv.org/html/2307.12458v4

import Mathlib

namespace Prove2MePlanarSubtraction

open scoped BigOperators

def Move (d : ℕ×ℕ) : Prop :=
  (d.2=0 ∧ d.1 ∈ ({6,7,8,12,20,28,29,33,38,41,49,57,63} : Finset ℕ)) ∨
    d=(33,1) ∨ d=(62,1)

def Wins (x y : ℕ) : Prop :=
  (Nat.strongRecOn (motive := fun _ => ℕ → Prop) x
    (fun m prev h =>
      ∃ d : ℕ×ℕ, Move d ∧ ∃ hd : 0 < d.1 ∧ d.1 ≤ m,
        d.2 ≤ h ∧ ¬ prev (m-d.1) (by omega) (h-d.2))) y

def LinearMember (b : ℕ×ℕ) (g : List (ℕ×ℕ)) (p : ℕ×ℕ) : Prop :=
  ∃ a : Fin g.length → ℕ,
    p.1=b.1+∑ i, a i*(g.get i).1 ∧
    p.2=b.2+∑ i, a i*(g.get i).2

def Semilinear (S : Set (ℕ×ℕ)) : Prop :=
  ∃ k : ℕ, ∃ b : Fin k → ℕ×ℕ, ∃ g : Fin k → List (ℕ×ℕ),
    S={p | ∃ i, LinearMember (b i) (g i) p}

end Prove2MePlanarSubtraction


