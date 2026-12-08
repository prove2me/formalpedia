-- Prove2me | Definitions.hex_30.hex_74.Def_Prove2MeTwoShellCounterfamily
-- name    : Prove2MeTwoShellCounterfamily
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:17:01.776577+00:00
-- url     : https://prove2.me/theorems/307433be-1678-5213-9ad4-bfe379c48cac
-- title:
--   Coulangeon–Lazzarini shell-design counterexamples with arbitrarily long initial runs — definitions
-- statement:
--   Shell levels are squared Euclidean norms. Spherical 2-designs have zero first moments and a covariance sum equal to shell cardinality times squared radius divided by dimension, with off-diagonal entries zero.
-- source:
--   Coulangeon and Lazzarini, Spherical designs and heights of Euclidean lattices, Conjecture 21, §5.3, https://arxiv.org/pdf/1401.2891#page=15

import Mathlib

namespace Prove2MeTwoShellCounterfamily

def ParityLattice {n : ℕ} (x : Fin n → ℤ) : Prop :=
  (∀ i, Even (x i)) ∨ ∀ i, if i.val = 0 then Even (x i) else Odd (x i)

def shell (n r : ℕ) : Set (Fin n → ℤ) :=
  {x | ParityLattice x ∧ (∑ i, (x i)^2) = (r : ℤ)}

def IsDesign (n r : ℕ) : Prop :=
  (shell n r).Nonempty ∧ (shell n r).Finite ∧
  (∀ i : Fin n, (∑' x : shell n r, x.val i) = 0) ∧
  ∀ i j : Fin n,
    (n : ℤ) * (∑' x : shell n r, x.val i * x.val j) =
      if i = j then ((shell n r).ncard : ℤ) * r else 0

end Prove2MeTwoShellCounterfamily


