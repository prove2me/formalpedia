-- Prove2me | Definitions.hex_cf.hex_0f.Def_MOP_ShellableBalls
-- name    : MOP_ShellableBalls
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:12:45.591894+00:00
-- url     : https://prove2.me/theorems/cf0fb52f-dd6e-5580-be7c-7f02749cdd3b
-- title:
--   Simplicial balls and recursive construction conditions for pure complexes
-- statement:
--   Shellability by gluing simplices and constructibility by gluing constructible subcomplexes are defined using a natural-number rank equal to dimension plus one. The standard geometric realization with nonnegative coordinates summing to $1$ and the ball condition of homeomorphism to a finite-dimensional closed ball are also defined.
-- source:
--   Bruno Benedetti and Gunter M. Ziegler, On Locally Constructible Spheres and Balls, arXiv:0902.0436v4 (2010-07-21), Section 1.1.3, PDF page 6, https://arxiv.org/pdf/0902.0436v4 . Recursive definitions of shellability and constructibility. R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 . Section 8, paragraph defining a simplicial ball by a homeomorphism of its geometric realization with a ball. The coordinate realization is the standard barycentric-coordinate realization. Rank zero represents the empty-face simplex, not the void complex.

import Definitions.hex_b9.hex_4e.Def_MOP_AlexanderUnion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Defs

noncomputable section
open scoped BigOperators

namespace MindUploadOpen.ShellableBalls
open MindUploadOpen.ConvexCodes

def simplex {n : ℕ} (s : Finset (Fin n)) : Code n :=
  {t | t ⊆ s}

inductive ShellableRank {n : ℕ} : Code n → ℕ → Prop
  | simplex (s : Finset (Fin n)) : ShellableRank (simplex s) s.card
  | attach {K : Code n} {s : Finset (Fin n)} {r : ℕ}
      (hK : ShellableRank K (r + 1)) (hs : s.card = r + 1)
      (hinter : ShellableRank (K ∩ simplex s) r) :
      ShellableRank (K ∪ simplex s) (r + 1)

inductive ConstructibleRank {n : ℕ} : Code n → ℕ → Prop
  | simplex (s : Finset (Fin n)) : ConstructibleRank (simplex s) s.card
  | glue {K L : Code n} {r : ℕ}
      (hK : ConstructibleRank K (r + 1))
      (hL : ConstructibleRank L (r + 1))
      (hinter : ConstructibleRank (K ∩ L) r) :
      ConstructibleRank (K ∪ L) (r + 1)

def Shellable {n : ℕ} (K : Code n) : Prop :=
  ∃ r : ℕ, ShellableRank K r

def Constructible {n : ℕ} (K : Code n) : Prop :=
  ∃ r : ℕ, ConstructibleRank K r

def realization {n : ℕ} (K : Code n) : Set (Space n) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ s ∈ K, ∀ i, i ∉ s → x i = 0}

def IsBallOfDim {n : ℕ} (K : Code n) (d : ℕ) : Prop :=
  Nonempty (↥(realization K) ≃ₜ
    ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))

def IsBall {n : ℕ} (K : Code n) : Prop :=
  ∃ d : ℕ, IsBallOfDim K d

end MindUploadOpen.ShellableBalls


