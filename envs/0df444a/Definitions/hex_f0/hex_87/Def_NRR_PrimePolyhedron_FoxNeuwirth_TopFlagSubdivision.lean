-- Prove2me | Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:41:37.965727+00:00
-- url     : https://prove2.me/theorems/f0870d65-c4e3-5f97-b8ad-2d0c271e0362
-- title:
--   Top Flag Subdivision
-- statement:
--   Definitions and structural lemmas for Top Flag Subdivision, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagSubdivision.lean

import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Permutation
set_option autoImplicit true
namespace NRR
open scoped BigOperators
variable {p : Nat}
namespace FoxNeuwirthOrderComplex
namespace TopFlagSubdivision
def barIndicator (c : BarredPermutation p) (r : Fin (p - 1)) : Int :=
  if r ∈ c.bars then 1 else 0
def barDifferenceMatrix (s : Simplex p (p - 1)) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) Int :=
  fun r k => barIndicator (s k.castSucc) r - barIndicator (s k.succ) r
def barRemovalDeterminant (s : Simplex p (p - 1)) : Int :=
  Matrix.det (barDifferenceMatrix s)
def permutationOrientationSign (c : BarredPermutation p) : Int :=
  ((Equiv.Perm.sign c.rank : ℤˣ) : ℤ)
def integralCoefficient (s : Simplex p (p - 1)) : Int :=
  permutationOrientationSign (s 0) * barRemovalDeterminant s
def chain : SimplicialChain (ZMod p) p (p - 1) :=
  fun s => (integralCoefficient s : ZMod p)
noncomputable def boundary (hp : Nat.Prime p) :
    SimplicialChain (ZMod p) p (p - 2) := by
  have hdim : p - 1 = (p - 2) + 1 := by
    have := hp.two_le
    omega
  exact SimplicialChain.boundary (d := p - 2) (hdim ▸ chain)
noncomputable def deletionCoefficient
    (hp : Nat.Prime p)
    (target : Simplex p (p - 2))
    (k : Fin ((p - 2) + 2)) : ZMod p := by
  have hdim : p - 1 = (p - 2) + 1 := by
    have := hp.two_le
    omega
  exact ∑ source : Simplex p ((p - 2) + 1),
    SimplicialChain.faceContribution
      (hdim ▸ chain) target source k
def InternalCancellation (hp : Nat.Prime p) : Prop :=
  ∀ (target : Simplex p (p - 2)) (k : Fin ((p - 2) + 2)),
    k.1 < p - 1 → deletionCoefficient hp target k = 0
def TerminalCancellation (hp : Nat.Prime p) : Prop :=
  ∀ (target : Simplex p (p - 2)) (k : Fin ((p - 2) + 2)),
    k.1 = p - 1 → deletionCoefficient hp target k = 0
def RankTwoCancellationTheorem : Prop :=
  ∀ {p : Nat} (hp : Nat.Prime p), InternalCancellation hp
def TerminalMultiplicityTheorem : Prop :=
  ∀ {p : Nat} (hp : Nat.Prime p), TerminalCancellation hp
end TopFlagSubdivision
end FoxNeuwirthOrderComplex
namespace AAK
end AAK
end NRR


