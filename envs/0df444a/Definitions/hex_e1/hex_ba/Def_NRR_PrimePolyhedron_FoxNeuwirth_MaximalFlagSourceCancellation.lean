-- Prove2me | Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:47:43.531117+00:00
-- url     : https://prove2.me/theorems/e1ba1a5c-2adb-5e7e-8cb1-b4f7d67a985a
-- title:
--   Maximal Flag Source Cancellation
-- statement:
--   Definitions and structural lemmas for Maximal Flag Source Cancellation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
set_option autoImplicit true
namespace NRR
open scoped BigOperators
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
namespace FoxNeuwirthOrderComplex
namespace MaximalFlagCode
open TopFlagSubdivision
theorem faceDimEq (hp : Nat.Prime p) : (p - 2) + 2 = p - 1 + 1 := by
  have := hp.two_le; omega
def bottomDelIdx : Fin ((p - 2) + 2) := ⟨0, by omega⟩
noncomputable def codedFaceTerm
    (hp : Nat.Prime p)
    (target : Simplex p (p - 2))
    (k : Fin ((p - 2) + 2))
    (z : Code p) : ZMod p :=
  if (toSimplex hp z).restrict (deleteFace hp (Fin.cast (faceDimEq hp) k)) = target then
    SimplicialChain.faceSign (R := ZMod p) k * (coefficient z : ZMod p)
  else 0
noncomputable def codedDeletionCoefficient
    (hp : Nat.Prime p)
    (target : Simplex p (p - 2))
    (k : Fin ((p - 2) + 2)) : ZMod p :=
  ∑ z : Code p, codedFaceTerm hp target k z
structure CompleteEncoding (hp : Nat.Prime p) : Prop where
  bijective_toSimplex : Function.Bijective (toSimplex hp : Code p → Simplex p (p - 1))
  coefficient_eq : ∀ z : Code p,
    TopFlagSubdivision.integralCoefficient (toSimplex hp z) = coefficient z
noncomputable def codeEquivSimplex
    (hp : Nat.Prime p) (henc : CompleteEncoding hp) :
    Code p ≃ Simplex p (p - 1) :=
  Equiv.ofBijective (toSimplex hp) henc.bijective_toSimplex
end MaximalFlagCode
end FoxNeuwirthOrderComplex
namespace AAK
end AAK
end NRR


