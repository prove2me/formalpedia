-- Prove2me | Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:15:49.964017+00:00
-- url     : https://prove2.me/theorems/151d6874-4c6a-50d8-ba2b-9af8265ceafe
-- title:
--   Equivariant Prism Generic Perturbation
-- statement:
--   Definitions and structural lemmas for Equivariant Prism Generic Perturbation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean

import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace NRR
open scoped BigOperators
open MvPolynomial Polynomial
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismGenericPerturbation
open AffinePositiveRayBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericityNonzero
open SubdivisionPrismCharts
variable {p : Nat}
def AssignmentClose {J : Type*} (a b : J → Real) (eps : Real) : Prop :=
  ∀ j, |a j - b j| < eps
def CodimTwoMinorRegular
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L) : Prop :=
  ∀ f : CodimTwoFace p,
    Matrix.det (codimTwoDeviationMatrix hp N L a q f) ≠ 0
noncomputable def omittedIndex
    (i j : Fin (p + 1)) (hij : i ≠ j) : Fin p :=
  Classical.choose (Fin.exists_succAbove_eq hij.symm)
def LocalAffineCoordinateNormMargin
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (m : Real) : Prop :=
  ∀ (q : PrismCell hp N L) (w : StandardSimplex p),
    ∃ j : Fin p,
      m ≤ |VertexMap.affineValue (localVertexMap hp N L a q) w j|
structure Result
    (hp : Nat.Prime p) (N L : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁)
    (m : Real) where
  assignment : Assignment hp N L
  closeToHomotopy : AssignmentClose assignment (homotopyAssignment hp N L H) (m / 2)
  facetRegular : ∀ q : PrismCell hp N L,
    AffinePositiveRayBoundary.VertexMap.FacetRegular hp (localVertexMap hp N L assignment q)
  avoidsCodimTwo : ∀ q : PrismCell hp N L,
    AffinePositiveRayBoundary.VertexMap.AvoidsCodimTwoDeviationZero hp (localVertexMap hp N L assignment q)
  retainedMargin :
    LocalAffineCoordinateNormMargin hp N L assignment (m / 2)
  avoidsOrigin : ∀ q : PrismCell hp N L,
    AffinePositiveRayBoundary.VertexMap.AvoidsOrigin (localVertexMap hp N L assignment q)
  generalPosition : ∀ q : PrismCell hp N L,
    AffinePositiveRayBoundary.VertexMap.GeneralPosition hp (localVertexMap hp N L assignment q)
end EquivariantPrismGenericPerturbation
end FoxNeuwirthOrderComplex
end NRR


