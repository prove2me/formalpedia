-- Prove2me | Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:14:20.219491+00:00
-- url     : https://prove2.me/theorems/7630c5c2-02ba-509b-90f1-b57b99064f0a
-- title:
--   Equivariant Prism Genericity Polynomials
-- statement:
--   Definitions and structural lemmas for Equivariant Prism Genericity Polynomials, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean

import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Theorems.hex_b3.hex_3d.Thm_NRR_IsPrimeEquivariant_id

set_option autoImplicit true
namespace NRR
open scoped BigOperators
open MvPolynomial
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismGenericityPolynomials
open EquivariantPrismVertexParameters
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
variable {p : Nat}
abbrev PolynomialRing (hp : Nat.Prime p) (N L : Nat) :=
  MvPolynomial (Parameter hp N L) Real
noncomputable def scalarPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (x : GlobalVertex hp N L) (j : Fin p) : PolynomialRing hp N L :=
  X (Quotient.mk _ (x, j))
noncomputable def vectorPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (x : GlobalVertex hp N L) : Fin p → PolynomialRing hp N L :=
  fun j => scalarPolynomial hp N L x j
noncomputable def localVertexPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (q : PrismCell hp N L) (i : Fin (p + 1)) :
    Fin p → PolynomialRing hp N L :=
  vectorPolynomial hp N L (sampleVertex hp N L (q, i))
noncomputable def deviationPolynomial
    (hp : Nat.Prime p) {N L : Nat}
    (y : Fin p → PolynomialRing hp N L) (r : Fin (p - 1)) :
    PolynomialRing hp N L :=
  y (ReferenceAffineOrbitCount.coordinateLabel hp r) -
    y (ReferenceAffineOrbitCount.lastLabel hp)
noncomputable def localVertexMap
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L) :
    AffinePositiveRayBoundary.VertexMap p where
  value i := localVertexValue hp N L a q i
noncomputable def assignmentEvalHom
    (hp : Nat.Prime p) (N L : Nat) (a : Assignment hp N L) :
    PolynomialRing hp N L →+* Real :=
  MvPolynomial.eval₂Hom (RingHom.id Real) a
noncomputable def facetMatrixPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (q : PrismCell hp N L) (k : Fin (p + 1)) :
    Matrix (Fin p) (Fin p) (PolynomialRing hp N L) :=
  fun r i => Fin.lastCases (C (1 : Real))
    (fun s => deviationPolynomial hp
      (localVertexPolynomial hp N L q (k.succAbove i)) s)
    (AffinePositiveRayBoundary.VertexMap.augmentedRowEquiv hp r)
noncomputable def facetDeterminantPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (q : PrismCell hp N L) (k : Fin (p + 1)) :
    PolynomialRing hp N L :=
  Matrix.det (facetMatrixPolynomial hp N L q k)
abbrev CodimTwoFace (p : Nat) := Fin (p + 1) × Fin p
instance codimTwoFaceFintype (p : Nat) : Fintype (CodimTwoFace p) := inferInstance
instance codimTwoFaceDecidableEq (p : Nat) : DecidableEq (CodimTwoFace p) := inferInstance
def secondOmissionIndex
    (hp : Nat.Prime p) (f : CodimTwoFace p) : Fin ((p - 1) + 1) :=
  Fin.cast (by have := hp.pos; omega) f.2
def codimTwoVertex
    (hp : Nat.Prime p) (f : CodimTwoFace p) (i : Fin (p - 1)) : Fin (p + 1) :=
  f.1.succAbove
    (Fin.cast (by have := hp.pos; omega) ((secondOmissionIndex hp f).succAbove i))
noncomputable def codimTwoDeviationMatrixPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (q : PrismCell hp N L) (f : CodimTwoFace p) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) (PolynomialRing hp N L) :=
  fun r i => deviationPolynomial hp
    (localVertexPolynomial hp N L q (codimTwoVertex hp f i)) r
noncomputable def codimTwoMinorPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (q : PrismCell hp N L) (f : CodimTwoFace p) :
    PolynomialRing hp N L :=
  Matrix.det (codimTwoDeviationMatrixPolynomial hp N L q f)
noncomputable def codimTwoDeviationMatrix
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L) (f : CodimTwoFace p) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) Real :=
  fun r i => AffinePositiveRayBoundary.VertexMap.deviation hp
    (localVertexValue hp N L a q (codimTwoVertex hp f i)) r
abbrev GenericityIndex (hp : Nat.Prime p) (N L : Nat) :=
  (PrismCell hp N L × Fin (p + 1)) ⊕
    (PrismCell hp N L × CodimTwoFace p)
noncomputable instance genericityIndexFintype
    (hp : Nat.Prime p) (N L : Nat) : Fintype (GenericityIndex hp N L) := inferInstance
noncomputable instance genericityIndexDecidableEq
    (hp : Nat.Prime p) (N L : Nat) : DecidableEq (GenericityIndex hp N L) := inferInstance
noncomputable def genericityPolynomial
    (hp : Nat.Prime p) (N L : Nat) :
    GenericityIndex hp N L → PolynomialRing hp N L
  | Sum.inl qk => facetDeterminantPolynomial hp N L qk.1 qk.2
  | Sum.inr qf => codimTwoMinorPolynomial hp N L qf.1 qf.2
end EquivariantPrismGenericityPolynomials
end FoxNeuwirthOrderComplex
end NRR


