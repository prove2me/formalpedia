-- Prove2me | Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
-- name    : FourCubesMinimum_FourCubes_MinimumGcdTable
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:31:18.810366+00:00
-- url     : https://prove2.me/theorems/6dd501d1-74e4-54dc-84af-c630a96fea42
-- title:
--   Eleven gcd rows and their pencil certificates
-- statement:
--   Defines the eleven rows selecting pairs of Eisenstein linear factors of the auxiliary cubic, marking a double base point or a joining line where appropriate. Provides integral base points, linear and quadratic samples at those points, and the fixed pencil with origin (2,−3,5) and direction (7,11,−13). The finite-field coefficient tables modulo 43 and the associated polynomial and determinant definitions support the common-divisor degree calculations.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGcdTable.lean

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic

set_option autoImplicit false


namespace FourCubes.Minimum

 abbrev p2m_FourCubes_MinimumGcdTable_E := Eisenstein.IntegerRing

/-- Data from the eleven rows of Section 2, using zero-based coordinates. -/
structure MinimumGcdRow where
  leftFirst : Fin 4
  leftSecond : Fin 4
  rightFirst : Fin 4
  rightSecond : Fin 4
  leftRoot : Fin 3
  rightRoot : Fin 3
  linePair : Option (Fin 6 × Fin 6)
  doublePoint : Option (Fin 6)

def minimumGcdRow : Fin 11 → MinimumGcdRow :=
  ![⟨0,1,2,3,0,0,some (0,1),none⟩,
    ⟨0,1,2,3,1,2,none,some 3⟩,
    ⟨0,1,2,3,2,1,none,some 2⟩,
    ⟨0,2,1,3,0,0,some (4,5),none⟩,
    ⟨0,2,1,3,1,0,some (0,2),none⟩,
    ⟨0,2,1,3,1,1,none,some 0⟩,
    ⟨0,2,1,3,2,0,some (1,3),none⟩,
    ⟨0,2,1,3,2,2,none,some 1⟩,
    ⟨0,3,1,2,0,0,some (2,3),none⟩,
    ⟨0,3,1,2,1,2,none,some 5⟩,
    ⟨0,3,1,2,2,1,none,some 4⟩]

def minimumSelectPair {R : Type*} [CommRing R] (ω : R) (r : MinimumGcdRow)
    (q : Quadruple R) : R × R :=
  let coord : Fin 4 → R := ![q.x, q.y, q.z, q.w]
  (coord r.leftFirst + pairRoot ω r.leftRoot * coord r.leftSecond,
    coord r.rightFirst + pairRoot ω r.rightRoot * coord r.rightSecond)

def minimumRowPair {R : Type*} [CommRing R] (ω : R) (r : MinimumGcdRow)
    (v : Triple R) : R × R :=
  minimumSelectPair ω r (cubic v)

def integralMinimumBasePoint (i : Fin 6) : Triple p2m_FourCubes_MinimumGcdTable_E :=
  let p := minimumBasePoint i
  ⟨⟨p.a.re, p.a.im⟩, ⟨p.b.re, p.b.im⟩, ⟨p.c.re, p.c.im⟩⟩

 def addTriple {R : Type*} [Add R] (x y : Triple R) : Triple R :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩

 def subTriple {R : Type*} [Sub R] (x y : Triple R) : Triple R :=
  ⟨x.a-y.a, x.b-y.b, x.c-y.c⟩

 def axes {R : Type*} [Zero R] [One R] : Fin 3 → Triple R :=
  ![⟨1,0,0⟩, ⟨0,1,0⟩, ⟨0,0,1⟩]

 def rowValue (r : Fin 11) (v : Triple p2m_FourCubes_MinimumGcdTable_E) : p2m_FourCubes_MinimumGcdTable_E × p2m_FourCubes_MinimumGcdTable_E :=
  minimumRowPair QuadraticAlgebra.omega (minimumGcdRow r) v

/-- Twice the linear term in the axial direction, with the cubic term
removed by subtracting twice the value at the direction vector. -/
def minimumRowLinearSample (r : Fin 11) (b v : Triple p2m_FourCubes_MinimumGcdTable_E) : p2m_FourCubes_MinimumGcdTable_E × p2m_FourCubes_MinimumGcdTable_E :=
  let p := rowValue r (addTriple b v)
  let q := rowValue r (subTriple b v)
  let t := rowValue r v
  (p.1-q.1-2*t.1, p.2-q.2-2*t.2)

/-- Twice the quadratic term in a direction at a base point where
both cubic values vanish. -/
def minimumRowQuadraticSample (r : Fin 11) (b v : Triple p2m_FourCubes_MinimumGcdTable_E) : p2m_FourCubes_MinimumGcdTable_E × p2m_FourCubes_MinimumGcdTable_E :=
  let p := rowValue r (addTriple b v)
  let q := rowValue r (subTriple b v)
  (p.1+q.1, p.2+q.2)










 def scaleTriple {R : Type*} [Mul R] (s : R) (v : Triple R) : Triple R :=
  ⟨s*v.a, s*v.b, s*v.c⟩

 def cubicCoord {R : Type*} [CommRing R] (v : Triple R) : Fin 4 → R :=
  let f := cubic v
  ![f.x, f.y, f.z, f.w]









section ModularPencil

open Polynomial

local instance instFactPrimeOfNatNat_fourCubes : Fact (Nat.Prime 43) := ⟨by decide⟩

 def pencilA : Fin 11 → Fin 4 → ZMod 43 :=
  ![![4,17,3,12],
    ![40,29,15,40],
    ![41,15,1,36],
    ![12,17,33,24],
    ![2,29,23,26],
    ![2,29,23,26],
    ![28,15,6,38],
    ![28,15,6,38],
    ![32,36,17,17],
    ![36,14,13,27],
    ![17,11,32,1]]

 def pencilB : Fin 11 → Fin 4 → ZMod 43 :=
  ![![16,41,23,11],
    ![1,16,38,38],
    ![20,19,19,21],
    ![8,41,36,42],
    ![8,41,36,42],
    ![12,19,32,9],
    ![8,41,36,42],
    ![36,16,8,26],
    ![31,22,9,6],
    ![4,20,25,20],
    ![21,34,42,8]]

 def pencilU : Fin 11 → Fin 4 → ZMod 43 :=
  ![![39,14,0,0],
    ![9,6,36,0],
    ![12,20,28,0],
    ![6,15,0,0],
    ![1,2,0,0],
    ![17,21,34,0],
    ![3,20,0,0],
    ![3,15,26,0],
    ![34,27,0,0],
    ![25,3,40,0],
    ![33,20,34,0]]

 def pencilV : Fin 11 → Fin 4 → ZMod 43 :=
  ![![14,16,0,0],
    ![28,40,30,0],
    ![12,16,38,0],
    ![11,16,0,0],
    ![9,9,0,0],
    ![8,18,26,0],
    ![31,29,0,0],
    ![18,40,5,0],
    ![10,31,0,0],
    ![1,31,32,0],
    ![2,37,28,0]]

 def pencilD : Fin 11 → Fin 4 → ZMod 43 :=
  ![![36,1,0,0],
    ![1,0,0,0],
    ![1,0,0,0],
    ![31,1,0,0],
    ![31,1,0,0],
    ![1,0,0,0],
    ![31,1,0,0],
    ![1,0,0,0],
    ![22,1,0,0],
    ![1,0,0,0],
    ![1,0,0,0]]

 def pencilQA : Fin 11 → Fin 4 → ZMod 43 :=
  ![![24,1,12,0],
    ![40,29,15,40],
    ![41,15,1,36],
    ![42,20,24,0],
    ![7,34,26,0],
    ![2,29,23,26],
    ![12,32,38,0],
    ![28,15,6,38],
    ![21,30,17,0],
    ![36,14,13,27],
    ![17,11,32,1]]

 def pencilQB : Fin 11 → Fin 4 → ZMod 43 :=
  ![![10,14,11,0],
    ![1,16,38,38],
    ![20,19,19,21],
    ![28,24,42,0],
    ![28,24,42,0],
    ![12,19,32,9],
    ![28,24,42,0],
    ![36,16,8,26],
    ![19,6,6,0],
    ![4,20,25,20],
    ![21,34,42,8]]

/-- Horner form for the four coefficients, low to high. -/
 noncomputable def pencilPoly (a : Fin 4 → ZMod 43) : Polynomial (ZMod 43) :=
  C (a 0) + X*(C (a 1) + X*(C (a 2) + X*C (a 3)))

 def pencilValue (a : Fin 4 → ZMod 43) (t : ZMod 43) : ZMod 43 :=
  a 0 + t*(a 1 + t*(a 2 + t*a 3))




















/-- The polynomial pair obtained by substituting the manuscript's pencil. -/
noncomputable def minimumPencilPair {R : Type*} [CommRing R] (ω : R) (r : Fin 11) :
    Polynomial R × Polynomial R :=
  minimumRowPair (C ω) (minimumGcdRow r) ⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩










 def pencilReduce : p2m_FourCubes_MinimumGcdTable_E →+* ZMod 43 :=
  (QuadraticAlgebra.lift ⟨(6 : ZMod 43), by decide⟩).toRingHom











end ModularPencil

section FractionPencil

open Polynomial

def mapTriple {R S : Type*} (f : R → S) (v : Triple R) : Triple S :=
  ⟨f v.a, f v.b, f v.c⟩

/-- The linear equation of the line joining the first two arguments. -/
def lineDet {R : Type*} [CommRing R] (x y v : Triple R) : R :=
  (x.b*y.c-x.c*y.b)*v.a + (x.c*y.a-x.a*y.c)*v.b + (x.a*y.b-x.b*y.a)*v.c





 def pencilOrigin {R : Type*} [CommRing R] : Triple R := ⟨2,-3,5⟩

def pencilDirection {R : Type*} [CommRing R] : Triple R := ⟨7,11,-13⟩









variable {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K]

/-- The determinant of the joining line, restricted to the manuscript's pencil. -/
noncomputable def minimumPencilLine (K : Type*) [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] (i j : Fin 6) :
    Polynomial K :=
  let f := algebraMap p2m_FourCubes_MinimumGcdTable_E K
  let d := lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j)
  C (f (d pencilOrigin)) + C (f (d pencilDirection)) * X











end FractionPencil

section CubicRows

open Polynomial

/-- The two selected cubics before restricting to the pencil. -/
noncomputable def minimumCubicPair {K : Type*} [CommRing K] (ω : K) (r : Fin 11) :
    MvPolynomial (Fin 3) K × MvPolynomial (Fin 3) K :=
  minimumRowPair (MvPolynomial.C ω) (minimumGcdRow r)
    ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2⟩





 noncomputable def cubicPencilCoordinate {K : Type*} [CommRing K] (i : Fin 3) :
    Polynomial K := ![C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X] i











/-- The gcd candidates for the three-variable cubics, before blowing up the
six base points. The exceptional rows have candidate 1 at this stage. -/
noncomputable def minimumCubicFactor {K : Type*} [CommRing K] (f : p2m_FourCubes_MinimumGcdTable_E →+* K) (r : Fin 11) :
    MvPolynomial (Fin 3) K :=
  match (minimumGcdRow r).linePair with
  | none => 1
  | some (i,j) =>
    let g := MvPolynomial.C.comp f
    lineDet (mapTriple g (integralMinimumBasePoint i)) (mapTriple g (integralMinimumBasePoint j))
      ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2⟩





end CubicRows

section BasePointPencils

open Polynomial

/-- Restrict a selected row to the affine pencil b + X v. -/
noncomputable def minimumBasePencil (r : Fin 11) (b v : Triple p2m_FourCubes_MinimumGcdTable_E) :
    Polynomial p2m_FourCubes_MinimumGcdTable_E × Polynomial p2m_FourCubes_MinimumGcdTable_E :=
  minimumRowPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E)) (minimumGcdRow r)
    (addTriple (mapTriple C b) (scaleTriple X (mapTriple C v)))







end BasePointPencils

section DoublePoint

 def cubicLinearSample {R : Type*} [CommRing R] (x v : Triple R) (i : Fin 4) : R :=
  cubicCoord (addTriple x v) i - cubicCoord (subTriple x v) i - 2*cubicCoord v i





end DoublePoint

end FourCubes.Minimum


