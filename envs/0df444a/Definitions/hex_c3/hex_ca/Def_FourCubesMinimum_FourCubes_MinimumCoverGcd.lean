-- Prove2me | Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
-- name    : FourCubesMinimum_FourCubes_MinimumCoverGcd
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T22:32:20.71043+00:00
-- url     : https://prove2.me/theorems/c3cab790-7866-5154-be37-623643b001a9
-- title:
--   Selected gcds and rational Eisenstein coordinates
-- statement:
--   Defines the eleven selected polynomial and numerical pair gcds, the primitive-point predicate for the Eisenstein test family, the finite correction set in the fraction field, and the embedding of integral and fractional Eisenstein coefficients into the rational quadratic algebra. The two rational coordinate maps and their coefficientwise application to polynomials express an Eisenstein polynomial in its basis 1,ω.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumCoverGcd.lean

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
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
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily

set_option autoImplicit false



namespace FourCubes.Minimum

open MvPolynomial

 abbrev p2m_FourCubes_MinimumCoverGcd_E := Eisenstein.IntegerRing

 def coordinates {R : Type*} (q : Quadruple R) : Fin 4 → R :=
  ![q.x,q.y,q.z,q.w]

 def rowOrder (r : Fin 11) : Fin 4 → Fin 4 :=
  let row := minimumGcdRow r
  ![row.leftFirst,row.leftSecond,row.rightFirst,row.rightSecond]



/-- Specialize the polynomial gcd of a selected row in any four-cube map. -/
noncomputable def minimumSelectedGcd {σ : Type*} (q : Quadruple (MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_E))
    (r : Fin 11) : MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_E :=
  let p := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E)) (minimumGcdRow r) q
  polynomialPairGcd p.1 p.2

 noncomputable def numericalRowGcd (r : Fin 11) (q : Quadruple p2m_FourCubes_MinimumCoverGcd_E) : p2m_FourCubes_MinimumCoverGcd_E :=
  let p := minimumSelectPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E) (minimumGcdRow r) q
  integralPairGcd p.1 p.2

/-- A primitive quadruple over the Eisenstein integers. Integer Bézout
certificates also give this property after embedding the integers. -/
def MinimumTestPrimitive (q : Quadruple p2m_FourCubes_MinimumCoverGcd_E) : Prop :=
  ∀ d : p2m_FourCubes_MinimumCoverGcd_E, d ∣ q.x → d ∣ q.y → d ∣ q.z → d ∣ q.w → d ∣ 1







 abbrev p2m_FourCubes_MinimumCoverGcd_K := FractionRing p2m_FourCubes_MinimumCoverGcd_E

 noncomputable def toK : p2m_FourCubes_MinimumCoverGcd_E →+* p2m_FourCubes_MinimumCoverGcd_K := algebraMap _ _

 noncomputable def correctionsK : Finset p2m_FourCubes_MinimumCoverGcd_K := integralEisensteinCorrections.image toK







/-- Rational coordinates in the basis 1, ω. -/
abbrev MinimumRationalEisenstein := QuadraticAlgebra ℚ (-1) (-1)

instance minimumRationalEisenstein_no_root : Fact (∀ r : ℚ, r^2 ≠ -1+(-1)*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg (r+1/2)]⟩

 def fromIntegral : p2m_FourCubes_MinimumCoverGcd_E →+* MinimumRationalEisenstein where
  toFun x := ⟨(x.re : ℚ), (x.im : ℚ)⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change ((1 : ℤ) : ℚ) = 1
      simp
    · change ((0 : ℤ) : ℚ) = 0
      simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

 theorem fromIntegral_injective : Function.Injective fromIntegral := by
  intro a b h
  apply QuadraticAlgebra.ext
  · exact Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.re h)
  · exact Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.im h)

/-- The canonical embedding of the fraction field into the model with
explicit rational coefficients. -/
noncomputable def minimumRationalEmbedding : FractionRing p2m_FourCubes_MinimumCoverGcd_E →+* MinimumRationalEisenstein :=
  IsFractionRing.lift fromIntegral_injective

theorem minimumRationalEmbedding_integral (a : p2m_FourCubes_MinimumCoverGcd_E) :
    minimumRationalEmbedding (algebraMap p2m_FourCubes_MinimumCoverGcd_E (FractionRing p2m_FourCubes_MinimumCoverGcd_E) a) =
      ⟨(a.re : ℚ), (a.im : ℚ)⟩ :=
  IsFractionRing.lift_algebraMap fromIntegral_injective a

def rationalCoordinate : Bool → MinimumRationalEisenstein →ₗ[ℚ] ℚ
  | false => ⟨⟨QuadraticAlgebra.re, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | true => ⟨⟨QuadraticAlgebra.im, fun _ _ => rfl⟩, fun _ _ => rfl⟩

noncomputable def coordinatePolynomial {σ : Type*} (k : Bool)
    (f : MvPolynomial σ MinimumRationalEisenstein) : MvPolynomial σ ℚ :=
  ∑ m ∈ f.support, monomial m (rationalCoordinate k (f.coeff m))







end FourCubes.Minimum


