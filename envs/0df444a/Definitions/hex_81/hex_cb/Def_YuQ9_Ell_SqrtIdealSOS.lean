-- Prove2me | Definitions.hex_81.hex_cb.Def_YuQ9_Ell_SqrtIdealSOS
-- name    : YuQ9_Ell_SqrtIdealSOS
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T20:00:35.50483+00:00
-- url     : https://prove2.me/theorems/81cb57eb-0b1b-510d-a80f-1cf18745d76f
-- title:
--   YuQ9.Ell.SqrtIdealSOS: verbatim lift of upstream YuQ9/Ell/SqrtIdealSOS.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Ell/SqrtIdealSOS.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 49 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Mathlib
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_81.hex_e1.Def_YuQ9_E806
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Category.CommBialgCat
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Action.Equidecomp
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Submonoid.Pointwise
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.SkewMonoidAlgebra.Single
import Mathlib.AlgebraicGeometry.Morphisms.LocalClosure
import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.IsUniquelyCodimOneFace
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Abelian.NonPreadditive
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Fin2
import Mathlib.Data.Fin.Init
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PFunctor.Multivariate.M
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Sigma.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Basic
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.SuccPred.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Divisibility
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Category.Profinite.Nobeling.Successor
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.WithTop

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Ell.SqrtIdealSOS`: Soundness of the Exact 4D `P(√a, √b)` Mod-Ideal SOS Kernel Checker

Proves soundness of `YuQ9.Ell.SqrtIdealSOSEval` against real arithmetic (`ℝ`) and `YuQ9.Ell.TwoPointValid`:

1. `encode6_injective`: injectivity of `encode6` on canonical monomials (`wu, wv < 2`).
2. Soundness of ideal reduction (`reduceWu`, `reduceWv`, `reduceTerm6`) under the exact quadratic
   ideal `w_u² = d_u² - 2 s_u w_u`, `w_v² = d_v² - 2 s_v w_v`, which vanishes identically by
   `Real.sq_sqrt` for `u = √a`, `s_u = (√(a+h) + √(a-h))/2`, `d_u = (√(a+h) - √(a-h))/2`,
   `w_u = u - s_u ≥ 0` (and analogously for `b, k`).
3. Nonnegativity of all 14 `Lin6` forms and their products on `a ± h, b ± k ∈ [0, 1]` under both
   `(d_u, d_v)` and `(-d_u, -d_v)`.
4. `twoPointValid_of_sqrtIdealSOS`: `checkSqrtSOSCert cert = true → TwoPointValid (rNum / rDen) (sqrtPhi cert)`.
5. `U_Phi_le_of_sqrtU1D`: `checkSqrtU1D cert u = true → U_Phi (sqrtPhi cert) τ μ ≤ U_cert`.
6. `lorenz_one_func_of_sqrtIdealSOS`: direct 1-function Lorenz bound
   `E[(T_{r'} h - τ)_+] ≤ U_cert` for all `0 ≤ r' ≤ rNum / rDen`.
-/

namespace YuQ9.Ell

open Set
open YuQ9.Ell.PolySOSEval
open YuQ9.Ell.SqrtIdealSOSEval

/-! ## 1. Canonical `Mon6` Valuation & Injectivity of `encode6` -/

/-- Canonical predicate for `Mon6`: `deg(w_u) < 2` and `deg(w_v) < 2`. -/
def isCanon6 (m : Mon6) : Prop :=
  m.2.2.2.2.1 < 2 ∧ m.2.2.2.2.2 < 2

/-- Real evaluation of a `Mon6` monomial `s_u^su d_u^du s_v^sv d_v^dv w_u^wu w_v^wv`. -/
def evalMon6 (m : Mon6) (su du sv dv wu wv : ℝ) : ℝ :=
  su ^ m.1 * du ^ m.2.1 * sv ^ m.2.2.1 * dv ^ m.2.2.2.1 * wu ^ m.2.2.2.2.1 * wv ^ m.2.2.2.2.2

/-- Real evaluation of a sparse 6-variable polynomial. -/
def evalSparse6 (p : List (Mon6 × Int)) (su du sv dv wu wv : ℝ) : ℝ :=
  p.foldl (fun acc (m, c) => acc + (c : ℝ) * evalMon6 m su du sv dv wu wv) 0

private lemma foldl_add_shift6 {α : Type*} (l : List α) (f : α → ℝ) (init : ℝ) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f a), ih (f a)]
    ring

private lemma evalSparse6_cons (m : Mon6) (c : Int) (ts : List (Mon6 × Int))
    (su du sv dv wu wv : ℝ) :
    evalSparse6 ((m, c) :: ts) su du sv dv wu wv =
      (c : ℝ) * evalMon6 m su du sv dv wu wv + evalSparse6 ts su du sv dv wu wv := by
  unfold evalSparse6
  simp only [List.foldl_cons, zero_add]
  exact foldl_add_shift6 ts (fun t => (t.2 : ℝ) * evalMon6 t.1 su du sv dv wu wv) _

private lemma evalSparse6_append (p q : List (Mon6 × Int)) (su du sv dv wu wv : ℝ) :
    evalSparse6 (p ++ q) su du sv dv wu wv =
      evalSparse6 p su du sv dv wu wv + evalSparse6 q su du sv dv wu wv := by
  induction p with
  | nil => simp [evalSparse6]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [List.cons_append, evalSparse6_cons, ih]
    ring

private lemma encode6_parts_inj {e1 e2 a1 a2 b1 b2 : Nat}
    (ha1 : a1 < 2) (hb1 : b1 < 2) (ha2 : a2 < 2) (hb2 : b2 < 2)
    (h : 4 * e1 + 2 * a1 + b1 = 4 * e2 + 2 * a2 + b2) :
    e1 = e2 ∧ a1 = a2 ∧ b1 = b2 := by omega

/-- `encode6` is injective on canonical `Mon6` tuples (`wu < 2, wv < 2`). -/
theorem encode6_injective {m1 m2 : Mon6} (h1 : isCanon6 m1) (h2 : isCanon6 m2)
    (heq : encode6 m1 = encode6 m2) : m1 = m2 := by
  rcases m1 with ⟨su1, du1, sv1, dv1, wu1, wv1⟩
  rcases m2 with ⟨su2, du2, sv2, dv2, wu2, wv2⟩
  unfold isCanon6 at h1 h2
  unfold encode6 at heq
  dsimp only at h1 h2 heq
  obtain ⟨he4, hwu, hwv⟩ := encode6_parts_inj h1.1 h1.2 h2.1 h2.2 heq
  have h4 : (su1, du1, sv1, dv1) = (su2, du2, sv2, dv2) :=
    @encode4_injective (su1, du1, sv1, dv1) (su2, du2, sv2, dv2) he4
  rcases Prod.mk.inj h4 with ⟨hsu, h4'⟩
  rcases Prod.mk.inj h4' with ⟨hdu, h4''⟩
  rcases Prod.mk.inj h4'' with ⟨hsv, hdv⟩
  subst hsu; subst hdu; subst hsv; subst hdv; subst hwu; subst hwv; rfl

/-- Real monomial valuation indexed by `encode6` on canonical `Mon6`. -/
noncomputable def monVal6 (su du sv dv wu wv : ℝ) (k : Nat) : ℝ := by
  classical
  exact if h : ∃ m : Mon6, isCanon6 m ∧ encode6 m = k then
    evalMon6 (Classical.choose h) su du sv dv wu wv
  else 0

lemma monVal6_encode6 (su du sv dv wu wv : ℝ) {m : Mon6} (hm : isCanon6 m) :
    monVal6 su du sv dv wu wv (encode6 m) = evalMon6 m su du sv dv wu wv := by
  unfold monVal6
  have hex : ∃ m' : Mon6, isCanon6 m' ∧ encode6 m' = encode6 m := ⟨m, hm, rfl⟩
  rw [dif_pos hex]
  obtain ⟨hc, heq⟩ := Classical.choose_spec hex
  have := encode6_injective hc hm heq
  rw [this]

lemma monVal6_encode6_even (su du sv dv wu wv : ℝ) {m : Mon6} (hm : isCanon6 m)
    (heven : (m.2.1 + m.2.2.2.1) % 2 = 0) :
    monVal6 su du sv dv wu wv (encode6 m) =
      (evalMon6 m su du sv dv wu wv + evalMon6 m su (-du) sv (-dv) wu wv) / 2 := by
  rw [monVal6_encode6 su du sv dv wu wv hm]
  unfold evalMon6
  have hneg : (-du) ^ m.2.1 * (-dv) ^ m.2.2.2.1 = du ^ m.2.1 * dv ^ m.2.2.2.1 := by
    rw [neg_eq_neg_one_mul du, neg_eq_neg_one_mul dv, mul_pow, mul_pow]
    have h1 : (-1 : ℝ) ^ m.2.1 * (-1 : ℝ) ^ m.2.2.2.1 = 1 := by
      rw [← pow_add, Even.neg_one_pow (Nat.even_iff.mpr heven)]
    calc (-1 : ℝ) ^ m.2.1 * du ^ m.2.1 * ((-1 : ℝ) ^ m.2.2.2.1 * dv ^ m.2.2.2.1)
        = ((-1 : ℝ) ^ m.2.1 * (-1 : ℝ) ^ m.2.2.2.1) * (du ^ m.2.1 * dv ^ m.2.2.2.1) := by ring
      _ = du ^ m.2.1 * dv ^ m.2.2.2.1 := by rw [h1, one_mul]
  calc su ^ m.1 * du ^ m.2.1 * sv ^ m.2.2.1 * dv ^ m.2.2.2.1 * wu ^ m.2.2.2.2.1 * wv ^ m.2.2.2.2.2
      = (su ^ m.1 * sv ^ m.2.2.1 * wu ^ m.2.2.2.2.1 * wv ^ m.2.2.2.2.2 *
          (du ^ m.2.1 * dv ^ m.2.2.2.1) +
         su ^ m.1 * sv ^ m.2.2.1 * wu ^ m.2.2.2.2.1 * wv ^ m.2.2.2.2.2 *
          ((-du) ^ m.2.1 * (-dv) ^ m.2.2.2.1)) / 2 := by rw [hneg]; ring
    _ = _ := by ring

lemma evalMon6_odd_avg_zero (su du sv dv wu wv : ℝ) (m : Mon6)
    (hodd : (m.2.1 + m.2.2.2.1) % 2 ≠ 0) :
    (evalMon6 m su du sv dv wu wv + evalMon6 m su (-du) sv (-dv) wu wv) / 2 = 0 := by
  unfold evalMon6
  have hneg : (-du) ^ m.2.1 * (-dv) ^ m.2.2.2.1 = -(du ^ m.2.1 * dv ^ m.2.2.2.1) := by
    rw [neg_eq_neg_one_mul du, neg_eq_neg_one_mul dv, mul_pow, mul_pow]
    have h1 : (-1 : ℝ) ^ m.2.1 * (-1 : ℝ) ^ m.2.2.2.1 = -1 := by
      rw [← pow_add, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
    calc (-1 : ℝ) ^ m.2.1 * du ^ m.2.1 * ((-1 : ℝ) ^ m.2.2.2.1 * dv ^ m.2.2.2.1)
        = ((-1 : ℝ) ^ m.2.1 * (-1 : ℝ) ^ m.2.2.2.1) * (du ^ m.2.1 * dv ^ m.2.2.2.1) := by ring
      _ = -(du ^ m.2.1 * dv ^ m.2.2.2.1) := by rw [h1]; ring
  calc (su ^ m.1 * du ^ m.2.1 * sv ^ m.2.2.1 * dv ^ m.2.2.2.1 * wu ^ m.2.2.2.2.1 * wv ^ m.2.2.2.2.2 +
        su ^ m.1 * (-du) ^ m.2.1 * sv ^ m.2.2.1 * (-dv) ^ m.2.2.2.1 * wu ^ m.2.2.2.2.1 * wv ^ m.2.2.2.2.2) / 2
      = su ^ m.1 * sv ^ m.2.2.1 * wu ^ m.2.2.2.2.1 * wv ^ m.2.2.2.2.2 *
          (du ^ m.2.1 * dv ^ m.2.2.2.1 + (-du) ^ m.2.1 * (-dv) ^ m.2.2.2.1) / 2 := by ring
    _ = 0 := by rw [hneg]; ring

/-! ## 2. Soundness of Ideal Reduction (`reduceWu`, `reduceWv`, `reduceTerm6`) -/

private lemma reduceWu_canon (su du sv dv wu wv : Nat) (c : Int) :
    ∀ t ∈ reduceWu su du sv dv wu wv c, t.1.2.2.2.2.1 < 2 ∧ t.1.2.2.2.2.2 = wv := by
  induction wu using Nat.strong_induction_on generalizing su du c with
  | h wu ih =>
    match wu with
    | 0 =>
      intro t ht
      simp only [reduceWu, List.mem_singleton] at ht
      subst ht; exact ⟨by dsimp only; omega, rfl⟩
    | 1 =>
      intro t ht
      simp only [reduceWu, List.mem_singleton] at ht
      subst ht; exact ⟨by dsimp only; omega, rfl⟩
    | wu' + 2 =>
      intro t ht
      simp only [reduceWu, List.mem_append] at ht
      rcases ht with h1 | h2
      · exact ih wu' (by omega) su (du + 2) c t h1
      · exact ih (wu' + 1) (by omega) (su + 1) du (-2 * c) t h2

private lemma reduceWv_canon (su du sv dv wu wv : Nat) (c : Int) :
    ∀ t ∈ reduceWv su du sv dv wu wv c, t.1.2.2.2.2.1 = wu ∧ t.1.2.2.2.2.2 < 2 := by
  induction wv using Nat.strong_induction_on generalizing sv dv c with
  | h wv ih =>
    match wv with
    | 0 =>
      intro t ht
      simp only [reduceWv, List.mem_singleton] at ht
      subst ht; exact ⟨rfl, by dsimp only; omega⟩
    | 1 =>
      intro t ht
      simp only [reduceWv, List.mem_singleton] at ht
      subst ht; exact ⟨rfl, by dsimp only; omega⟩
    | wv' + 2 =>
      intro t ht
      simp only [reduceWv, List.mem_append] at ht
      rcases ht with h1 | h2
      · exact ih wv' (by omega) sv (dv + 2) c t h1
      · exact ih (wv' + 1) (by omega) (sv + 1) dv (-2 * c) t h2

lemma reduceTerm6_canon (m : Mon6) (c : Int) :
    ∀ t ∈ reduceTerm6 m c, isCanon6 t.1 := by
  unfold reduceTerm6
  have hfold : ∀ (l : List (Mon6 × Int)),
      (∀ t ∈ l, t.1.2.2.2.2.1 < 2) →
      ∀ t ∈ l.foldr (fun (m', c') acc =>
        reduceWv m'.1 m'.2.1 m'.2.2.1 m'.2.2.2.1 m'.2.2.2.2.1 m'.2.2.2.2.2 c' ++ acc) [],
      isCanon6 t.1 := by
    intro l hl
    induction l with
    | nil => intro t ht; simp at ht
    | cons p ps ih =>
      intro t ht
      simp only [List.foldr_cons, List.mem_append] at ht
      rcases ht with h1 | h2
      · obtain ⟨hwu, hwv⟩ := reduceWv_canon p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1
          p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2 t h1
        have hp : p.1.2.2.2.2.1 < 2 := hl p (List.mem_cons_self ..)
        exact ⟨by omega, hwv⟩
      · exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) t h2
  exact hfold _ (fun t ht => (reduceWu_canon _ _ _ _ _ _ _ t ht).1)

private lemma reduceWu_sound {su du sv dv wu wv : ℝ}
    (hIu : wu ^ 2 = du ^ 2 - 2 * su * wu)
    (e1 e2 e3 e4 e5 e6 : Nat) (c : Int) :
    evalSparse6 (reduceWu e1 e2 e3 e4 e5 e6 c) su du sv dv wu wv =
      (c : ℝ) * evalMon6 (e1, e2, e3, e4, e5, e6) su du sv dv wu wv := by
  induction e5 using Nat.strong_induction_on generalizing e1 e2 c with
  | h e5 ih =>
    match e5 with
    | 0 => simp [reduceWu, evalSparse6]
    | 1 => simp [reduceWu, evalSparse6]
    | e5' + 2 =>
      simp only [reduceWu, evalSparse6_append]
      rw [ih e5' (by omega) e1 (e2 + 2) c, ih (e5' + 1) (by omega) (e1 + 1) e2 (-2 * c)]
      unfold evalMon6
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, pow_succ]
      linear_combination -(c : ℝ) * su ^ e1 * du ^ e2 * sv ^ e3 * dv ^ e4 * wu ^ e5' * wv ^ e6 * hIu

private lemma reduceWv_sound {su du sv dv wu wv : ℝ}
    (hIv : wv ^ 2 = dv ^ 2 - 2 * sv * wv)
    (e1 e2 e3 e4 e5 e6 : Nat) (c : Int) :
    evalSparse6 (reduceWv e1 e2 e3 e4 e5 e6 c) su du sv dv wu wv =
      (c : ℝ) * evalMon6 (e1, e2, e3, e4, e5, e6) su du sv dv wu wv := by
  induction e6 using Nat.strong_induction_on generalizing e3 e4 c with
  | h e6 ih =>
    match e6 with
    | 0 => simp [reduceWv, evalSparse6]
    | 1 => simp [reduceWv, evalSparse6]
    | e6' + 2 =>
      simp only [reduceWv, evalSparse6_append]
      rw [ih e6' (by omega) e3 (e4 + 2) c, ih (e6' + 1) (by omega) (e3 + 1) e4 (-2 * c)]
      unfold evalMon6
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, pow_succ]
      linear_combination -(c : ℝ) * su ^ e1 * du ^ e2 * sv ^ e3 * dv ^ e4 * wu ^ e5 * wv ^ e6' * hIv

lemma reduceTerm6_sound {su du sv dv wu wv : ℝ}
    (hIu : wu ^ 2 = du ^ 2 - 2 * su * wu)
    (hIv : wv ^ 2 = dv ^ 2 - 2 * sv * wv)
    (m : Mon6) (c : Int) :
    evalSparse6 (reduceTerm6 m c) su du sv dv wu wv =
      (c : ℝ) * evalMon6 m su du sv dv wu wv := by
  unfold reduceTerm6
  have hfold : ∀ (l : List (Mon6 × Int)),
      evalSparse6 (l.foldr (fun (m', c') acc =>
        reduceWv m'.1 m'.2.1 m'.2.2.1 m'.2.2.2.1 m'.2.2.2.2.1 m'.2.2.2.2.2 c' ++ acc) [])
        su du sv dv wu wv = evalSparse6 l su du sv dv wu wv := by
    intro l
    induction l with
    | nil => simp [evalSparse6]
    | cons p ps ih =>
      rcases p with ⟨⟨e1, e2, e3, e4, e5, e6⟩, cp⟩
      simp only [List.foldr_cons, evalSparse6_append, evalSparse6_cons]
      rw [reduceWv_sound hIv, ih]
  rw [hfold, reduceWu_sound hIu]

private lemma evalSparse6_addTermSparse6 (m : Mon6) (c : Int) (p : List (Mon6 × Int))
    (su du sv dv wu wv : ℝ) :
    evalSparse6 (addTermSparse6 m c p) su du sv dv wu wv =
      (c : ℝ) * evalMon6 m su du sv dv wu wv + evalSparse6 p su du sv dv wu wv := by
  induction p with
  | nil =>
    unfold addTermSparse6
    split_ifs with h0
    · have hc0 : c = 0 := intEq_sound h0
      simp [hc0, evalSparse6]
    · simp [evalSparse6]
  | cons t ts ih =>
    rcases t with ⟨m', c'⟩
    unfold addTermSparse6
    dsimp only
    split_ifs with hm hs
    · have hmeq : m = m' := by simpa using hm
      have hseq : c + c' = 0 := intEq_sound hs
      subst hmeq
      rw [evalSparse6_cons]
      have hsum : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast hseq
      linear_combination -evalMon6 m su du sv dv wu wv * hsum
    · have hmeq : m = m' := by simpa using hm
      subst hmeq
      rw [evalSparse6_cons, evalSparse6_cons, Int.cast_add]; ring
    · rw [evalSparse6_cons, evalSparse6_cons, ih]; ring

private lemma evalSparse6_mulSparse6Mod {su du sv dv wu wv : ℝ}
    (hIu : wu ^ 2 = du ^ 2 - 2 * su * wu)
    (hIv : wv ^ 2 = dv ^ 2 - 2 * sv * wv)
    (p q : List (Mon6 × Int)) :
    evalSparse6 (mulSparse6Mod p q) su du sv dv wu wv =
      evalSparse6 p su du sv dv wu wv * evalSparse6 q su du sv dv wu wv := by
  have hadd_list : ∀ (l : List (Mon6 × Int)) (acc : List (Mon6 × Int)),
      evalSparse6 (l.foldl (fun a (mr, cr) => addTermSparse6 mr cr a) acc) su du sv dv wu wv =
        evalSparse6 acc su du sv dv wu wv + evalSparse6 l su du sv dv wu wv := by
    intro l
    induction l with
    | nil => intro acc; simp [evalSparse6]
    | cons t ts ih =>
      intro acc
      rcases t with ⟨mr, cr⟩
      rw [List.foldl_cons, ih, evalSparse6_addTermSparse6, evalSparse6_cons]; ring
  have hinner : ∀ (m1 : Mon6) (c1 : Int) (qs acc : List (Mon6 × Int)),
      evalSparse6 (qs.foldl (fun acc2 (m2, c2) =>
        (reduceTerm6 (mulMon6Raw m1 m2) (c1 * c2)).foldl
          (fun acc3 (mr, cr) => addTermSparse6 mr cr acc3) acc2) acc) su du sv dv wu wv =
        evalSparse6 acc su du sv dv wu wv +
        (c1 : ℝ) * evalMon6 m1 su du sv dv wu wv * evalSparse6 qs su du sv dv wu wv := by
    intro m1 c1 qs
    induction qs with
    | nil => intro acc; simp [evalSparse6]
    | cons t ts ih =>
      intro acc
      rcases t with ⟨m2, c2⟩
      rw [List.foldl_cons]; dsimp only
      rw [ih, hadd_list, reduceTerm6_sound hIu hIv, evalSparse6_cons]
      have hmul : evalMon6 (mulMon6Raw m1 m2) su du sv dv wu wv =
          evalMon6 m1 su du sv dv wu wv * evalMon6 m2 su du sv dv wu wv := by
        unfold evalMon6 mulMon6Raw; simp only [pow_add]; ring
      rw [hmul, Int.cast_mul]; ring
  have houter : ∀ (ps acc : List (Mon6 × Int)),
      evalSparse6 (ps.foldl (fun acc1 (m1, c1) =>
        q.foldl (fun acc2 (m2, c2) =>
          (reduceTerm6 (mulMon6Raw m1 m2) (c1 * c2)).foldl
            (fun acc3 (mr, cr) => addTermSparse6 mr cr acc3) acc2) acc1) acc) su du sv dv wu wv =
        evalSparse6 acc su du sv dv wu wv +
        evalSparse6 ps su du sv dv wu wv * evalSparse6 q su du sv dv wu wv := by
    intro ps
    induction ps with
    | nil => intro acc; simp [evalSparse6]
    | cons t ts ih =>
      intro acc
      rcases t with ⟨m1, c1⟩
      rw [List.foldl_cons]; dsimp only
      rw [ih, hinner, evalSparse6_cons]; ring
  unfold mulSparse6Mod
  rw [houter p [], show evalSparse6 [] su du sv dv wu wv = 0 from rfl, zero_add]

/-! ## 3. Geometric Identities & Nonnegativity of All 14 `Lin6` Forms -/

/-- Real evaluation of each `Lin6` linear form. -/
def evalLin6 (l : Lin6) (su du sv dv wu wv : ℝ) : ℝ :=
  match l with
  | .up   => su + du
  | .omuP => 1 - su - du
  | .um   => su - du
  | .omuM => 1 - su + du
  | .vp   => sv + dv
  | .omvP => 1 - sv - dv
  | .vm   => sv - dv
  | .omvM => 1 - sv + dv
  | .wu   => wu
  | .wv   => wv
  | .u    => su + wu
  | .omu  => 1 - su - wu
  | .v    => sv + wv
  | .omv  => 1 - sv - wv

private lemma evalSparse6_lin6Terms (l : Lin6) (su du sv dv wu wv : ℝ) :
    evalSparse6 (lin6Terms l) su du sv dv wu wv = evalLin6 l su du sv dv wu wv := by
  cases l <;> simp [lin6Terms, evalLin6, evalSparse6, evalMon6] <;> ring

lemma evalSparse6_expandLin6Prod {su du sv dv wu wv : ℝ}
    (hIu : wu ^ 2 = du ^ 2 - 2 * su * wu)
    (hIv : wv ^ 2 = dv ^ 2 - 2 * sv * wv)
    (ls : List Lin6) :
    evalSparse6 (expandLin6Prod ls) su du sv dv wu wv =
      (ls.map (fun l => evalLin6 l su du sv dv wu wv)).prod := by
  induction ls with
  | nil => simp [expandLin6Prod, evalSparse6, evalMon6]
  | cons l ls ih =>
    simp only [expandLin6Prod, List.map_cons, List.prod_cons]
    rw [evalSparse6_mulSparse6Mod hIu hIv, evalSparse6_lin6Terms, ih]

/-- Geometric coordinate identities for `u_p = √(a+h), u_m = √(a-h), u = √a` on `[0, 1]`. -/
private lemma sqrt_coord_identities {a h : ℝ}
    (hahp : a + h ∈ Icc (0 : ℝ) 1) (hahm : a - h ∈ Icc (0 : ℝ) 1) :
    let up := Real.sqrt (a + h)
    let um := Real.sqrt (a - h)
    let u := Real.sqrt a
    let su := (up + um) / 2
    let du := (up - um) / 2
    let wu := u - su
    0 ≤ up ∧ up ≤ 1 ∧ 0 ≤ um ∧ um ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧
    0 ≤ wu ∧ u ^ 2 = su ^ 2 + du ^ 2 ∧ wu ^ 2 = du ^ 2 - 2 * su * wu := by
  have ha0 : 0 ≤ a := by linarith [hahp.1, hahm.1]
  have ha1 : a ≤ 1 := by linarith [hahp.2, hahm.2]
  have hup0 : 0 ≤ Real.sqrt (a + h) := Real.sqrt_nonneg _
  have hup1 : Real.sqrt (a + h) ≤ 1 := Real.sqrt_le_one.mpr hahp.2
  have hum0 : 0 ≤ Real.sqrt (a - h) := Real.sqrt_nonneg _
  have hum1 : Real.sqrt (a - h) ≤ 1 := Real.sqrt_le_one.mpr hahm.2
  have hu0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hu1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha1
  have hsq_p : Real.sqrt (a + h) ^ 2 = a + h := Real.sq_sqrt hahp.1
  have hsq_m : Real.sqrt (a - h) ^ 2 = a - h := Real.sq_sqrt hahm.1
  have hsq_u : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
  have hpyth : Real.sqrt a ^ 2 =
      ((Real.sqrt (a + h) + Real.sqrt (a - h)) / 2) ^ 2 +
      ((Real.sqrt (a + h) - Real.sqrt (a - h)) / 2) ^ 2 := by
    nlinarith [hsq_p, hsq_m, hsq_u]
  have hwu0 : 0 ≤ Real.sqrt a - (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2 := by
    have hsu0 : 0 ≤ (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2 := by linarith
    have hsq_le : ((Real.sqrt (a + h) + Real.sqrt (a - h)) / 2) ^ 2 ≤ Real.sqrt a ^ 2 := by
      nlinarith [hpyth, sq_nonneg ((Real.sqrt (a + h) - Real.sqrt (a - h)) / 2)]
    nlinarith
  have hideal : (Real.sqrt a - (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2) ^ 2 =
      ((Real.sqrt (a + h) - Real.sqrt (a - h)) / 2) ^ 2 -
      2 * ((Real.sqrt (a + h) + Real.sqrt (a - h)) / 2) *
        (Real.sqrt a - (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2) := by
    linear_combination hpyth
  exact ⟨hup0, hup1, hum0, hum1, hu0, hu1, hwu0, hpyth, hideal⟩

private lemma evalLin6_nonneg (l : Lin6) {a b h k : ℝ}
    (hahp : a + h ∈ Icc (0 : ℝ) 1) (hahm : a - h ∈ Icc (0 : ℝ) 1)
    (hbkp : b + k ∈ Icc (0 : ℝ) 1) (hbkm : b - k ∈ Icc (0 : ℝ) 1) :
    let su := (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2
    let du := (Real.sqrt (a + h) - Real.sqrt (a - h)) / 2
    let wu := Real.sqrt a - su
    let sv := (Real.sqrt (b + k) + Real.sqrt (b - k)) / 2
    let dv := (Real.sqrt (b + k) - Real.sqrt (b - k)) / 2
    let wv := Real.sqrt b - sv
    0 ≤ evalLin6 l su du sv dv wu wv := by
  obtain ⟨hup0, hup1, hum0, hum1, hu0, hu1, hwu0, _, _⟩ := sqrt_coord_identities hahp hahm
  obtain ⟨hvp0, hvp1, hvm0, hvm1, hv0, hv1, hwv0, _, _⟩ := sqrt_coord_identities hbkp hbkm
  cases l <;> dsimp only [evalLin6] <;> linarith

lemma evalSparse6_expandLin6Prod_nonneg (ls : List Lin6) {a b h k : ℝ}
    (hahp : a + h ∈ Icc (0 : ℝ) 1) (hahm : a - h ∈ Icc (0 : ℝ) 1)
    (hbkp : b + k ∈ Icc (0 : ℝ) 1) (hbkm : b - k ∈ Icc (0 : ℝ) 1) :
    let su := (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2
    let du := (Real.sqrt (a + h) - Real.sqrt (a - h)) / 2
    let wu := Real.sqrt a - su
    let sv := (Real.sqrt (b + k) + Real.sqrt (b - k)) / 2
    let dv := (Real.sqrt (b + k) - Real.sqrt (b - k)) / 2
    let wv := Real.sqrt b - sv
    0 ≤ evalSparse6 (expandLin6Prod ls) su du sv dv wu wv := by
  obtain ⟨_, _, _, _, _, _, _, _, hIu⟩ := sqrt_coord_identities hahp hahm
  obtain ⟨_, _, _, _, _, _, _, _, hIv⟩ := sqrt_coord_identities hbkp hbkm
  dsimp only
  rw [evalSparse6_expandLin6Prod hIu hIv]
  refine List.prod_nonneg ?_
  intro x hx
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
  exact evalLin6_nonneg l hahp hahm hbkp hbkm

/-! ## 4. Soundness of `addSqrtLhsDelta` -/

/-- Real evaluation of `P(√a, √b) = (1 / pDen) * P_xy(√a, √b)`. -/
noncomputable def evalSqrtAB (pTerms : List (Nat × Nat × Int)) (pDen : Nat) (a b : ℝ) : ℝ :=
  evalPolyXY pTerms (Real.sqrt a) (Real.sqrt b) / (pDen : ℝ)

/-- Certified 2-point subsolution `Φ(a, b) = max(P(√a, √b), max(0, a + b - 1))`. -/
noncomputable def sqrtPhi (cert : SqrtSOSCert) (a b : ℝ) : ℝ :=
  max (evalSqrtAB cert.pTerms cert.pDen a b) (max 0 (a + b - 1))

private lemma evalCornerSqrt_eq (pTerms : List (Nat × Nat × Int)) (cu cv : Int) :
    (evalCornerSqrt pTerms cu cv : ℝ) = evalPolyXY pTerms (cu : ℝ) (cv : ℝ) := by
  have hgen : ∀ (l : List (Nat × Nat × Int)) (acc : Int),
      ((l.foldl (fun (a : Int) (i, j, c) => withInt (a + c * intPow cu i * intPow cv j) id) acc : Int) : ℝ) =
      l.foldl (fun a (i, j, c) => a + (c : ℝ) * (cu : ℝ) ^ i * (cv : ℝ) ^ j) (acc : ℝ) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons t ts ih =>
      intro acc
      rcases t with ⟨i, j, c⟩
      rw [List.foldl_cons, List.foldl_cons]
      dsimp only
      rw [withInt_eq, id, ih]
      simp [intPow_cast]
  simpa [evalCornerSqrt, evalPolyXY] using hgen pTerms 0

private lemma evalPolyXY_bounded_01 (pTerms : List (Nat × Nat × Int)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |evalPolyXY pTerms u v| ≤ M := by
  have hgen : ∀ (l : List (Nat × Nat × Int)) (init : ℝ),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        |l.foldl (fun acc (i, j, c) => acc + (c : ℝ) * u ^ i * v ^ j) init| ≤ M := by
    intro l
    induction l with
    | nil => intro init; exact ⟨|init|, abs_nonneg _, fun _ _ _ _ => le_rfl⟩
    | cons t ts ih =>
      intro init
      rcases t with ⟨i, j, c⟩
      obtain ⟨M0, hM0, hts⟩ := ih 0
      refine ⟨|init| + |(c : ℝ)| + M0, by positivity, fun u hu v hv => ?_⟩
      simp only [List.foldl_cons]
      rw [foldl_add_shift6 ts (fun (p : Nat × Nat × Int) => (p.2.2 : ℝ) * u ^ p.1 * v ^ p.2.1)]
      have hterm : |(c : ℝ) * u ^ i * v ^ j| ≤ |(c : ℝ)| := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hu.1, abs_of_nonneg hv.1]
        have hui : u ^ i ≤ 1 := pow_le_one₀ hu.1 hu.2
        have hvj : v ^ j ≤ 1 := pow_le_one₀ hv.1 hv.2
        have huv : u ^ i * v ^ j ≤ 1 := mul_le_one₀ hui (pow_nonneg hv.1 j) hvj
        calc |(c : ℝ)| * u ^ i * v ^ j = |(c : ℝ)| * (u ^ i * v ^ j) := by ring
          _ ≤ |(c : ℝ)| * 1 := mul_le_mul_of_nonneg_left huv (abs_nonneg _)
          _ = |(c : ℝ)| := mul_one _
      have hts0 := hts u hu v hv
      calc |init + (c : ℝ) * u ^ i * v ^ j +
              ts.foldl (fun acc (p : Nat × Nat × Int) => acc + (p.2.2 : ℝ) * u ^ p.1 * v ^ p.2.1) 0|
          ≤ |init + (c : ℝ) * u ^ i * v ^ j| +
            |ts.foldl (fun acc (p : Nat × Nat × Int) => acc + (p.2.2 : ℝ) * u ^ p.1 * v ^ p.2.1) 0| :=
              abs_add_le _ _
        _ ≤ |init| + |(c : ℝ) * u ^ i * v ^ j| + M0 :=
              add_le_add (abs_add_le _ _) hts0
        _ ≤ |init| + |(c : ℝ)| + M0 := by linarith
  exact hgen pTerms 0

private lemma addSqrtPosQ_sound {d : Nat} (rNum rDen c_scaled : Int) (i j p q : Nat)
    (su du sv dv wu wv : ℝ) (st : IntTree d × Bool)
    (hok : (addSqrtPosQ rNum rDen c_scaled i j p q st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1 (addSqrtPosQ rNum rDen c_scaled i j p q st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 +
      (c_scaled : ℝ) * ∑ q' ∈ Finset.range (q + 1),
        if p % 2 = 0 ∧ q' % 2 = 0 then
          (rDen : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j q' : ℝ) *
            su ^ (i - p) * du ^ p * sv ^ (j - q') * dv ^ q'
        else if p % 2 = 1 ∧ q' % 2 = 1 then
          (rNum : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j q' : ℝ) *
            su ^ (i - p) * du ^ p * sv ^ (j - q') * dv ^ q'
        else 0 := by
  induction q with
  | zero =>
    unfold addSqrtPosQ at hok ⊢
    simp only [zero_add, Finset.sum_range_one]
    by_cases hcond : Nat.beq (Nat.mod p 2) 0 = true
    · rw [if_pos hcond] at hok ⊢
      have hpe : p % 2 = 0 := (beq_eq_true_iff _ _).mp hcond
      obtain ⟨hst, hev⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ st hok
      refine ⟨hst, ?_⟩
      rw [hev, monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega), if_pos ⟨hpe, trivial⟩]
      unfold evalMon6
      simp only [Int.cast_mul, chooseNat_eq_choose, Nat.choose_zero_right, Nat.cast_one,
        Nat.sub_zero, pow_zero, mul_one]
      change evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 +
          (c_scaled : ℝ) * (rDen : ℝ) * ((Nat.choose i p : ℤ) : ℝ) * (su ^ (i - p) * du ^ p * sv ^ j) = _
      push_cast; ring
    · rw [if_neg hcond] at hok ⊢
      have hodd : p % 2 ≠ 0 := fun h => hcond ((beq_eq_true_iff _ _).mpr h)
      refine ⟨hok, ?_⟩
      rw [if_neg (by omega), if_neg (by omega)]; ring
  | succ q ih =>
    set st1 := addSqrtPosQ rNum rDen c_scaled i j p q st
    have hstep : st1.2 = true ∧
        evalTree (monVal6 su du sv dv wu wv) 0 1 (addSqrtPosQ rNum rDen c_scaled i j p (q + 1) st).1 =
        evalTree (monVal6 su du sv dv wu wv) 0 1 st1.1 +
        (c_scaled : ℝ) * (
          if p % 2 = 0 ∧ (q + 1) % 2 = 0 then
            (rDen : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j (q + 1) : ℝ) *
              su ^ (i - p) * du ^ p * sv ^ (j - (q + 1)) * dv ^ (q + 1)
          else if p % 2 = 1 ∧ (q + 1) % 2 = 1 then
            (rNum : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j (q + 1) : ℝ) *
              su ^ (i - p) * du ^ p * sv ^ (j - (q + 1)) * dv ^ (q + 1)
          else 0) := by
      unfold addSqrtPosQ at hok ⊢
      dsimp only at hok ⊢
      set pOdd := Nat.beq (Nat.mod p 2) 1
      set qOdd := Nat.beq (Nat.mod (q + 1) 2) 1
      by_cases hev : Bool.and (!pOdd) (!qOdd) = true
      · rw [if_pos hev] at hok ⊢
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hev
        have hp0 : p % 2 = 0 := by
          have h1' : Nat.beq (Nat.mod p 2) 1 = false := by cases h : pOdd <;> simp_all [pOdd]
          have := (beq_eq_false_iff _ _).mp h1'; change p % 2 ≠ 1 at this; omega
        have hq0 : (q + 1) % 2 = 0 := by
          have h2' : Nat.beq (Nat.mod (q + 1) 2) 1 = false := by cases h : qOdd <;> simp_all [qOdd]
          have := (beq_eq_false_iff _ _).mp h2'; change (q + 1) % 2 ≠ 1 at this; omega
        obtain ⟨hst1, hev1⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ st1 hok
        refine ⟨hst1, ?_⟩
        rw [hev1, monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega), if_pos ⟨hp0, hq0⟩]
        unfold evalMon6
        simp only [Int.cast_mul, chooseNat_eq_choose, pow_zero, mul_one]
        change evalTree (monVal6 su du sv dv wu wv) 0 1 st1.1 +
            (c_scaled : ℝ) * (rDen : ℝ) * (((Nat.choose i p * Nat.choose j (q + 1) : ℕ) : ℤ) : ℝ) *
              (su ^ (i - p) * du ^ p * sv ^ (j - (q + 1)) * dv ^ (q + 1)) = _
        push_cast; ring
      · rw [if_neg hev] at hok ⊢
        by_cases hodd : Bool.and pOdd qOdd = true
        · rw [if_pos hodd] at hok ⊢
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hodd
          have hp1 : p % 2 = 1 := (beq_eq_true_iff _ _).mp h1
          have hq1 : (q + 1) % 2 = 1 := (beq_eq_true_iff _ _).mp h2
          obtain ⟨hst1, hev1⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ st1 hok
          refine ⟨hst1, ?_⟩
          rw [hev1, monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega),
            if_neg (by omega), if_pos ⟨hp1, hq1⟩]
          unfold evalMon6
          simp only [Int.cast_mul, chooseNat_eq_choose, pow_zero, mul_one]
          change evalTree (monVal6 su du sv dv wu wv) 0 1 st1.1 +
              (c_scaled : ℝ) * (rNum : ℝ) * (((Nat.choose i p * Nat.choose j (q + 1) : ℕ) : ℤ) : ℝ) *
                (su ^ (i - p) * du ^ p * sv ^ (j - (q + 1)) * dv ^ (q + 1)) = _
          push_cast; ring
        · rw [if_neg hodd] at hok ⊢
          refine ⟨hok, ?_⟩
          have hn1 : ¬ (p % 2 = 0 ∧ (q + 1) % 2 = 0) := by
            rintro ⟨h1, h2⟩; apply hev
            have hp_f : pOdd = false := (beq_eq_false_iff (Nat.mod p 2) 1).mpr (by change p % 2 ≠ 1; omega)
            have hq_f : qOdd = false := (beq_eq_false_iff (Nat.mod (q + 1) 2) 1).mpr (by change (q + 1) % 2 ≠ 1; omega)
            rw [hp_f, hq_f]; rfl
          have hn2 : ¬ (p % 2 = 1 ∧ (q + 1) % 2 = 1) := by
            rintro ⟨h1, h2⟩; apply hodd
            have hp_t : pOdd = true := (beq_eq_true_iff (Nat.mod p 2) 1).mpr h1
            have hq_t : qOdd = true := (beq_eq_true_iff (Nat.mod (q + 1) 2) 1).mpr h2
            rw [hp_t, hq_t]; rfl
          rw [if_neg hn1, if_neg hn2]; ring
    obtain ⟨hst, hprev⟩ := ih hstep.1
    refine ⟨hst, ?_⟩
    rw [hstep.2, hprev]
    rw [Finset.sum_range_succ (n := q + 1)]
    ring

private lemma addSqrtPosP_sound {d : Nat} (rNum rDen c_scaled : Int) (i j p : Nat)
    (su du sv dv wu wv : ℝ) (st : IntTree d × Bool)
    (hok : (addSqrtPosP rNum rDen c_scaled i j p st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1 (addSqrtPosP rNum rDen c_scaled i j p st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 +
      (c_scaled : ℝ) * ∑ p' ∈ Finset.range (p + 1), ∑ q' ∈ Finset.range (j + 1),
        if p' % 2 = 0 ∧ q' % 2 = 0 then
          (rDen : ℝ) * (Nat.choose i p' : ℝ) * (Nat.choose j q' : ℝ) *
            su ^ (i - p') * du ^ p' * sv ^ (j - q') * dv ^ q'
        else if p' % 2 = 1 ∧ q' % 2 = 1 then
          (rNum : ℝ) * (Nat.choose i p' : ℝ) * (Nat.choose j q' : ℝ) *
            su ^ (i - p') * du ^ p' * sv ^ (j - q') * dv ^ q'
        else 0 := by
  induction p with
  | zero =>
    simpa [addSqrtPosP, Finset.sum_range_one] using
      addSqrtPosQ_sound rNum rDen c_scaled i j 0 j su du sv dv wu wv st hok
  | succ p ih =>
    unfold addSqrtPosP at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hst1, hq⟩ := addSqrtPosQ_sound rNum rDen c_scaled i j (p + 1) j su du sv dv wu wv _ hok
    obtain ⟨hst, hp⟩ := ih hst1
    refine ⟨hst, ?_⟩
    rw [hq, hp]
    rw [Finset.sum_range_succ (n := p + 1)]
    ring

private lemma monomial_sqrtPos_binomial (rNum rDen : ℝ) (i j : Nat) (su du sv dv : ℝ) :
    ((rDen + rNum) / 4) * ((su + du) ^ i * (sv + dv) ^ j + (su - du) ^ i * (sv - dv) ^ j) +
    ((rDen - rNum) / 4) * ((su + du) ^ i * (sv - dv) ^ j + (su - du) ^ i * (sv + dv) ^ j) =
    ∑ p' ∈ Finset.range (i + 1), ∑ q' ∈ Finset.range (j + 1),
      if p' % 2 = 0 ∧ q' % 2 = 0 then
        rDen * (Nat.choose i p' : ℝ) * (Nat.choose j q' : ℝ) *
          su ^ (i - p') * du ^ p' * sv ^ (j - q') * dv ^ q'
      else if p' % 2 = 1 ∧ q' % 2 = 1 then
        rNum * (Nat.choose i p' : ℝ) * (Nat.choose j q' : ℝ) *
          su ^ (i - p') * du ^ p' * sv ^ (j - q') * dv ^ q'
      else 0 := by
  have h1 : (su + du) ^ i = ∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ) * su ^ (i - p) * du ^ p := by
    rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun p _ => by ring
  have h2 : (su - du) ^ i = ∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ) * su ^ (i - p) * (-du) ^ p := by
    rw [sub_eq_add_neg, add_comm, add_pow]; refine Finset.sum_congr rfl fun p _ => by ring
  have h3 : (sv + dv) ^ j = ∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ) * sv ^ (j - q) * dv ^ q := by
    rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun q _ => by ring
  have h4 : (sv - dv) ^ j = ∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ) * sv ^ (j - q) * (-dv) ^ q := by
    rw [sub_eq_add_neg, add_comm, add_pow]; refine Finset.sum_congr rfl fun q _ => by ring
  have hprod : ∀ (A B : ℝ),
      (∑ p ∈ Finset.range (i + 1), (Nat.choose i p : ℝ) * su ^ (i - p) * A ^ p) *
      (∑ q ∈ Finset.range (j + 1), (Nat.choose j q : ℝ) * sv ^ (j - q) * B ^ q) =
      ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) * su ^ (i - p) * sv ^ (j - q) * A ^ p * B ^ q := by
    intro A B
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [h1, h2, h3, h4, hprod du dv, hprod (-du) (-dv), hprod du (-dv), hprod (-du) dv]
  simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hneg_du : (-du) ^ p = (-1 : ℝ) ^ p * du ^ p := by rw [neg_eq_neg_one_mul, mul_pow]
  have hneg_dv : (-dv) ^ q = (-1 : ℝ) ^ q * dv ^ q := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hneg_du, hneg_dv]
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;> rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · have hsp : (-1 : ℝ) ^ p = 1 := Even.neg_one_pow (Nat.even_iff.mpr hp)
    have hsq : (-1 : ℝ) ^ q = 1 := Even.neg_one_pow (Nat.even_iff.mpr hq)
    rw [hsp, hsq, if_pos ⟨hp, hq⟩]; ring
  · have hsp : (-1 : ℝ) ^ p = 1 := Even.neg_one_pow (Nat.even_iff.mpr hp)
    have hsq : (-1 : ℝ) ^ q = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hq)
    rw [hsp, hsq, if_neg (by omega), if_neg (by omega)]; ring
  · have hsp : (-1 : ℝ) ^ p = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hp)
    have hsq : (-1 : ℝ) ^ q = 1 := Even.neg_one_pow (Nat.even_iff.mpr hq)
    rw [hsp, hsq, if_neg (by omega), if_neg (by omega)]; ring
  · have hsp : (-1 : ℝ) ^ p = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hp)
    have hsq : (-1 : ℝ) ^ q = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hq)
    rw [hsp, hsq, if_neg (by omega), if_pos ⟨hp, hq⟩]; ring

private lemma addSqrtNegLeaf_sound {d : Nat} (w : Int) (esu edu esv edv eu ev : Nat)
    (heu : eu < 2) (hev : ev < 2) (su du sv dv wu wv : ℝ) (st : IntTree d × Bool)
    (hok : (addSqrtNegLeaf w esu edu esv edv eu ev st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1 (addSqrtNegLeaf w esu edu esv edv eu ev st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 +
      (w : ℝ) * su ^ esu * du ^ edu * sv ^ esv * dv ^ edv * (su + wu) ^ eu * (sv + wv) ^ ev := by
  have heu' : eu = 0 ∨ eu = 1 := by omega
  have hev' : ev = 0 ∨ ev = 1 := by omega
  rcases heu' with rfl | rfl <;> rcases hev' with rfl | rfl
  · simp only [addSqrtNegLeaf] at hok ⊢
    obtain ⟨hst, h1⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ st hok
    refine ⟨hst, ?_⟩
    rw [h1, monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega)]
    unfold evalMon6; simp only [pow_zero, mul_one]; ring
  · simp only [addSqrtNegLeaf] at hok ⊢
    obtain ⟨hst1, h2⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ _ hok
    obtain ⟨hst, h1⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ st hst1
    refine ⟨hst, ?_⟩
    rw [h2, h1, monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega),
      monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega)]
    unfold evalMon6; simp only [pow_zero, pow_succ, mul_one]; ring
  · simp only [addSqrtNegLeaf] at hok ⊢
    obtain ⟨hst1, h2⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ _ hok
    obtain ⟨hst, h1⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ st hst1
    refine ⟨hst, ?_⟩
    rw [h2, h1, monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega),
      monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega)]
    unfold evalMon6; simp only [pow_zero, pow_succ, mul_one]; ring
  · simp only [addSqrtNegLeaf] at hok ⊢
    obtain ⟨hst3, h4⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ _ hok
    obtain ⟨hst2, h3⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ _ hst3
    obtain ⟨hst1, h2⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ _ hst2
    obtain ⟨hst, h1⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ st hst1
    refine ⟨hst, ?_⟩
    rw [h4, h3, h2, h1,
      monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega),
      monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega),
      monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega),
      monVal6_encode6 su du sv dv wu wv (by unfold isCanon6; dsimp only; omega)]
    unfold evalMon6; simp only [pow_zero, pow_succ, mul_one]; ring

private lemma addSqrtNegKv_sound {d : Nat} (ncr : Int) (nu nv eu ev ku kv : Nat)
    (heu : eu < 2) (hev : ev < 2) (su du sv dv wu wv : ℝ) (st : IntTree d × Bool)
    (hok : (addSqrtNegKv ncr nu nv eu ev ku kv st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1 (addSqrtNegKv ncr nu nv eu ev ku kv st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 +
      (ncr : ℝ) * (Nat.choose nu ku : ℝ) * su ^ (2 * (nu - ku)) * du ^ (2 * ku) *
        (su + wu) ^ eu * (sv + wv) ^ ev *
        ∑ kv' ∈ Finset.range (kv + 1),
          (Nat.choose nv kv' : ℝ) * sv ^ (2 * (nv - kv')) * dv ^ (2 * kv') := by
  induction kv with
  | zero =>
    unfold addSqrtNegKv at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hst, hleaf⟩ := addSqrtNegLeaf_sound _ _ _ _ _ eu ev heu hev su du sv dv wu wv st hok
    refine ⟨hst, ?_⟩
    rw [hleaf]
    simp only [zero_add, Finset.sum_range_one, Int.cast_mul, chooseNat_eq_choose,
      Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, mul_zero, pow_zero, mul_one]
    change evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 +
        (ncr : ℝ) * ((Nat.choose nu ku : ℤ) : ℝ) * su ^ (2 * (nu - ku)) * du ^ (2 * ku) *
          sv ^ (2 * nv) * (su + wu) ^ eu * (sv + wv) ^ ev = _
    push_cast; ring
  | succ kv ih =>
    unfold addSqrtNegKv at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hst1, hleaf⟩ := addSqrtNegLeaf_sound _ _ _ _ _ eu ev heu hev su du sv dv wu wv _ hok
    obtain ⟨hst, hprev⟩ := ih hst1
    refine ⟨hst, ?_⟩
    rw [hleaf, hprev]
    rw [Finset.sum_range_succ (n := kv + 1)]
    simp only [Int.cast_mul, chooseNat_eq_choose]
    change evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 +
        (ncr : ℝ) * (Nat.choose nu ku : ℝ) * su ^ (2 * (nu - ku)) * du ^ (2 * ku) *
          (su + wu) ^ eu * (sv + wv) ^ ev *
          (∑ x ∈ Finset.range (kv + 1), (Nat.choose nv x : ℝ) * sv ^ (2 * (nv - x)) * dv ^ (2 * x)) +
        (ncr : ℝ) * (((Nat.choose nu ku * Nat.choose nv (kv + 1) : ℕ) : ℤ) : ℝ) *
          su ^ (2 * (nu - ku)) * du ^ (2 * ku) * sv ^ (2 * (nv - (kv + 1))) * dv ^ (2 * (kv + 1)) *
          (su + wu) ^ eu * (sv + wv) ^ ev = _
    push_cast; ring

private lemma addSqrtNegKu_sound {d : Nat} (ncr : Int) (nu nv eu ev ku : Nat)
    (heu : eu < 2) (hev : ev < 2) (su du sv dv wu wv : ℝ) (st : IntTree d × Bool)
    (hok : (addSqrtNegKu ncr nu nv eu ev ku st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1 (addSqrtNegKu ncr nu nv eu ev ku st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 +
      (ncr : ℝ) * (su + wu) ^ eu * (sv + wv) ^ ev *
        (∑ ku' ∈ Finset.range (ku + 1),
          (Nat.choose nu ku' : ℝ) * su ^ (2 * (nu - ku')) * du ^ (2 * ku')) *
        (∑ kv' ∈ Finset.range (nv + 1),
          (Nat.choose nv kv' : ℝ) * sv ^ (2 * (nv - kv')) * dv ^ (2 * kv')) := by
  induction ku with
  | zero =>
    obtain ⟨hst, hkv⟩ := addSqrtNegKv_sound ncr nu nv eu ev 0 nv heu hev su du sv dv wu wv st hok
    refine ⟨hst, ?_⟩
    rw [show addSqrtNegKu ncr nu nv eu ev 0 st = addSqrtNegKv ncr nu nv eu ev 0 nv st from rfl, hkv]
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, mul_zero]; ring
  | succ ku ih =>
    unfold addSqrtNegKu at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hst1, hkv⟩ := addSqrtNegKv_sound ncr nu nv eu ev (ku + 1) nv heu hev su du sv dv wu wv _ hok
    obtain ⟨hst, hprev⟩ := ih hst1
    refine ⟨hst, ?_⟩
    rw [hkv, hprev]
    rw [Finset.sum_range_succ (n := ku + 1)]
    ring

private lemma addSqrtNegKu_full {d : Nat} (ncr : Int) (i j : Nat)
    {su du sv dv wu wv u v : ℝ}
    (hu_eq : u = su + wu) (hv_eq : v = sv + wv)
    (hu_sq : u ^ 2 = su ^ 2 + du ^ 2) (hv_sq : v ^ 2 = sv ^ 2 + dv ^ 2)
    (st : IntTree d × Bool)
    (hok : (addSqrtNegKu ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2) st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1
        (addSqrtNegKu ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2) st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 + (ncr : ℝ) * u ^ i * v ^ j := by
  obtain ⟨hst, hev⟩ := addSqrtNegKu_sound ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2)
    (Nat.mod_lt i (by omega)) (Nat.mod_lt j (by omega)) su du sv dv wu wv st hok
  refine ⟨hst, ?_⟩
  rw [hev]
  have hbu : (∑ ku' ∈ Finset.range (i / 2 + 1),
      (Nat.choose (i / 2) ku' : ℝ) * su ^ (2 * (i / 2 - ku')) * du ^ (2 * ku')) =
      (su ^ 2 + du ^ 2) ^ (i / 2) := by
    rw [add_comm (su ^ 2) (du ^ 2), add_pow]
    refine Finset.sum_congr rfl fun ku' _ => ?_
    rw [pow_mul, pow_mul]; ring
  have hbv : (∑ kv' ∈ Finset.range (j / 2 + 1),
      (Nat.choose (j / 2) kv' : ℝ) * sv ^ (2 * (j / 2 - kv')) * dv ^ (2 * kv')) =
      (sv ^ 2 + dv ^ 2) ^ (j / 2) := by
    rw [add_comm (sv ^ 2) (dv ^ 2), add_pow]
    refine Finset.sum_congr rfl fun kv' _ => ?_
    rw [pow_mul, pow_mul]; ring
  rw [hbu, hbv, ← hu_sq, ← hv_sq, ← hu_eq, ← hv_eq]
  have hui : u ^ i = (u ^ 2) ^ (i / 2) * u ^ (i % 2) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hvj : v ^ j = (v ^ 2) ^ (j / 2) * v ^ (j % 2) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hui, hvj]; ring

private lemma addSqrtLhsDelta_sound {d : Nat} (rNum : Int) (rDen lhsScale : Nat)
    (pTerms : List (Nat × Nat × Int))
    {su du sv dv wu wv u v : ℝ}
    (hu_eq : u = su + wu) (hv_eq : v = sv + wv)
    (hu_sq : u ^ 2 = su ^ 2 + du ^ 2) (hv_sq : v ^ 2 = sv ^ 2 + dv ^ 2)
    (st : IntTree d × Bool)
    (hok : (addSqrtLhsDelta rNum rDen lhsScale pTerms st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1 (addSqrtLhsDelta rNum rDen lhsScale pTerms st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 +
      (lhsScale : ℝ) * (
        (((rDen : ℝ) + (rNum : ℝ)) / 4) *
          (evalPolyXY pTerms (su + du) (sv + dv) + evalPolyXY pTerms (su - du) (sv - dv)) +
        (((rDen : ℝ) - (rNum : ℝ)) / 4) *
          (evalPolyXY pTerms (su + du) (sv - dv) + evalPolyXY pTerms (su - du) (sv + dv)) -
        (rDen : ℝ) * evalPolyXY pTerms u v) := by
  unfold addSqrtLhsDelta at hok ⊢
  dsimp only at hok ⊢
  have hgen : ∀ (l : List (Nat × Nat × Int)) (st0 : IntTree d × Bool),
      (l.foldl (fun acc (i, j, c) =>
        withInt (Int.ofNat lhsScale * c) fun cs =>
          let st1 := addSqrtPosP rNum (Int.ofNat rDen) cs i j i acc
          withInt (-(cs * Int.ofNat rDen)) fun ncr =>
            addSqrtNegKu ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2) st1) st0).2 = true →
      st0.2 = true ∧
      evalTree (monVal6 su du sv dv wu wv) 0 1
        (l.foldl (fun acc (i, j, c) =>
          withInt (Int.ofNat lhsScale * c) fun cs =>
            let st1 := addSqrtPosP rNum (Int.ofNat rDen) cs i j i acc
            withInt (-(cs * Int.ofNat rDen)) fun ncr =>
              addSqrtNegKu ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2) st1) st0).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st0.1 +
      (lhsScale : ℝ) * (
        (((rDen : ℝ) + (rNum : ℝ)) / 4) *
          (evalPolyXY l (su + du) (sv + dv) + evalPolyXY l (su - du) (sv - dv)) +
        (((rDen : ℝ) - (rNum : ℝ)) / 4) *
          (evalPolyXY l (su + du) (sv - dv) + evalPolyXY l (su - du) (sv + dv)) -
        (rDen : ℝ) * evalPolyXY l u v) := by
    intro l
    induction l with
    | nil => intro st0 h; exact ⟨h, by simp [evalPolyXY]⟩
    | cons t ts ih =>
      intro st0 h
      rcases t with ⟨i, j, c⟩
      rw [List.foldl_cons] at h ⊢
      dsimp only at h ⊢
      rw [withInt_eq, withInt_eq] at h ⊢
      obtain ⟨hst2, hts⟩ := ih _ h
      obtain ⟨hst1, hneg⟩ := addSqrtNegKu_full _ i j hu_eq hv_eq hu_sq hv_sq _ hst2
      obtain ⟨hst0, hpos⟩ := addSqrtPosP_sound rNum (Int.ofNat rDen) (Int.ofNat lhsScale * c)
        i j i su du sv dv wu wv st0 hst1
      refine ⟨hst0, ?_⟩
      rw [hts, hneg, hpos]
      have hbin := monomial_sqrtPos_binomial (rNum : ℝ) (rDen : ℝ) i j su du sv dv
      have hrD : ((Int.ofNat rDen : Int) : ℝ) = (rDen : ℝ) := by norm_cast
      have hlS : ((Int.ofNat lhsScale : Int) : ℝ) = (lhsScale : ℝ) := by norm_cast
      simp only [hrD] at hpos ⊢
      rw [← hbin]
      have hcons : ∀ (a' b' : ℝ),
          evalPolyXY ((i, j, c) :: ts) a' b' = (c : ℝ) * a' ^ i * b' ^ j + evalPolyXY ts a' b' := by
        intro a' b'; unfold evalPolyXY; simp only [List.foldl_cons, zero_add]
        exact foldl_add_shift6 ts (fun (p : Nat × Nat × Int) => (p.2.2 : ℝ) * a' ^ p.1 * b' ^ p.2.1) _
      rw [hcons (su + du) (sv + dv), hcons (su - du) (sv - dv),
        hcons (su + du) (sv - dv), hcons (su - du) (sv + dv), hcons u v]
      simp only [Int.cast_neg, Int.cast_mul, hrD, hlS]
      ring
  exact hgen pTerms st hok

/-! ## 5. Soundness of `subSqrtSOSBlock` & `twoPointValid_of_sqrtIdealSOS` -/

private lemma addEvenReducedList_sound {d : Nat} (scale : Int) (terms : List (Mon6 × Int))
    (hcanon : ∀ t ∈ terms, isCanon6 t.1) (su du sv dv wu wv : ℝ) (st : IntTree d × Bool)
    (hok : (addEvenReducedList scale terms st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1 (addEvenReducedList scale terms st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 +
      (scale : ℝ) *
        (evalSparse6 terms su du sv dv wu wv + evalSparse6 terms su (-du) sv (-dv) wu wv) / 2 := by
  induction terms generalizing st with
  | nil => exact ⟨hok, by simp [addEvenReducedList, evalSparse6]⟩
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    have hm : isCanon6 m := hcanon (m, c) (List.mem_cons_self ..)
    have hts_c : ∀ q ∈ ts, isCanon6 q.1 := fun q hq => hcanon q (List.mem_cons_of_mem _ hq)
    unfold addEvenReducedList at hok ⊢
    rw [List.foldl_cons] at hok ⊢
    dsimp only at hok ⊢
    by_cases hev : Nat.beq (Nat.mod (m.2.1 + m.2.2.2.1) 2) 0 = true
    · rw [if_pos hev] at hok ⊢
      obtain ⟨hst1, hts⟩ := ih hts_c _ hok
      unfold addEvenReducedList at hts
      obtain ⟨hst0, hadd⟩ := evalTree_addChecked (monVal6 su du sv dv wu wv) _ _ st hst1
      have hev' : (m.2.1 + m.2.2.2.1) % 2 = 0 := (beq_eq_true_iff _ _).mp hev
      refine ⟨hst0, ?_⟩
      rw [hts, hadd, monVal6_encode6_even su du sv dv wu wv hm hev',
        evalSparse6_cons, evalSparse6_cons, Int.cast_mul]
      ring
    · rw [if_neg hev] at hok ⊢
      obtain ⟨hst0, hts⟩ := ih hts_c st hok
      unfold addEvenReducedList at hts
      have hodd' : (m.2.1 + m.2.2.2.1) % 2 ≠ 0 := fun h0 => hev ((beq_eq_true_iff _ _).mpr h0)
      have hzero := evalMon6_odd_avg_zero su du sv dv wu wv m hodd'
      refine ⟨hst0, ?_⟩
      rw [hts, evalSparse6_cons, evalSparse6_cons]
      linear_combination -(scale : ℝ) * (c : ℝ) * hzero

private lemma addEvenMultMon6_sound {d : Nat} (multPoly : List (Mon6 × Int)) (monRaw : Mon6)
    (coeff : Int) {su du sv dv wu wv : ℝ}
    (hIu : wu ^ 2 = du ^ 2 - 2 * su * wu)
    (hIv : wv ^ 2 = dv ^ 2 - 2 * sv * wv)
    (st : IntTree d × Bool)
    (hok : (addEvenMultMon6 multPoly monRaw coeff st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1 (addEvenMultMon6 multPoly monRaw coeff st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 +
      (coeff : ℝ) *
        (evalSparse6 multPoly su du sv dv wu wv * evalMon6 monRaw su du sv dv wu wv +
         evalSparse6 multPoly su (-du) sv (-dv) wu wv * evalMon6 monRaw su (-du) sv (-dv) wu wv) / 2 := by
  have hIu_neg : wu ^ 2 = (-du) ^ 2 - 2 * su * wu := by rw [neg_sq]; exact hIu
  have hIv_neg : wv ^ 2 = (-dv) ^ 2 - 2 * sv * wv := by rw [neg_sq]; exact hIv
  unfold addEvenMultMon6 at hok ⊢
  split_ifs at hok ⊢ with h0
  · have hc0 : coeff = 0 := intEq_sound h0
    exact ⟨hok, by simp [hc0]⟩
  · simp only [withInt_eq] at hok ⊢
    -- Inner fold over `multPoly` for a fixed `(mb, cb)`
    have hinner : ∀ (mp : List (Mon6 × Int)) (mb : Mon6) (cb : Int) (st0 : IntTree d × Bool),
        (mp.foldl (fun acc2 t =>
          addEvenReducedList coeff (reduceTerm6 (mulMon6Raw mb t.1) (cb * t.2)) acc2) st0).2 = true →
        st0.2 = true ∧
        evalTree (monVal6 su du sv dv wu wv) 0 1
          (mp.foldl (fun acc2 t =>
            addEvenReducedList coeff (reduceTerm6 (mulMon6Raw mb t.1) (cb * t.2)) acc2) st0).1 =
        evalTree (monVal6 su du sv dv wu wv) 0 1 st0.1 +
        (coeff : ℝ) * (cb : ℝ) *
          (evalSparse6 mp su du sv dv wu wv * evalMon6 mb su du sv dv wu wv +
           evalSparse6 mp su (-du) sv (-dv) wu wv * evalMon6 mb su (-du) sv (-dv) wu wv) / 2 := by
      intro mp mb cb
      induction mp with
      | nil => intro st0 h; exact ⟨h, by simp [evalSparse6]⟩
      | cons t ts ih =>
        intro st0 h
        rcases t with ⟨mm, cm⟩
        rw [List.foldl_cons] at h ⊢; dsimp only at h ⊢
        obtain ⟨hst1, hts⟩ := ih _ h
        obtain ⟨hst0, hstep⟩ := addEvenReducedList_sound coeff _
          (reduceTerm6_canon _ _) su du sv dv wu wv st0 hst1
        refine ⟨hst0, ?_⟩
        rw [hts, hstep, reduceTerm6_sound hIu hIv, reduceTerm6_sound hIu_neg hIv_neg,
          evalSparse6_cons, evalSparse6_cons]
        have hmul : ∀ (du' dv' : ℝ),
            evalMon6 (mulMon6Raw mb mm) su du' sv dv' wu wv =
              evalMon6 mb su du' sv dv' wu wv * evalMon6 mm su du' sv dv' wu wv := by
          intro du' dv'; unfold evalMon6 mulMon6Raw; simp only [pow_add]; ring
        rw [hmul du dv, hmul (-du) (-dv), Int.cast_mul]; ring
    -- Outer fold over `redBase`
    have houter : ∀ (rb : List (Mon6 × Int)) (st0 : IntTree d × Bool),
        (rb.foldl (fun acc1 t =>
          multPoly.foldl (fun acc2 u =>
            addEvenReducedList coeff (reduceTerm6 (mulMon6Raw t.1 u.1) (t.2 * u.2)) acc2) acc1) st0).2 = true →
        st0.2 = true ∧
        evalTree (monVal6 su du sv dv wu wv) 0 1
          (rb.foldl (fun acc1 t =>
            multPoly.foldl (fun acc2 u =>
              addEvenReducedList coeff (reduceTerm6 (mulMon6Raw t.1 u.1) (t.2 * u.2)) acc2) acc1) st0).1 =
        evalTree (monVal6 su du sv dv wu wv) 0 1 st0.1 +
        (coeff : ℝ) *
          (evalSparse6 multPoly su du sv dv wu wv * evalSparse6 rb su du sv dv wu wv +
           evalSparse6 multPoly su (-du) sv (-dv) wu wv * evalSparse6 rb su (-du) sv (-dv) wu wv) / 2 := by
      intro rb
      induction rb with
      | nil => intro st0 h; exact ⟨h, by simp [evalSparse6]⟩
      | cons t ts ih =>
        intro st0 h
        rcases t with ⟨mb, cb⟩
        rw [List.foldl_cons] at h ⊢; dsimp only at h ⊢
        obtain ⟨hst1, hts⟩ := ih _ h
        obtain ⟨hst0, hstep⟩ := hinner multPoly mb cb st0 hst1
        refine ⟨hst0, ?_⟩
        rw [hts, hstep, evalSparse6_cons, evalSparse6_cons]; ring
    obtain ⟨hst, hev⟩ := houter (reduceTerm6 monRaw 1) st hok
    refine ⟨hst, ?_⟩
    rw [hev, reduceTerm6_sound hIu hIv, reduceTerm6_sound hIu_neg hIv_neg]
    simp only [Int.cast_one, one_mul]

private lemma subSqrtCCTInner_sound {d : Nat} (multPoly : List (Mon6 × Int)) (cScale : Int)
    (rowI : List Int) (monI : Mon6) (rs : List (List Int)) (ms : List Mon6)
    {su du sv dv wu wv : ℝ}
    (hIu : wu ^ 2 = du ^ 2 - 2 * su * wu) (hIv : wv ^ 2 = dv ^ 2 - 2 * sv * wv)
    (st : IntTree d × Bool)
    (hok : (subSqrtCCTInner multPoly cScale rowI monI rs ms st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1 (subSqrtCCTInner multPoly cScale rowI monI rs ms st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 -
      (evalSparse6 multPoly su du sv dv wu wv *
        ((cScale : ℝ) * (2 * evalMon6 monI su du sv dv wu wv *
          (rs.zip (ms.map (fun m => evalMon6 m su du sv dv wu wv))).foldl
            (fun acc (rJ, vJ) => acc + (dot rowI rJ : ℝ) * vJ) 0)) +
       evalSparse6 multPoly su (-du) sv (-dv) wu wv *
        ((cScale : ℝ) * (2 * evalMon6 monI su (-du) sv (-dv) wu wv *
          (rs.zip (ms.map (fun m => evalMon6 m su (-du) sv (-dv) wu wv))).foldl
            (fun acc (rJ, vJ) => acc + (dot rowI rJ : ℝ) * vJ) 0))) / 2 := by
  induction rs generalizing ms st with
  | nil => exact ⟨hok, by simp [subSqrtCCTInner]⟩
  | cons rowJ rs ih =>
    cases ms with
    | nil => exact ⟨hok, by simp [subSqrtCCTInner]⟩
    | cons monJ ms =>
      unfold subSqrtCCTInner at hok ⊢
      dsimp only at hok ⊢
      rw [withInt_eq, withInt_eq, id] at hok ⊢
      obtain ⟨hst1, hrest⟩ := ih ms _ hok
      obtain ⟨hst0, hstep⟩ := addEvenMultMon6_sound multPoly (mulMon6Raw monI monJ)
        (-(2 * cScale * dot rowI rowJ)) hIu hIv st hst1
      refine ⟨hst0, ?_⟩
      rw [hrest, hstep]
      have hmul : ∀ (du' dv' : ℝ),
          evalMon6 (mulMon6Raw monI monJ) su du' sv dv' wu wv =
            evalMon6 monI su du' sv dv' wu wv * evalMon6 monJ su du' sv dv' wu wv := by
        intro du' dv'; unfold evalMon6 mulMon6Raw; simp only [pow_add]; ring
      have hfold : ∀ (du' dv' : ℝ),
          ((rowJ :: rs).zip ((monJ :: ms).map (fun m => evalMon6 m su du' sv dv' wu wv))).foldl
              (fun acc (rJ, vJ) => acc + (dot rowI rJ : ℝ) * vJ) 0 =
            (dot rowI rowJ : ℝ) * evalMon6 monJ su du' sv dv' wu wv +
            (rs.zip (ms.map (fun m => evalMon6 m su du' sv dv' wu wv))).foldl
              (fun acc (rJ, vJ) => acc + (dot rowI rJ : ℝ) * vJ) 0 := by
        intro du' dv'
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
        exact foldl_add_shift6 (rs.zip (ms.map (fun m => evalMon6 m su du' sv dv' wu wv)))
          (fun p => (dot rowI p.1 : ℝ) * p.2) _
      rw [hmul du dv, hmul (-du) (-dv), hfold du dv, hfold (-du) (-dv)]
      simp only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
      ring

private lemma subSqrtCCTAndDiag_sound {d : Nat} (multPoly : List (Mon6 × Int)) (cScale rScale : Int)
    (cRows : List (List Int)) (rDiag : List Int) (basis : List Mon6)
    (hlenC : cRows.length = basis.length) (hlenR : rDiag.length = basis.length)
    {su du sv dv wu wv : ℝ}
    (hIu : wu ^ 2 = du ^ 2 - 2 * su * wu) (hIv : wv ^ 2 = dv ^ 2 - 2 * sv * wv)
    (st : IntTree d × Bool)
    (hok : (subSqrtCCTAndDiag multPoly cScale rScale cRows rDiag basis st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1
      (subSqrtCCTAndDiag multPoly cScale rScale cRows rDiag basis st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 -
      (evalSparse6 multPoly su du sv dv wu wv *
        ((cScale : ℝ) * quadCCT cRows (basis.map (fun m => evalMon6 m su du sv dv wu wv)) +
         (rScale : ℝ) * quadDiag rDiag (basis.map (fun m => evalMon6 m su du sv dv wu wv))) +
       evalSparse6 multPoly su (-du) sv (-dv) wu wv *
        ((cScale : ℝ) * quadCCT cRows (basis.map (fun m => evalMon6 m su (-du) sv (-dv) wu wv)) +
         (rScale : ℝ) * quadDiag rDiag (basis.map (fun m => evalMon6 m su (-du) sv (-dv) wu wv)))) / 2 := by
  induction cRows generalizing rDiag basis st with
  | nil =>
    cases basis with
    | nil =>
      cases rDiag with
      | nil => exact ⟨hok, by simp [subSqrtCCTAndDiag, quadCCT, quadDiag]⟩
      | cons _ _ => simp at hlenR
    | cons _ _ => simp at hlenC
  | cons rowI rs ih =>
    cases basis with
    | nil => simp at hlenC
    | cons monI ms =>
      cases rDiag with
      | nil => simp at hlenR
      | cons dI ds =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlenC hlenR
        unfold subSqrtCCTAndDiag at hok ⊢
        dsimp only at hok ⊢
        rw [withInt_eq, withInt_eq, id] at hok ⊢
        obtain ⟨hst2, hrest⟩ := ih ds ms hlenC hlenR _ hok
        obtain ⟨hst1, hinner⟩ := subSqrtCCTInner_sound multPoly cScale rowI monI rs ms hIu hIv _ hst2
        obtain ⟨hst0, hdiag⟩ := addEvenMultMon6_sound multPoly (mulMon6Raw monI monI)
          (-(cScale * dot rowI rowI + rScale * dI)) hIu hIv st hst1
        refine ⟨hst0, ?_⟩
        rw [hrest, hinner, hdiag]
        have hmul : ∀ (du' dv' : ℝ),
            evalMon6 (mulMon6Raw monI monI) su du' sv dv' wu wv =
              evalMon6 monI su du' sv dv' wu wv * evalMon6 monI su du' sv dv' wu wv := by
          intro du' dv'; unfold evalMon6 mulMon6Raw; simp only [pow_add]; ring
        have hqd : ∀ (du' dv' : ℝ),
            quadDiag (dI :: ds) ((monI :: ms).map (fun m => evalMon6 m su du' sv dv' wu wv)) =
              (dI : ℝ) * (evalMon6 monI su du' sv dv' wu wv) ^ 2 +
              quadDiag ds (ms.map (fun m => evalMon6 m su du' sv dv' wu wv)) := by
          intro du' dv'
          unfold quadDiag
          simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
          rw [foldl_add_shift6 (ds.zip (ms.map (fun m => evalMon6 m su du' sv dv' wu wv)))
            (fun p => (p.1 : ℝ) * p.2 * p.2)]
          ring
        rw [hmul du dv, hmul (-du) (-dv), hqd du dv, hqd (-du) (-dv)]
        simp only [List.map_cons, quadCCT, Int.cast_neg, Int.cast_add, Int.cast_mul]
        ring

private lemma subSqrtROff_sound {d : Nat} (multPoly : List (Mon6 × Int)) (rScale : Int)
    (basis : List Mon6) (rOff : List (Nat × Nat × Int))
    (hbnd : checkOffBounds basis.length rOff = true)
    {su du sv dv wu wv : ℝ}
    (hIu : wu ^ 2 = du ^ 2 - 2 * su * wu) (hIv : wv ^ 2 = dv ^ 2 - 2 * sv * wv)
    (st : IntTree d × Bool)
    (hok : (subSqrtROff multPoly rScale basis rOff st).2 = true) :
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1 (subSqrtROff multPoly rScale basis rOff st).1 =
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 -
      (evalSparse6 multPoly su du sv dv wu wv *
        ((rScale : ℝ) * quadOff rOff (basis.map (fun m => evalMon6 m su du sv dv wu wv))) +
       evalSparse6 multPoly su (-du) sv (-dv) wu wv *
        ((rScale : ℝ) * quadOff rOff (basis.map (fun m => evalMon6 m su (-du) sv (-dv) wu wv)))) / 2 := by
  induction rOff generalizing st with
  | nil => exact ⟨hok, by simp [subSqrtROff, quadOff]⟩
  | cons e rest ih =>
    rcases e with ⟨i, j, v⟩
    unfold checkOffBounds at hbnd
    obtain ⟨hij_b, hrest_b⟩ := (band_eq_true_iff _ _).mp hbnd
    obtain ⟨hij, hj⟩ := (band_eq_true_iff _ _).mp hij_b
    have hj' : j < basis.length := (blt_eq_true_iff _ _).mp hj
    have hi' : i < basis.length := lt_trans ((blt_eq_true_iff _ _).mp hij) hj'
    unfold subSqrtROff at hok ⊢
    rw [List.foldl_cons] at hok ⊢
    dsimp only at hok ⊢
    rw [withInt_eq, id] at hok ⊢
    obtain ⟨hst1, hrest⟩ := ih hrest_b _ hok
    unfold subSqrtROff at hrest
    obtain ⟨hst0, hstep⟩ := addEvenMultMon6_sound multPoly
      (mulMon6Raw (getMon6D basis i) (getMon6D basis j)) (-(2 * rScale * v)) hIu hIv st hst1
    refine ⟨hst0, ?_⟩
    rw [hrest, hstep]
    have hget : ∀ (idx : Nat) (hidx : idx < basis.length) (du' dv' : ℝ),
        evalMon6 (getMon6D basis idx) su du' sv dv' wu wv =
          (basis.map (fun m => evalMon6 m su du' sv dv' wu wv)).getD idx 0 := by
      intro idx hidx du' dv'
      unfold getMon6D
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hidx]
      simp
    have hmul : ∀ (du' dv' : ℝ),
        evalMon6 (mulMon6Raw (getMon6D basis i) (getMon6D basis j)) su du' sv dv' wu wv =
          (basis.map (fun m => evalMon6 m su du' sv dv' wu wv)).getD i 0 *
          (basis.map (fun m => evalMon6 m su du' sv dv' wu wv)).getD j 0 := by
      intro du' dv'
      rw [← hget i hi' du' dv', ← hget j hj' du' dv']
      unfold evalMon6 mulMon6Raw; simp only [pow_add]; ring
    have hqo : ∀ (du' dv' : ℝ),
        quadOff ((i, j, v) :: rest) (basis.map (fun m => evalMon6 m su du' sv dv' wu wv)) =
          2 * (v : ℝ) *
            (basis.map (fun m => evalMon6 m su du' sv dv' wu wv)).getD i 0 *
            (basis.map (fun m => evalMon6 m su du' sv dv' wu wv)).getD j 0 +
          quadOff rest (basis.map (fun m => evalMon6 m su du' sv dv' wu wv)) := by
      intro du' dv'
      unfold quadOff
      simp only [List.foldl_cons, zero_add]
      exact foldl_add_shift6 rest (fun (p : Nat × Nat × Int) =>
        2 * (p.2.2 : ℝ) *
          (basis.map (fun m => evalMon6 m su du' sv dv' wu wv)).getD p.1 0 *
          (basis.map (fun m => evalMon6 m su du' sv dv' wu wv)).getD p.2.1 0) _
    rw [hmul du dv, hmul (-du) (-dv), hqo du dv, hqo (-du) (-dv)]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
    ring

private lemma subSqrtSOSBlock_le {d : Nat} (blk : SqrtSOSBlock) {a b h k : ℝ}
    (hahp : a + h ∈ Icc (0 : ℝ) 1) (hahm : a - h ∈ Icc (0 : ℝ) 1)
    (hbkp : b + k ∈ Icc (0 : ℝ) 1) (hbkm : b - k ∈ Icc (0 : ℝ) 1)
    (st : IntTree d × Bool) (hok : (subSqrtSOSBlock blk st).2 = true) :
    let su := (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2
    let du := (Real.sqrt (a + h) - Real.sqrt (a - h)) / 2
    let wu := Real.sqrt a - su
    let sv := (Real.sqrt (b + k) + Real.sqrt (b - k)) / 2
    let dv := (Real.sqrt (b + k) - Real.sqrt (b - k)) / 2
    let wv := Real.sqrt b - sv
    st.2 = true ∧
    evalTree (monVal6 su du sv dv wu wv) 0 1 (subSqrtSOSBlock blk st).1 ≤
      evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 := by
  set su := (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2
  set du := (Real.sqrt (a + h) - Real.sqrt (a - h)) / 2
  set wu := Real.sqrt a - su
  set sv := (Real.sqrt (b + k) + Real.sqrt (b - k)) / 2
  set dv := (Real.sqrt (b + k) - Real.sqrt (b - k)) / 2
  set wv := Real.sqrt b - sv
  obtain ⟨_, _, _, _, _, _, _, _, hIu⟩ := sqrt_coord_identities hahp hahm
  obtain ⟨_, _, _, _, _, _, _, _, hIv⟩ := sqrt_coord_identities hbkp hbkm
  rcases st with ⟨t, ok⟩
  cases ok with
  | false => simp [subSqrtSOSBlock] at hok
  | true =>
    unfold subSqrtSOSBlock at hok ⊢
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hcs : checkSqrtBlockStruct blk = true
    · simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      unfold checkSqrtBlockStruct at hcs
      obtain ⟨hcS, hcs⟩ := (band_eq_true_iff _ _).mp hcs
      obtain ⟨hrS, hcs⟩ := (band_eq_true_iff _ _).mp hcs
      obtain ⟨hlenC, hcs⟩ := (band_eq_true_iff _ _).mp hcs
      obtain ⟨hlenR, hdom⟩ := (band_eq_true_iff _ _).mp hcs
      have hlenC' : blk.cRows.length = blk.basis.length := (beq_eq_true_iff _ _).mp hlenC
      have hlenR' : blk.rDiag.length = blk.basis.length := (beq_eq_true_iff _ _).mp hlenR
      have hbnd : checkOffBounds blk.basis.length blk.rOff = true := by
        rw [← hlenR']
        unfold checkDiagDom at hdom
        exact ((band_eq_true_iff _ _).mp hdom).1
      obtain ⟨hst1, hroff⟩ := subSqrtROff_sound (expandLin6Prod blk.mult) blk.rScale blk.basis
        blk.rOff hbnd hIu hIv _ hok
      obtain ⟨_, hcd⟩ := subSqrtCCTAndDiag_sound (expandLin6Prod blk.mult) blk.cScale blk.rScale
        blk.cRows blk.rDiag blk.basis hlenC' hlenR' hIu hIv (t, true) hst1
      refine ⟨trivial, ?_⟩
      rw [hroff, hcd]
      have hg_pos : 0 ≤ evalSparse6 (expandLin6Prod blk.mult) su du sv dv wu wv :=
        evalSparse6_expandLin6Prod_nonneg blk.mult hahp hahm hbkp hbkm
      have hg_neg : 0 ≤ evalSparse6 (expandLin6Prod blk.mult) su (-du) sv (-dv) wu wv := by
        have hahm' : a + (-h) ∈ Icc (0 : ℝ) 1 := by simpa [sub_eq_add_neg] using hahm
        have hahp' : a - (-h) ∈ Icc (0 : ℝ) 1 := by simpa [sub_neg_eq_add] using hahp
        have hbkm' : b + (-k) ∈ Icc (0 : ℝ) 1 := by simpa [sub_eq_add_neg] using hbkm
        have hbkp' : b - (-k) ∈ Icc (0 : ℝ) 1 := by simpa [sub_neg_eq_add] using hbkp
        have h1 := evalSparse6_expandLin6Prod_nonneg blk.mult hahm' hahp' hbkm' hbkp'
        have hsu' : (Real.sqrt (a + -h) + Real.sqrt (a - -h)) / 2 = su := by
          dsimp [su]; rw [show a + -h = a - h by ring, show a - -h = a + h by ring]; ring
        have hdu' : (Real.sqrt (a + -h) - Real.sqrt (a - -h)) / 2 = -du := by
          dsimp [du]; rw [show a + -h = a - h by ring, show a - -h = a + h by ring]; ring
        have hsv' : (Real.sqrt (b + -k) + Real.sqrt (b - -k)) / 2 = sv := by
          dsimp [sv]; rw [show b + -k = b - k by ring, show b - -k = b + k by ring]; ring
        have hdv' : (Real.sqrt (b + -k) - Real.sqrt (b - -k)) / 2 = -dv := by
          dsimp [dv]; rw [show b + -k = b - k by ring, show b - -k = b + k by ring]; ring
        dsimp only at h1
        rw [hsu', hdu', hsv', hdv'] at h1
        exact h1
      have hcS' : (0 : ℝ) ≤ (blk.cScale : ℝ) := intNonneg_sound hcS
      have hrS' : (0 : ℝ) ≤ (blk.rScale : ℝ) := intNonneg_sound hrS
      have hq_nn : ∀ (du' dv' : ℝ),
          0 ≤ (blk.cScale : ℝ) * quadCCT blk.cRows (blk.basis.map (fun m => evalMon6 m su du' sv dv' wu wv)) +
              (blk.rScale : ℝ) * (quadDiag blk.rDiag (blk.basis.map (fun m => evalMon6 m su du' sv dv' wu wv)) +
                quadOff blk.rOff (blk.basis.map (fun m => evalMon6 m su du' sv dv' wu wv))) := by
        intro du' dv'
        refine add_nonneg (mul_nonneg hcS' (quadCCT_nonneg _ _)) (mul_nonneg hrS' ?_)
        exact quadDiagDom_nonneg (by rw [List.length_map]; exact hlenR') hdom
      have hnn1 := mul_nonneg hg_pos (hq_nn du dv)
      have hnn2 := mul_nonneg hg_neg (hq_nn (-du) (-dv))
      linarith
    · have hf : checkSqrtBlockStruct blk = false := Bool.eq_false_iff.mpr hcs
      simp [hf] at hok

/-- **Main 4D `SqrtIdealSOS` Soundness Theorem:**
If `checkSqrtSOSCert cert = true`, then `sqrtPhi cert` satisfies `TwoPointValid (rNum / rDen)`. -/
theorem twoPointValid_of_sqrtIdealSOS {cert : SqrtSOSCert}
    (hcert : checkSqrtSOSCert cert = true) :
    TwoPointValid ((cert.rNum : ℝ) / (cert.rDen : ℝ)) (sqrtPhi cert) := by
  unfold checkSqrtSOSCert at hcert
  dsimp only at hcert
  split_ifs at hcert with hpar
  have hokP : (band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (checkSqrtCorners cert.pDen cert.pTerms)))))) = true := by
    cases h : band (Nat.blt 0 cert.rDen) _ <;> simp_all
  obtain ⟨hrDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hrNum0, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hrNum1, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hpDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hlhsS, hcorn⟩ := (band_eq_true_iff _ _).mp hokP
  have hrDen_pos : (0 : ℝ) < (cert.rDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hrDen
  have hpDen_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpDen
  have hlhs_pos : (0 : ℝ) < (cert.lhsScale : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hlhsS
  have hr0 : 0 ≤ (cert.rNum : ℝ) / (cert.rDen : ℝ) :=
    div_nonneg (intNonneg_sound hrNum0) hrDen_pos.le
  have hr1 : (cert.rNum : ℝ) / (cert.rDen : ℝ) ≤ 1 :=
    (div_le_one hrDen_pos).mpr (by simpa using intLe_sound hrNum1)
  have hr_abs : |(cert.rNum : ℝ) / (cert.rDen : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  -- Unpack 4 corner inequalities (`√0 = 0, √1 = 1`)
  unfold checkSqrtCorners at hcorn
  obtain ⟨hc00, hcorn⟩ := (band_eq_true_iff _ _).mp hcorn
  obtain ⟨hc01, hcorn⟩ := (band_eq_true_iff _ _).mp hcorn
  obtain ⟨hc10, hc11⟩ := (band_eq_true_iff _ _).mp hcorn
  have hP00 : evalSqrtAB cert.pTerms cert.pDen 0 0 ≤ 0 := by
    unfold evalSqrtAB
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc00; rw [evalCornerSqrt_eq] at this; norm_num at this ⊢; exact this
  have hP01 : evalSqrtAB cert.pTerms cert.pDen 0 1 ≤ 0 := by
    unfold evalSqrtAB
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc01; rw [evalCornerSqrt_eq] at this; norm_num at this ⊢; exact this
  have hP10 : evalSqrtAB cert.pTerms cert.pDen 1 0 ≤ 0 := by
    unfold evalSqrtAB
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc10; rw [evalCornerSqrt_eq] at this; norm_num at this ⊢; exact this
  have hP11 : evalSqrtAB cert.pTerms cert.pDen 1 1 ≤ 1 := by
    unfold evalSqrtAB
    rw [div_le_one hpDen_pos]
    have := intLe_sound hc11; rw [evalCornerSqrt_eq] at this; norm_num at this ⊢; exact this
  -- Boundedness of `evalSqrtAB` on `[0, 1]²`
  obtain ⟨M0, hM0, hbd0⟩ := evalPolyXY_bounded_01 cert.pTerms
  have hbdAB : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |evalSqrtAB cert.pTerms cert.pDen a b| ≤ M0 / (cert.pDen : ℝ) := by
    intro a ha b hb
    unfold evalSqrtAB
    rw [abs_div, abs_of_pos hpDen_pos]
    exact div_le_div_of_nonneg_right
      (hbd0 (Real.sqrt a) ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ha.2⟩
            (Real.sqrt b) ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hb.2⟩) hpDen_pos.le
  obtain ⟨hst2_ok, hzero⟩ := (band_eq_true_iff _ _).mp hcert
  refine twoPointValid_of_twoPtOp_and_corners hr_abs (div_nonneg hM0 hpDen_pos.le)
    hbdAB ?_ hP00 hP01 hP10 hP11
  intro a b h k hahp hahm hbkp hbkm
  set su := (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2
  set du := (Real.sqrt (a + h) - Real.sqrt (a - h)) / 2
  set wu := Real.sqrt a - su
  set sv := (Real.sqrt (b + k) + Real.sqrt (b - k)) / 2
  set dv := (Real.sqrt (b + k) - Real.sqrt (b - k)) / 2
  set wv := Real.sqrt b - sv
  obtain ⟨_, _, _, _, _, _, _, hu_sq, _⟩ := sqrt_coord_identities hahp hahm
  obtain ⟨_, _, _, _, _, _, _, hv_sq, _⟩ := sqrt_coord_identities hbkp hbkm
  have hu_eq : Real.sqrt a = su + wu := by dsimp [wu]; ring
  have hv_eq : Real.sqrt b = sv + wv := by dsimp [wv]; ring
  have hfold_blocks : ∀ (blks : List SqrtSOSBlock) (st : IntTree cert.depth × Bool),
      (blks.foldl (fun acc blk => subSqrtSOSBlock blk acc) st).2 = true →
      st.2 = true ∧
      evalTree (monVal6 su du sv dv wu wv) 0 1
          (blks.foldl (fun acc blk => subSqrtSOSBlock blk acc) st).1 ≤
        evalTree (monVal6 su du sv dv wu wv) 0 1 st.1 := by
    intro blks
    induction blks with
    | nil => intro st hst; exact ⟨hst, le_rfl⟩
    | cons blk rest ih =>
      intro st hst
      simp only [List.foldl_cons] at hst ⊢
      obtain ⟨h1, hle1⟩ := ih _ hst
      obtain ⟨h0, hle0⟩ := subSqrtSOSBlock_le blk hahp hahm hbkp hbkm st h1
      exact ⟨h0, le_trans hle1 hle0⟩
  obtain ⟨hst1_ok, hle_blocks⟩ := hfold_blocks cert.blocks _ hst2_ok
  have heval_zero : evalTree (monVal6 su du sv dv wu wv) 0 1
      (cert.blocks.foldl (fun acc blk => subSqrtSOSBlock blk acc)
        (addSqrtLhsDelta cert.rNum cert.rDen cert.lhsScale cert.pTerms (IntTree.zero cert.depth, true))).1 = 0 :=
    evalTree_allZero _ 0 1 _ hzero
  obtain ⟨_, hlhs_eq⟩ := addSqrtLhsDelta_sound cert.rNum cert.rDen cert.lhsScale cert.pTerms
    hu_eq hv_eq hu_sq hv_sq (IntTree.zero cert.depth, true) hst1_ok
  rw [evalTree_zero, zero_add] at hlhs_eq
  have hlhs_nn : 0 ≤ (cert.lhsScale : ℝ) * (
      (((cert.rDen : ℝ) + (cert.rNum : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (su + du) (sv + dv) + evalPolyXY cert.pTerms (su - du) (sv - dv)) +
      (((cert.rDen : ℝ) - (cert.rNum : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (su + du) (sv - dv) + evalPolyXY cert.pTerms (su - du) (sv + dv)) -
      (cert.rDen : ℝ) * evalPolyXY cert.pTerms (Real.sqrt a) (Real.sqrt b)) := by
    linarith
  have hinner_nn := nonneg_of_mul_nonneg_right hlhs_nn hlhs_pos
  unfold twoPtOp evalSqrtAB
  have hx1 : Real.sqrt (a + h) = su + du := by dsimp [su, du]; ring
  have hx2 : Real.sqrt (a - h) = su - du := by dsimp [su, du]; ring
  have hy1 : Real.sqrt (b + k) = sv + dv := by dsimp [sv, dv]; ring
  have hy2 : Real.sqrt (b - k) = sv - dv := by dsimp [sv, dv]; ring
  rw [hx1, hx2, hy1, hy2]
  have hscale_eq :
      ((1 + (cert.rNum : ℝ) / (cert.rDen : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (su + du) (sv + dv) / (cert.pDen : ℝ) +
         evalPolyXY cert.pTerms (su - du) (sv - dv) / (cert.pDen : ℝ)) +
      ((1 - (cert.rNum : ℝ) / (cert.rDen : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (su + du) (sv - dv) / (cert.pDen : ℝ) +
         evalPolyXY cert.pTerms (su - du) (sv + dv) / (cert.pDen : ℝ)) -
      evalPolyXY cert.pTerms (Real.sqrt a) (Real.sqrt b) / (cert.pDen : ℝ) =
      ((((cert.rDen : ℝ) + (cert.rNum : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (su + du) (sv + dv) + evalPolyXY cert.pTerms (su - du) (sv - dv)) +
       (((cert.rDen : ℝ) - (cert.rNum : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (su + du) (sv - dv) + evalPolyXY cert.pTerms (su - du) (sv + dv)) -
       (cert.rDen : ℝ) * evalPolyXY cert.pTerms (Real.sqrt a) (Real.sqrt b)) /
        ((cert.rDen : ℝ) * (cert.pDen : ℝ)) := by
    field_simp [hrDen_pos.ne', hpDen_pos.ne']
  rw [hscale_eq]
  exact div_nonneg hinner_nn (mul_nonneg hrDen_pos.le hpDen_pos.le)

/-! ## 6. 1D Legendre-Dual Upper Bound Soundness (`checkSqrtU1D`) -/

private lemma checkSqrtMuBounds_sound {u : SqrtU1DCert}
    (hmuDen : (0 : ℝ) < (u.muDen : ℝ)) (hcDen : (0 : ℝ) < (u.cDen : ℝ))
    (hchk : checkSqrtMuBounds u = true) :
    0 ≤ (u.cLoNum : ℝ) / (u.cDen : ℝ) ∧
    (u.cLoNum : ℝ) / (u.cDen : ℝ) ≤ Real.sqrt (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) ∧
    Real.sqrt (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) ≤ (u.cHiNum : ℝ) / (u.cDen : ℝ) := by
  unfold checkSqrtMuBounds at hchk
  dsimp only at hchk
  obtain ⟨hcLo0, hchk⟩ := (band_eq_true_iff _ _).mp hchk
  obtain ⟨hcLoHi, hchk⟩ := (band_eq_true_iff _ _).mp hchk
  obtain ⟨hlo2, hhi2⟩ := (band_eq_true_iff _ _).mp hchk
  have hcLo0' : (0 : ℝ) ≤ (u.cLoNum : ℝ) := intNonneg_sound hcLo0
  have hcLoHi' : (u.cLoNum : ℝ) ≤ (u.cHiNum : ℝ) := intLe_sound hcLoHi
  have hcast_m : ((Int.ofNat u.muDen : Int) : ℝ) = (u.muDen : ℝ) := by norm_cast
  have hcast_c : ((Int.ofNat u.cDen : Int) : ℝ) = (u.cDen : ℝ) := by norm_cast
  have hlo2' : ((u.cLoNum : ℝ) * (u.cLoNum : ℝ)) * (u.muDen : ℝ) ≤
      ((u.muDen : ℝ) - (u.muNum : ℝ)) * ((u.cDen : ℝ) * (u.cDen : ℝ)) := by
    have := intLe_sound hlo2; simp only [Int.cast_mul, Int.cast_sub, hcast_m, hcast_c] at this; linarith
  have hhi2' : ((u.muDen : ℝ) - (u.muNum : ℝ)) * ((u.cDen : ℝ) * (u.cDen : ℝ)) ≤
      ((u.cHiNum : ℝ) * (u.cHiNum : ℝ)) * (u.muDen : ℝ) := by
    have := intLe_sound hhi2; simp only [Int.cast_mul, Int.cast_sub, hcast_m, hcast_c] at this; linarith
  have hlo_div : ((u.cLoNum : ℝ) / (u.cDen : ℝ)) ^ 2 ≤ 1 - (u.muNum : ℝ) / (u.muDen : ℝ) := by
    rw [div_pow, show 1 - (u.muNum : ℝ) / (u.muDen : ℝ) =
      ((u.muDen : ℝ) - (u.muNum : ℝ)) / (u.muDen : ℝ) by field_simp [hmuDen.ne']]
    rw [div_le_div_iff₀ (sq_pos_of_pos hcDen) hmuDen]
    linarith [show (u.cLoNum : ℝ) ^ 2 = (u.cLoNum : ℝ) * (u.cLoNum : ℝ) by ring,
              show (u.cDen : ℝ) ^ 2 = (u.cDen : ℝ) * (u.cDen : ℝ) by ring]
  have hhi_div : 1 - (u.muNum : ℝ) / (u.muDen : ℝ) ≤ ((u.cHiNum : ℝ) / (u.cDen : ℝ)) ^ 2 := by
    rw [div_pow, show 1 - (u.muNum : ℝ) / (u.muDen : ℝ) =
      ((u.muDen : ℝ) - (u.muNum : ℝ)) / (u.muDen : ℝ) by field_simp [hmuDen.ne']]
    rw [div_le_div_iff₀ hmuDen (sq_pos_of_pos hcDen)]
    linarith [show (u.cHiNum : ℝ) ^ 2 = (u.cHiNum : ℝ) * (u.cHiNum : ℝ) by ring,
              show (u.cDen : ℝ) ^ 2 = (u.cDen : ℝ) * (u.cDen : ℝ) by ring]
  have hcLo_div : 0 ≤ (u.cLoNum : ℝ) / (u.cDen : ℝ) := div_nonneg hcLo0' hcDen.le
  have hcHi_div : 0 ≤ (u.cHiNum : ℝ) / (u.cDen : ℝ) := div_nonneg (by linarith) hcDen.le
  refine ⟨hcLo_div, (Real.le_sqrt hcLo_div (by nlinarith)).mpr hlo_div,
    Real.sqrt_le_iff.mpr ⟨hcHi_div, hhi_div⟩⟩

private lemma sqrtSliceVLo_sound (cLoNum cHiNum : Int) (cDen deg : Nat)
    (hcDen : (0 : ℝ) < (cDen : ℝ)) (pTerms : List (Nat × Nat × Int)) {c v : ℝ}
    (hcLo0 : 0 ≤ (cLoNum : ℝ) / (cDen : ℝ))
    (hcLo : (cLoNum : ℝ) / (cDen : ℝ) ≤ c) (hcHi : c ≤ (cHiNum : ℝ) / (cDen : ℝ))
    (hv0 : 0 ≤ v)
    (hok : (sqrtSliceVLo cLoNum cHiNum cDen deg pTerms).2 = true) :
    evalPoly1 (sqrtSliceVLo cLoNum cHiNum cDen deg pTerms).1 v ≤
      (cDen : ℝ) ^ deg * evalPolyXY pTerms c v := by
  have hgen : ∀ (l : List (Nat × Nat × Int)) (st : List Int × Bool),
      st.1.length = deg + 1 →
      (l.foldl (fun (acc, ok) (i, j, coeff) =>
        if !ok then (acc, false)
        else if Nat.blt deg i || Nat.blt deg j then (acc, false)
        else
          let base := if intNonneg coeff then cLoNum else cHiNum
          let term := withInt (coeff * intPow base i * intPow (Int.ofNat cDen) (deg - i)) id
          (addAtList j term acc, true)) st).2 = true →
      evalPoly1 (l.foldl (fun (acc, ok) (i, j, coeff) =>
        if !ok then (acc, false)
        else if Nat.blt deg i || Nat.blt deg j then (acc, false)
        else
          let base := if intNonneg coeff then cLoNum else cHiNum
          let term := withInt (coeff * intPow base i * intPow (Int.ofNat cDen) (deg - i)) id
          (addAtList j term acc, true)) st).1 v ≤
      evalPoly1 st.1 v + (cDen : ℝ) ^ deg * evalPolyXY l c v := by
    intro l
    induction l with
    | nil => intro st _ _; simp [evalPolyXY]
    | cons t ts ih =>
      intro st hlen h
      rcases t with ⟨i, j, coeff⟩
      rcases st with ⟨acc, ok⟩
      cases ok with
      | false =>
        simp only [List.foldl_cons, Bool.not_false, ↓reduceIte] at h
        have hfalse : ∀ (l' : List (Nat × Nat × Int)) (a : List Int),
            (l'.foldl (fun (acc, ok) (i, j, coeff) =>
              if !ok then (acc, false)
              else if Nat.blt deg i || Nat.blt deg j then (acc, false)
              else
                let base := if intNonneg coeff then cLoNum else cHiNum
                let term := withInt (coeff * intPow base i * intPow (Int.ofNat cDen) (deg - i)) id
                (addAtList j term acc, true)) (a, false)).2 = false := by
          intro l'; induction l' with
          | nil => intro _; rfl
          | cons _ _ ih' => intro _; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ih' _
        rw [hfalse] at h; simp at h
      | true =>
        simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hbad : (Nat.blt deg i || Nat.blt deg j) = true
        · rw [if_pos hbad] at h ⊢
          have hfalse : ∀ (l' : List (Nat × Nat × Int)) (a : List Int),
              (l'.foldl (fun (acc, ok) (i, j, coeff) =>
                if !ok then (acc, false)
                else if Nat.blt deg i || Nat.blt deg j then (acc, false)
                else
                  let base := if intNonneg coeff then cLoNum else cHiNum
                  let term := withInt (coeff * intPow base i * intPow (Int.ofNat cDen) (deg - i)) id
                  (addAtList j term acc, true)) (a, false)).2 = false := by
            intro l'; induction l' with
            | nil => intro _; rfl
            | cons _ _ ih' => intro _; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ih' _
          rw [hfalse] at h; simp at h
        · rw [if_neg hbad] at h ⊢
          have hi : i ≤ deg := by
            have : Nat.blt deg i = false := by cases h1 : Nat.blt deg i <;> simp_all
            by_contra hc; exact Bool.false_ne_true (this.symm.trans ((blt_eq_true_iff _ _).mpr (by omega)))
          have hj : j < deg + 1 := by
            have : Nat.blt deg j = false := by cases h1 : Nat.blt deg j <;> simp_all
            by_contra hc; exact Bool.false_ne_true (this.symm.trans ((blt_eq_true_iff _ _).mpr (by omega)))
          set base := if intNonneg coeff then cLoNum else cHiNum
          set term := withInt (coeff * intPow base i * intPow (Int.ofNat cDen) (deg - i)) id
          have hlen1 : (addAtList j term acc).length = deg + 1 := by rw [length_addAtList]; exact hlen
          have hts := ih (addAtList j term acc, true) hlen1 h
          have hj_acc : j < acc.length := by simp only at hlen; omega
          rw [evalPoly1_addAtList j term acc hj_acc] at hts
          have hxy : evalPolyXY ((i, j, coeff) :: ts) c v =
              (coeff : ℝ) * c ^ i * v ^ j + evalPolyXY ts c v := by
            unfold evalPolyXY; simp only [List.foldl_cons, zero_add]
            exact foldl_add_shift6 ts (fun (p : Nat × Nat × Int) => (p.2.2 : ℝ) * c ^ p.1 * v ^ p.2.1) _
          rw [hxy]
          have hterm_le : (term : ℝ) * v ^ j ≤ (cDen : ℝ) ^ deg * ((coeff : ℝ) * c ^ i * v ^ j) := by
            dsimp only [term]; rw [withInt_eq]
            simp only [id, Int.cast_mul, intPow_cast]
            have hcD_pow : (cDen : ℝ) ^ deg = (cDen : ℝ) ^ (deg - i) * (cDen : ℝ) ^ i := by
              rw [← pow_add, Nat.sub_add_cancel hi]
            have hbase_le : (coeff : ℝ) * ((base : ℝ) / (cDen : ℝ)) ^ i ≤ (coeff : ℝ) * c ^ i := by
              by_cases hnn : intNonneg coeff = true
              · have hbase_eq : base = cLoNum := if_pos hnn
                rw [hbase_eq]
                have hpow := pow_le_pow_left₀ hcLo0 hcLo i
                exact mul_le_mul_of_nonneg_left hpow (intNonneg_sound hnn)
              · have hbase_eq : base = cHiNum := if_neg hnn
                rw [hbase_eq]
                have hcneg : (coeff : ℝ) ≤ 0 := by
                  cases coeff with
                  | ofNat n => simp [intNonneg] at hnn
                  | negSucc n =>
                    rw [Int.cast_negSucc]; linarith [Nat.cast_nonneg (α := ℝ) n]
                have hpow := pow_le_pow_left₀ (le_trans hcLo0 hcLo) hcHi i
                exact mul_le_mul_of_nonpos_left hpow hcneg
            have hscale_pos : (0 : ℝ) ≤ (cDen : ℝ) ^ deg * v ^ j :=
              mul_nonneg (pow_nonneg hcDen.le deg) (pow_nonneg hv0 j)
            have hmul := mul_le_mul_of_nonneg_right hbase_le hscale_pos
            have hcast : ((Int.ofNat cDen : Int) : ℝ) = (cDen : ℝ) := by norm_cast
            rw [hcast]
            have hlhs_eq : (coeff : ℝ) * (base : ℝ) ^ i * (cDen : ℝ) ^ (deg - i) * v ^ j =
                (coeff : ℝ) * ((base : ℝ) / (cDen : ℝ)) ^ i * ((cDen : ℝ) ^ deg * v ^ j) := by
              rw [div_pow, hcD_pow]; field_simp [hcDen.ne']
            have hrhs_eq : (cDen : ℝ) ^ deg * ((coeff : ℝ) * c ^ i * v ^ j) =
                (coeff : ℝ) * c ^ i * ((cDen : ℝ) ^ deg * v ^ j) := by ring
            rw [hlhs_eq, hrhs_eq]; exact hmul
          linarith
  have h1 := hgen pTerms (zerosList (deg + 1), true) (length_zerosList _) hok
  rw [evalPoly1_zerosList, zero_add] at h1
  exact h1

/-- **1D Legendre-Dual Soundness (`checkSqrtU1D`):**
If `checkSqrtU1D cert u = true`, then `U_Phi (sqrtPhi cert) τ μ ≤ U_cert`. -/
theorem U_Phi_le_of_sqrtU1D {cert : SqrtSOSCert} {u : SqrtU1DCert}
    (_hcert : checkSqrtSOSCert cert = true) (hu : checkSqrtU1D cert u = true) :
    U_Phi (sqrtPhi cert) ((u.tauNum : ℝ) / (u.tauDen : ℝ)) ((u.muNum : ℝ) / (u.muDen : ℝ)) ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
  unfold checkSqrtU1D at hu
  dsimp only at hu
  split_ifs at hu with hpar hslice
  have hokP : (band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.cDen)
          (band (Nat.blt 0 u.tauDen)
            (band (Nat.blt 0 u.uDen)
              (band (Nat.blt 1 u.deg) (checkSqrtMuBounds u))))))) = true := by
    cases h : band (Nat.blt 0 cert.pDen) _ <;> simp_all
  have hslice_ok : (sqrtSliceVLo u.cLoNum u.cHiNum u.cDen u.deg cert.pTerms).2 = true := by
    cases h : (sqrtSliceVLo u.cLoNum u.cHiNum u.cDen u.deg cert.pTerms).2 <;> simp_all
  obtain ⟨hpDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hmuDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hcDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨htauDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨huDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨_, hmuBnd⟩ := (band_eq_true_iff _ _).mp hokP
  have hpDen_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpDen
  have hmuDen_pos : (0 : ℝ) < (u.muDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hmuDen
  have hcDen_pos : (0 : ℝ) < (u.cDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hcDen
  have htauDen_pos : (0 : ℝ) < (u.tauDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp htauDen
  have huDen_pos : (0 : ℝ) < (u.uDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp huDen
  obtain ⟨hcLo0, hcLo, hcHi⟩ := checkSqrtMuBounds_sound hmuDen_pos hcDen_pos hmuBnd
  unfold U_Phi
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  unfold lorenzObj
  set v := Real.sqrt α
  have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hα.2⟩
  have hv_sq : v ^ 2 = α := Real.sq_sqrt hα.1
  have hnonneg := checkPolyNonneg01_sound hu v hv_mem
  rw [evalPoly1_polyAdd, evalPoly1_polyScale] at hnonneg
  have hslice_le := sqrtSliceVLo_sound u.cLoNum u.cHiNum u.cDen u.deg hcDen_pos cert.pTerms
    hcLo0 hcLo hcHi hv_mem.1 hslice_ok
  have htauu_nn : 0 ≤ ((Int.ofNat u.tauDen * Int.ofNat u.uDen : Int) : ℝ) := by
    rw [Int.cast_mul]
    change 0 ≤ ((u.tauDen : ℤ) : ℝ) * ((u.uDen : ℤ) : ℝ)
    positivity
  have hnonneg' : 0 ≤ ((Int.ofNat u.tauDen * Int.ofNat u.uDen : Int) : ℝ) *
      ((u.cDen : ℝ) ^ u.deg * evalPolyXY cert.pTerms (Real.sqrt (1 - (u.muNum : ℝ) / (u.muDen : ℝ))) v) +
      evalPoly1
        [withInt (intPow (Int.ofNat u.cDen) u.deg * Int.ofNat cert.pDen * Int.ofNat u.tauDen * u.uNum) id,
         0,
         withInt (-(intPow (Int.ofNat u.cDen) u.deg * Int.ofNat cert.pDen *
           (Int.ofNat u.tauDen - u.tauNum) * Int.ofNat u.uDen)) id] v :=
    le_trans hnonneg (add_le_add (mul_le_mul_of_nonneg_left hslice_le htauu_nn) le_rfl)
  simp only [evalPoly1, withInt_eq, id, mul_zero, add_zero, zero_add, Int.cast_mul, Int.cast_neg,
    Int.cast_sub, Int.cast_zero, intPow_cast] at hnonneg'
  have hcast_c : ((Int.ofNat u.cDen : Int) : ℝ) = (u.cDen : ℝ) := by norm_cast
  have hcast_p : ((Int.ofNat cert.pDen : Int) : ℝ) = (cert.pDen : ℝ) := by norm_cast
  have hcast_t : ((Int.ofNat u.tauDen : Int) : ℝ) = (u.tauDen : ℝ) := by norm_cast
  have hcast_u : ((Int.ofNat u.uDen : Int) : ℝ) = (u.uDen : ℝ) := by norm_cast
  simp only [hcast_c, hcast_p, hcast_t, hcast_u] at hnonneg'
  have hS_pos : (0 : ℝ) < (u.cDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uDen : ℝ) := by
    positivity
  have hP_le : (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α -
      evalSqrtAB cert.pTerms cert.pDen (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
    unfold evalSqrtAB
    have hdiff : ((u.uNum : ℝ) / (u.uDen : ℝ) +
        evalPolyXY cert.pTerms (Real.sqrt (1 - (u.muNum : ℝ) / (u.muDen : ℝ))) v / (cert.pDen : ℝ) -
        (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α) *
        ((u.cDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uDen : ℝ)) =
        (u.tauDen : ℝ) * (u.uDen : ℝ) *
          ((u.cDen : ℝ) ^ u.deg * evalPolyXY cert.pTerms (Real.sqrt (1 - (u.muNum : ℝ) / (u.muDen : ℝ))) v) +
        ((u.cDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uNum : ℝ) +
          v * (v * -((u.cDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * ((u.tauDen : ℝ) - (u.tauNum : ℝ)) *
            (u.uDen : ℝ)))) := by
      rw [← hv_sq]
      field_simp [hpDen_pos.ne', htauDen_pos.ne', huDen_pos.ne']
      ring
    have h0 : 0 ≤ (u.uNum : ℝ) / (u.uDen : ℝ) +
        evalPolyXY cert.pTerms (Real.sqrt (1 - (u.muNum : ℝ) / (u.muDen : ℝ))) v / (cert.pDen : ℝ) -
        (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α :=
      nonneg_of_mul_nonneg_left (by rw [hdiff]; exact hnonneg') hS_pos
    linarith
  have hΦ_ge : evalSqrtAB cert.pTerms cert.pDen (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α ≤
      sqrtPhi cert (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α := le_max_left _ _
  linarith

/-- **Direct 1-Function Lorenz Bound from `SqrtIdealSOS` + `SqrtU1D`:**
For any `0 ≤ r' ≤ cert.rNum / cert.rDen` and any `[0, 1]`-valued `h` with `E[h] ≤ μ ≤ 1`,
`E[(T_{r'} h - τ)_+] ≤ U_cert`. -/
theorem lorenz_one_func_of_sqrtIdealSOS {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cert : SqrtSOSCert} {u : SqrtU1DCert}
    (hcert : checkSqrtSOSCert cert = true) (hu : checkSqrtU1D cert u = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ (cert.rNum : ℝ) / (cert.rDen : ℝ))
    {h : (ι → Bool) → ℝ} (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hEh : QStab.E h ≤ (u.muNum : ℝ) / (u.muDen : ℝ))
    (hmu1 : (u.muNum : ℝ) / (u.muDen : ℝ) ≤ 1) :
    QStab.E (fun x => max (QStab.T r' h x - (u.tauNum : ℝ) / (u.tauDen : ℝ)) 0) ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
  have hvalid := twoPointValid_of_sqrtIdealSOS hcert
  have hr1 : (cert.rNum : ℝ) / (cert.rDen : ℝ) ≤ 1 := by
    unfold checkSqrtSOSCert at hcert
    dsimp only at hcert
    split_ifs at hcert with hpar
    have hokP : (band (Nat.blt 0 cert.rDen)
        (band (intNonneg cert.rNum)
          (band (intLe cert.rNum (Int.ofNat cert.rDen))
            (band (Nat.blt 0 cert.pDen)
              (band (Nat.blt 0 cert.lhsScale)
                (checkSqrtCorners cert.pDen cert.pTerms)))))) = true := by
      cases h0 : band (Nat.blt 0 cert.rDen) _ <;> simp_all
    obtain ⟨hrDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
    obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
    obtain ⟨hrNum1, _⟩ := (band_eq_true_iff _ _).mp hokP
    have hrDen_pos : (0 : ℝ) < (cert.rDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hrDen
    exact (div_le_one hrDen_pos).mpr (by simpa using intLe_sound hrNum1)
  exact (lorenz_one_func_box hr'0 hrr hr1 hvalid hh hEh hmu1 _).trans
    (U_Phi_le_of_sqrtU1D hcert hu)

/-! ## 7. Fast GMP `Quad4` Mod-Ideal Kronecker Soundness (`SqrtSOSCertKron`) -/

section SqrtKronSound

private lemma s_int_add_eq (a b : Int) : a.add b = a + b := rfl
private lemma s_int_sub_eq (a b : Int) : a.sub b = a - b := rfl
private lemma s_int_mul_eq (a b : Int) : a.mul b = a * b := rfl
private lemma s_int_neg_eq (a : Int) : a.neg = -a := rfl
private lemma s_nat_mul_eq (a b : Nat) : a.mul b = a * b := rfl
private lemma s_nat_mod_eq (a b : Nat) : a.mod b = a % b := rfl
private lemma s_nat_shiftLeft_eq (a s : Nat) : a.shiftLeft s = a * 2 ^ s := Nat.shiftLeft_eq a s
private lemma s_ble_eq_true (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by
  simp [Nat.ble_eq]

/-- Formal 4-component element `p00 + p10 w_u + p01 w_v + p11 w_u w_v` in
`ℤ[s_u, d_u, s_v, d_v][w_u, w_v] / ⟨w_u² - (d_u² - 2 s_u w_u), w_v² - (d_v² - 2 s_v w_v)⟩`.
Variables in `MvPolynomial (Fin 4) ℤ` are `X 0 = s_u, X 1 = d_u, X 2 = s_v, X 3 = d_v`. -/
structure QuadMv4 where
  p00 : MvPolynomial (Fin 4) ℤ
  p10 : MvPolynomial (Fin 4) ℤ
  p01 : MvPolynomial (Fin 4) ℤ
  p11 : MvPolynomial (Fin 4) ℤ

noncomputable def qMvZero : QuadMv4 := ⟨0, 0, 0, 0⟩

noncomputable def qMvAdd (a b : QuadMv4) : QuadMv4 :=
  ⟨a.p00 + b.p00, a.p10 + b.p10, a.p01 + b.p01, a.p11 + b.p11⟩

noncomputable def qMvScale (c : ℤ) (a : QuadMv4) : QuadMv4 :=
  ⟨MvPolynomial.C c * a.p00, MvPolynomial.C c * a.p10,
   MvPolynomial.C c * a.p01, MvPolynomial.C c * a.p11⟩

/-- Multiply `(a0 + a1 w_u)(b0 + b1 w_u)` mod `w_u² = X₁² - 2 X₀ w_u`. -/
noncomputable def mulWuMv (a0 a1 b0 b1 : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial (Fin 4) ℤ × MvPolynomial (Fin 4) ℤ :=
  let p11 := a1 * b1
  (a0 * b0 + MvPolynomial.X 1 ^ 2 * p11,
   a0 * b1 + a1 * b0 - MvPolynomial.C 2 * MvPolynomial.X 0 * p11)

/-- Multiply two `QuadMv4` elements modulo `I = ⟨w_u² - (X₁² - 2 X₀ w_u), w_v² - (X₃² - 2 X₂ w_v)⟩`. -/
noncomputable def qMvMul (a b : QuadMv4) : QuadMv4 :=
  let (p00_0, p00_1) := mulWuMv a.p00 a.p10 b.p00 b.p10
  let (p11_0, p11_1) := mulWuMv a.p01 a.p11 b.p01 b.p11
  let (p01_0, p01_1) := mulWuMv a.p00 a.p10 b.p01 b.p11
  let (p10_0, p10_1) := mulWuMv a.p01 a.p11 b.p00 b.p10
  ⟨p00_0 + MvPolynomial.X 3 ^ 2 * p11_0,
   p00_1 + MvPolynomial.X 3 ^ 2 * p11_1,
   p01_0 + p10_0 - MvPolynomial.C 2 * MvPolynomial.X 2 * p11_0,
   p01_1 + p10_1 - MvPolynomial.C 2 * MvPolynomial.X 2 * p11_1⟩

/-- Negation of `(d_u, d_v)` (variables `1` and `3`) as an algebra endomorphism on `MvPolynomial (Fin 4) ℤ`. -/
noncomputable def flipD : MvPolynomial (Fin 4) ℤ →ₐ[ℤ] MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1, MvPolynomial.X 2, -MvPolynomial.X 3]

noncomputable def qMvFlipD (a : QuadMv4) : QuadMv4 :=
  ⟨flipD a.p00, flipD a.p10, flipD a.p01, flipD a.p11⟩

/-- Real evaluation of a `QuadMv4` at `(su, du, sv, dv, wu, wv)`. -/
noncomputable def qMvEvalReal (su du sv dv wu wv : ℝ) (a : QuadMv4) : ℝ :=
  let v : Fin 4 → ℝ := ![su, du, sv, dv]
  MvPolynomial.aeval v a.p00 +
  MvPolynomial.aeval v a.p10 * wu +
  MvPolynomial.aeval v a.p01 * wv +
  MvPolynomial.aeval v a.p11 * wu * wv

/-- 4D Kronecker evaluation of a `QuadMv4` into `Quad4`. -/
noncomputable def qMvEvalKron (D B : Nat) (a : QuadMv4) : Quad4 :=
  ⟨MvPolynomial.aeval (kronPt4 D B) a.p00,
   MvPolynomial.aeval (kronPt4 D B) a.p10,
   MvPolynomial.aeval (kronPt4 D B) a.p01,
   MvPolynomial.aeval (kronPt4 D B) a.p11⟩

/-- Weighted total-degree bound on `QuadMv4`: `deg(p00) ≤ D`, `deg(p10)+1 ≤ D`, `deg(p01)+1 ≤ D`, `deg(p11)+2 ≤ D`. -/
def HasQuadDeg (D : Nat) (a : QuadMv4) : Prop :=
  (∀ m ∈ a.p00.support, m 0 + m 1 + m 2 + m 3 ≤ D) ∧
  (∀ m ∈ a.p10.support, m 0 + m 1 + m 2 + m 3 + 1 ≤ D) ∧
  (∀ m ∈ a.p01.support, m 0 + m 1 + m 2 + m 3 + 1 ≤ D) ∧
  (∀ m ∈ a.p11.support, m 0 + m 1 + m 2 + m 3 + 2 ≤ D)

/-- Combined `L_1` norm of all 4 components of `QuadMv4`. -/
noncomputable def qMvL1 (a : QuadMv4) : Nat :=
  l1Norm4 a.p00 + l1Norm4 a.p10 + l1Norm4 a.p01 + l1Norm4 a.p11

private theorem flipD_C (c : ℤ) : flipD (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [flipD]

private theorem flipD_X0 : flipD (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [flipD]
private theorem flipD_X1 : flipD (MvPolynomial.X 1) = -MvPolynomial.X 1 := by simp [flipD]
private theorem flipD_X2 : flipD (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [flipD]
private theorem flipD_X3 : flipD (MvPolynomial.X 3) = -MvPolynomial.X 3 := by simp [flipD]

private theorem aeval_real_flipD (su du sv dv : ℝ) (f : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.aeval (![su, du, sv, dv] : Fin 4 → ℝ) (flipD f) =
      MvPolynomial.aeval (![su, -du, sv, -dv] : Fin 4 → ℝ) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [flipD]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1; fin_cases i <;> simp [flipD]

private theorem qMvEvalReal_flipD (su du sv dv wu wv : ℝ) (a : QuadMv4) :
    qMvEvalReal su du sv dv wu wv (qMvFlipD a) = qMvEvalReal su (-du) sv (-dv) wu wv a := by
  simp only [qMvEvalReal, qMvFlipD, aeval_real_flipD]

private theorem qMvEvalReal_add (su du sv dv wu wv : ℝ) (a b : QuadMv4) :
    qMvEvalReal su du sv dv wu wv (qMvAdd a b) =
      qMvEvalReal su du sv dv wu wv a + qMvEvalReal su du sv dv wu wv b := by
  simp only [qMvEvalReal, qMvAdd, map_add]; ring

private theorem qMvEvalReal_scale (su du sv dv wu wv : ℝ) (c : ℤ) (a : QuadMv4) :
    qMvEvalReal su du sv dv wu wv (qMvScale c a) =
      (c : ℝ) * qMvEvalReal su du sv dv wu wv a := by
  have hC : ∀ z : ℤ, MvPolynomial.aeval (![su, du, sv, dv] : Fin 4 → ℝ) (MvPolynomial.C z) = (z : ℝ) :=
    fun z => by simp
  simp only [qMvEvalReal, qMvScale, map_mul, hC]; ring

private theorem qMvEvalReal_mul {su du sv dv wu wv : ℝ}
    (hwu : wu ^ 2 = du ^ 2 - 2 * su * wu) (hwv : wv ^ 2 = dv ^ 2 - 2 * sv * wv)
    (a b : QuadMv4) :
    qMvEvalReal su du sv dv wu wv (qMvMul a b) =
      qMvEvalReal su du sv dv wu wv a * qMvEvalReal su du sv dv wu wv b := by
  unfold qMvEvalReal qMvMul mulWuMv
  dsimp only
  set v : Fin 4 → ℝ := ![su, du, sv, dv]
  have hC2 : MvPolynomial.aeval v (MvPolynomial.C (2 : ℤ)) = (2 : ℝ) := by simp
  have hX0 : MvPolynomial.aeval v (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) = su := by simp [v]
  have hX1 : MvPolynomial.aeval v (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) = du := by simp [v]
  have hX2 : MvPolynomial.aeval v (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℤ) = sv := by simp [v]
  have hX3 : MvPolynomial.aeval v (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℤ) = dv := by simp [v]
  simp only [map_add, map_sub, map_mul, map_pow, hC2, hX0, hX1, hX2, hX3]
  set a00 := MvPolynomial.aeval v a.p00
  set a10 := MvPolynomial.aeval v a.p10
  set a01 := MvPolynomial.aeval v a.p01
  set a11 := MvPolynomial.aeval v a.p11
  set b00 := MvPolynomial.aeval v b.p00
  set b10 := MvPolynomial.aeval v b.p10
  set b01 := MvPolynomial.aeval v b.p01
  set b11 := MvPolynomial.aeval v b.p11
  linear_combination
    -(a10 * b10 + (a10 * b11 + a11 * b10) * wv + a11 * b11 * dv ^ 2 - 2 * sv * a11 * b11 * wv) * hwu
    -(a01 * b01 + (a01 * b11 + a11 * b01) * wu + a11 * b11 * wu ^ 2) * hwv

private theorem qMvFlipD_add (a b : QuadMv4) :
    qMvFlipD (qMvAdd a b) = qMvAdd (qMvFlipD a) (qMvFlipD b) := by
  simp [qMvFlipD, qMvAdd, map_add]

private theorem qMvFlipD_scale (c : ℤ) (a : QuadMv4) :
    qMvFlipD (qMvScale c a) = qMvScale c (qMvFlipD a) := by
  simp [qMvFlipD, qMvScale, map_mul, flipD_C]

private theorem mulWuMv_flipD (a0 a1 b0 b1 : MvPolynomial (Fin 4) ℤ) :
    let (r0, r1) := mulWuMv a0 a1 b0 b1
    (flipD r0, flipD r1) = mulWuMv (flipD a0) (flipD a1) (flipD b0) (flipD b1) := by
  unfold mulWuMv
  dsimp only
  refine Prod.ext ?_ ?_ <;>
    simp only [map_add, map_sub, map_mul, map_pow, flipD_C, flipD_X0, flipD_X1, neg_sq]

private theorem qMvFlipD_mul (a b : QuadMv4) :
    qMvFlipD (qMvMul a b) = qMvMul (qMvFlipD a) (qMvFlipD b) := by
  unfold qMvFlipD qMvMul mulWuMv
  dsimp only
  congr 1 <;>
    simp only [map_add, map_sub, map_mul, map_pow, flipD_C, flipD_X0, flipD_X1, flipD_X2, flipD_X3, neg_sq]

private theorem mulWuKron_eq (D B : Nat) (a0 a1 b0 b1 : MvPolynomial (Fin 4) ℤ) :
    let (r0, r1) := mulWuMv a0 a1 b0 b1
    mulWuKron B (D + 1) (MvPolynomial.aeval (kronPt4 D B) a0) (MvPolynomial.aeval (kronPt4 D B) a1)
      (MvPolynomial.aeval (kronPt4 D B) b0) (MvPolynomial.aeval (kronPt4 D B) b1) =
    (MvPolynomial.aeval (kronPt4 D B) r0, MvPolynomial.aeval (kronPt4 D B) r1) := by
  unfold mulWuMv mulWuKron
  dsimp only
  simp only [withInt_eq, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    s_int_add_eq, s_int_sub_eq, s_int_mul_eq, intShiftLeft_eq, s_nat_mul_eq]
  have hC2 : MvPolynomial.aeval (kronPt4 D B) (MvPolynomial.C (2 : ℤ)) = 2 := by simp
  have hk0 : kronPt4 D B 0 = (2 : ℤ) ^ B := by simp [kronPt4]
  have hk1 : kronPt4 D B 1 = (2 : ℤ) ^ (B * (D + 1)) := by simp [kronPt4]
  rw [hC2, hk0, hk1]
  refine Prod.ext ?_ ?_
  · dsimp only; rw [← pow_mul]; congr 1
    have hexp : 2 * B * (D + 1) = B * (D + 1) * 2 := by ring
    rw [hexp]; ring
  · dsimp only; ring

private theorem qMvEvalKron_add (D B : Nat) (a b : QuadMv4) :
    q4Add (qMvEvalKron D B a) (qMvEvalKron D B b) = qMvEvalKron D B (qMvAdd a b) := by
  simp [q4Add, qMvEvalKron, qMvAdd, withInt_eq, s_int_add_eq, map_add]

private theorem qMvEvalKron_scale (D B : Nat) (c : ℤ) (a : QuadMv4) :
    q4Scale c (qMvEvalKron D B a) = qMvEvalKron D B (qMvScale c a) := by
  have hC : MvPolynomial.aeval (kronPt4 D B) (MvPolynomial.C c) = c := by simp
  simp [q4Scale, qMvEvalKron, qMvScale, withInt_eq, s_int_mul_eq, map_mul, hC]

private theorem qMvEvalKron_mul (D B : Nat) (a b : QuadMv4) :
    q4Mul B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1))
      (qMvEvalKron D B a) (qMvEvalKron D B b) = qMvEvalKron D B (qMvMul a b) := by
  unfold q4Mul qMvEvalKron qMvMul
  dsimp only
  have h00 := mulWuKron_eq D B a.p00 a.p10 b.p00 b.p10
  have h11 := mulWuKron_eq D B a.p01 a.p11 b.p01 b.p11
  have h01 := mulWuKron_eq D B a.p00 a.p10 b.p01 b.p11
  have h10 := mulWuKron_eq D B a.p01 a.p11 b.p00 b.p10
  dsimp only at h00 h11 h01 h10
  rw [h00, h11, h01, h10]
  dsimp only
  have hC2 : MvPolynomial.aeval (kronPt4 D B) (MvPolynomial.C (2 : ℤ)) = 2 := by simp
  have hk2 : kronPt4 D B 2 = (2 : ℤ) ^ (B * ((D + 1) * (D + 1))) := by
    simp only [kronPt4, Fin.val_two]; congr 1; ring
  have hk3 : kronPt4 D B 3 = (2 : ℤ) ^ (B * (((D + 1) * (D + 1)) * (D + 1))) := by
    have hv : (3 : Fin 4).val = 3 := rfl
    simp only [kronPt4, hv]; congr 1; ring
  simp only [withInt_eq, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    hC2, hk2, hk3, s_int_add_eq, s_int_sub_eq, s_int_mul_eq, intShiftLeft_eq, s_nat_mul_eq]
  have hexp3 : 2 * B * ((D + 1) * (D + 1) * (D + 1)) = B * ((D + 1) * (D + 1) * (D + 1)) * 2 := by ring
  congr 1 <;> (try rw [← pow_mul]) <;> (try rw [hexp3]) <;> ring

private theorem qMvEvalKron_sq (D B : Nat) (a : QuadMv4) :
    q4Sq B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1))
      (qMvEvalKron D B a) = qMvEvalKron D B (qMvMul a a) := by
  have h := qMvEvalKron_mul D B a a
  rw [← h]
  unfold q4Sq q4Mul mulWuKron
  dsimp only
  simp only [withInt_eq, s_int_add_eq, s_int_sub_eq, s_int_mul_eq, intShiftLeft_eq]
  congr 1 <;> ring

/-! ### Degree & `L_1` Bounds for `QuadMv4` -/

private theorem hasTotDeg4_X (i : Fin 4) : HasTotDeg4 1 (MvPolynomial.X i : MvPolynomial (Fin 4) ℤ) := by
  intro m hm
  rw [MvPolynomial.X, MvPolynomial.support_monomial] at hm
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hm
  subst hm
  fin_cases i <;> simp [Finsupp.single_apply]

private theorem hasTotDeg4_X_sq (i : Fin 4) : HasTotDeg4 2 (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) ℤ) := by
  rw [sq]; exact hasTotDeg4_mul (hasTotDeg4_X i) (hasTotDeg4_X i)

private theorem l1Norm4_X (i : Fin 4) : l1Norm4 (MvPolynomial.X i : MvPolynomial (Fin 4) ℤ) = 1 := by
  rw [MvPolynomial.X, l1Norm4_monomial]; rfl

private theorem l1Norm4_X_sq (i : Fin 4) : l1Norm4 (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) ℤ) ≤ 1 := by
  rw [sq]; exact (l1Norm4_mul_le _ _).trans (by rw [l1Norm4_X])

private theorem hasQuadDeg_zero (D : Nat) : HasQuadDeg D qMvZero :=
  ⟨fun _ h => by simp [qMvZero] at h, fun _ h => by simp [qMvZero] at h,
   fun _ h => by simp [qMvZero] at h, fun _ h => by simp [qMvZero] at h⟩

private theorem hasQuadDeg_mono {D1 D2 : Nat} {a : QuadMv4} (h : HasQuadDeg D1 a) (hle : D1 ≤ D2) :
    HasQuadDeg D2 a :=
  ⟨fun m hm => le_trans (h.1 m hm) hle, fun m hm => le_trans (h.2.1 m hm) hle,
   fun m hm => le_trans (h.2.2.1 m hm) hle, fun m hm => le_trans (h.2.2.2 m hm) hle⟩

private theorem hasQuadDeg_add {D : Nat} {a b : QuadMv4}
    (ha : HasQuadDeg D a) (hb : HasQuadDeg D b) : HasQuadDeg D (qMvAdd a b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro m hm
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h; exacts [ha.1 m h, hb.1 m h]
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h; exacts [ha.2.1 m h, hb.2.1 m h]
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h; exacts [ha.2.2.1 m h, hb.2.2.1 m h]
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h; exacts [ha.2.2.2 m h, hb.2.2.2 m h]

private theorem hasQuadDeg_scale {D : Nat} (c : ℤ) {a : QuadMv4} (ha : HasQuadDeg D a) :
    HasQuadDeg D (qMvScale c a) := by
  have step : ∀ {f : MvPolynomial (Fin 4) ℤ} {k : Nat},
      (∀ m ∈ f.support, m 0 + m 1 + m 2 + m 3 + k ≤ D) →
      ∀ m ∈ (MvPolynomial.C c * f).support, m 0 + m 1 + m 2 + m 3 + k ≤ D := by
    intro f k hf m hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m1, hm1, m2, hm2, rfl⟩
    have hm1_0 : m1 0 + m1 1 + m1 2 + m1 3 = 0 := by have := hasTotDeg4_C 0 c m1 hm1; omega
    have hm2_d := hf m2 hm2
    simp only [Finsupp.coe_add, Pi.add_apply]; omega
  exact ⟨fun m hm => by simpa using step (k := 0) (by simpa using ha.1) m hm,
         step ha.2.1, step ha.2.2.1, step ha.2.2.2⟩

private theorem hasTotDeg4_flipD {D : Nat} {f : MvPolynomial (Fin 4) ℤ} (hf : HasTotDeg4 D f) :
    HasTotDeg4 D (flipD f) := by
  have hmon : ∀ (m : Fin 4 →₀ ℕ) (c : ℤ),
      m 0 + m 1 + m 2 + m 3 ≤ D →
      HasTotDeg4 D (flipD (MvPolynomial.monomial m c)) := by
    intro m c hmd
    have heq : MvPolynomial.monomial m c =
        MvPolynomial.C c * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
          MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) := by
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
        MvPolynomial.C_mul_monomial, mul_one]
      refine congrArg (fun k => MvPolynomial.monomial k c) ?_
      ext i; fin_cases i <;> simp
    rw [heq, map_mul, flipD_C, map_mul, map_mul, map_mul,
        map_pow, map_pow, map_pow, map_pow, flipD_X0, flipD_X1, flipD_X2, flipD_X3]
    have hneg1 : (-MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ m 1 =
        MvPolynomial.C ((-1 : ℤ) ^ m 1) * MvPolynomial.X 1 ^ m 1 := by
      rw [neg_pow, map_pow, map_neg, MvPolynomial.C_1]
    have hneg3 : (-MvPolynomial.X 3 : MvPolynomial (Fin 4) ℤ) ^ m 3 =
        MvPolynomial.C ((-1 : ℤ) ^ m 3) * MvPolynomial.X 3 ^ m 3 := by
      rw [neg_pow, map_pow, map_neg, MvPolynomial.C_1]
    rw [hneg1, hneg3]
    have hxm : MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3 =
        MvPolynomial.monomial m (1 : ℤ) := by
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
      refine congrArg (fun k => MvPolynomial.monomial k (1 : ℤ)) ?_
      ext i; fin_cases i <;> simp
    have hdeg_m : HasTotDeg4 D (MvPolynomial.C (c * (-1 : ℤ) ^ m 1 * (-1 : ℤ) ^ m 3) * MvPolynomial.monomial m (1 : ℤ)) := by
      refine hasTotDeg4_smul_C _ fun k hk => ?_
      have hk' := MvPolynomial.support_monomial_subset hk
      simp only [Finset.mem_singleton] at hk'
      subst hk'; exact hmd
    convert hdeg_m using 1
    rw [← hxm]; simp only [map_mul]; ring
  rw [MvPolynomial.as_sum f, map_sum]
  have hsum : ∀ (S : Finset (Fin 4 →₀ ℕ)), (∀ m ∈ S, m 0 + m 1 + m 2 + m 3 ≤ D) →
      HasTotDeg4 D (∑ m ∈ S, flipD (MvPolynomial.monomial m (f.coeff m))) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simpa using hasTotDeg4_zero D
    | insert m s hms ih =>
      rw [Finset.sum_insert hms]
      exact hasTotDeg4_add (hmon m _ (hS m (Finset.mem_insert_self m s)))
        (ih fun m' hm' => hS m' (Finset.mem_insert_of_mem hm'))
  exact hsum f.support hf

private theorem l1Norm4_flipD (f : MvPolynomial (Fin 4) ℤ) :
    l1Norm4 (flipD f) ≤ l1Norm4 f := by
  have hmon : ∀ (m : Fin 4 →₀ ℕ) (c : ℤ),
      l1Norm4 (flipD (MvPolynomial.monomial m c)) ≤ c.natAbs := by
    intro m c
    have heq : MvPolynomial.monomial m c =
        MvPolynomial.C c * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
          MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) := by
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
        MvPolynomial.C_mul_monomial, mul_one]
      refine congrArg (fun k => MvPolynomial.monomial k c) ?_
      ext i; fin_cases i <;> simp
    rw [heq, map_mul, flipD_C, map_mul, map_mul, map_mul,
        map_pow, map_pow, map_pow, map_pow, flipD_X0, flipD_X1, flipD_X2, flipD_X3]
    have hneg1 : (-MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ m 1 =
        MvPolynomial.C ((-1 : ℤ) ^ m 1) * MvPolynomial.X 1 ^ m 1 := by
      rw [neg_pow, map_pow, map_neg, MvPolynomial.C_1]
    have hneg3 : (-MvPolynomial.X 3 : MvPolynomial (Fin 4) ℤ) ^ m 3 =
        MvPolynomial.C ((-1 : ℤ) ^ m 3) * MvPolynomial.X 3 ^ m 3 := by
      rw [neg_pow, map_pow, map_neg, MvPolynomial.C_1]
    rw [hneg1, hneg3]
    have hprod : MvPolynomial.C c * (MvPolynomial.X 0 ^ m 0 * (MvPolynomial.C ((-1 : ℤ) ^ m 1) * MvPolynomial.X 1 ^ m 1) *
          MvPolynomial.X 2 ^ m 2 * (MvPolynomial.C ((-1 : ℤ) ^ m 3) * MvPolynomial.X 3 ^ m 3)) =
        MvPolynomial.monomial m (c * (-1) ^ m 1 * (-1) ^ m 3) := by
      have hxm : MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3 =
          MvPolynomial.monomial m (1 : ℤ) := by
        simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
        refine congrArg (fun k => MvPolynomial.monomial k (1 : ℤ)) ?_
        ext i; fin_cases i <;> simp
      have hCmul : MvPolynomial.C (c * (-1) ^ m 1 * (-1) ^ m 3) * MvPolynomial.monomial m (1 : ℤ) =
          MvPolynomial.monomial m (c * (-1) ^ m 1 * (-1) ^ m 3) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [← hCmul, ← hxm]; simp only [map_mul]; ring
    rw [hprod, l1Norm4_monomial, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    simp
  have hf : flipD f = ∑ m ∈ f.support, flipD (MvPolynomial.monomial m (f.coeff m)) := by
    conv_lhs => rw [MvPolynomial.as_sum f]; rw [map_sum]
  rw [hf]
  have hsum : ∀ (S : Finset (Fin 4 →₀ ℕ)),
      l1Norm4 (∑ m ∈ S, flipD (MvPolynomial.monomial m (f.coeff m))) ≤ ∑ m ∈ S, (f.coeff m).natAbs := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [l1Norm4_zero]
    | insert m s hms ih =>
      rw [Finset.sum_insert hms, Finset.sum_insert hms]
      exact (l1Norm4_add_le _ _).trans (Nat.add_le_add (hmon m _) ih)
  exact hsum f.support

private theorem hasQuadDeg_flipD {D : Nat} {a : QuadMv4} (ha : HasQuadDeg D a) :
    HasQuadDeg D (qMvFlipD a) := by
  have step : ∀ {f : MvPolynomial (Fin 4) ℤ} {k : Nat},
      (∀ m ∈ f.support, m 0 + m 1 + m 2 + m 3 + k ≤ D) →
      ∀ m ∈ (flipD f).support, m 0 + m 1 + m 2 + m 3 + k ≤ D := by
    intro f k hf
    by_cases hk : k ≤ D
    · have hf' : HasTotDeg4 (D - k) f := fun m hm => by have := hf m hm; omega
      have hfd := hasTotDeg4_flipD hf'
      intro m hm; have := hfd m hm; omega
    · have hf0 : f = 0 := by
        ext m; rw [MvPolynomial.coeff_zero]
        by_contra hne
        have := hf m (MvPolynomial.mem_support_iff.mpr hne); omega
      subst hf0; simp
  exact ⟨hasTotDeg4_flipD ha.1, step ha.2.1, step ha.2.2.1, step ha.2.2.2⟩

private theorem qMvL1_flipD (a : QuadMv4) : qMvL1 (qMvFlipD a) ≤ qMvL1 a := by
  unfold qMvL1 qMvFlipD; dsimp only
  have h0 := l1Norm4_flipD a.p00
  have h1 := l1Norm4_flipD a.p10
  have h2 := l1Norm4_flipD a.p01
  have h3 := l1Norm4_flipD a.p11
  omega

private theorem qMvL1_add (a b : QuadMv4) : qMvL1 (qMvAdd a b) ≤ qMvL1 a + qMvL1 b := by
  unfold qMvL1 qMvAdd; dsimp only
  have h0 := l1Norm4_add_le a.p00 b.p00
  have h1 := l1Norm4_add_le a.p10 b.p10
  have h2 := l1Norm4_add_le a.p01 b.p01
  have h3 := l1Norm4_add_le a.p11 b.p11
  omega

private theorem qMvL1_scale (c : ℤ) (a : QuadMv4) : qMvL1 (qMvScale c a) ≤ c.natAbs * qMvL1 a := by
  unfold qMvL1 qMvScale
  have h0 := (l1Norm4_mul_le (MvPolynomial.C c) a.p00).trans (by rw [l1Norm4_C])
  have h1 := (l1Norm4_mul_le (MvPolynomial.C c) a.p10).trans (by rw [l1Norm4_C])
  have h2 := (l1Norm4_mul_le (MvPolynomial.C c) a.p01).trans (by rw [l1Norm4_C])
  have h3 := (l1Norm4_mul_le (MvPolynomial.C c) a.p11).trans (by rw [l1Norm4_C])
  calc l1Norm4 (MvPolynomial.C c * a.p00) + l1Norm4 (MvPolynomial.C c * a.p10) +
        l1Norm4 (MvPolynomial.C c * a.p01) + l1Norm4 (MvPolynomial.C c * a.p11)
      ≤ c.natAbs * l1Norm4 a.p00 + c.natAbs * l1Norm4 a.p10 +
        c.natAbs * l1Norm4 a.p01 + c.natAbs * l1Norm4 a.p11 := by omega
    _ = c.natAbs * (l1Norm4 a.p00 + l1Norm4 a.p10 + l1Norm4 a.p01 + l1Norm4 a.p11) := by ring

private theorem mulWuMv_l1 (a0 a1 b0 b1 : MvPolynomial (Fin 4) ℤ) :
    let (r0, r1) := mulWuMv a0 a1 b0 b1
    l1Norm4 r0 + l1Norm4 r1 ≤ 3 * (l1Norm4 a0 + l1Norm4 a1) * (l1Norm4 b0 + l1Norm4 b1) := by
  unfold mulWuMv; dsimp only
  have h00 := l1Norm4_mul_le a0 b0
  have h11 := l1Norm4_mul_le a1 b1
  have h01 := l1Norm4_mul_le a0 b1
  have h10 := l1Norm4_mul_le a1 b0
  have hx1 : l1Norm4 (MvPolynomial.X 1 ^ 2 * (a1 * b1)) ≤ l1Norm4 a1 * l1Norm4 b1 := by
    calc l1Norm4 (MvPolynomial.X 1 ^ 2 * (a1 * b1))
        ≤ l1Norm4 (MvPolynomial.X 1 ^ 2) * l1Norm4 (a1 * b1) := l1Norm4_mul_le _ _
      _ ≤ 1 * (l1Norm4 a1 * l1Norm4 b1) := Nat.mul_le_mul (l1Norm4_X_sq 1) h11
      _ = l1Norm4 a1 * l1Norm4 b1 := one_mul _
  have hx0 : l1Norm4 (MvPolynomial.C (2 : ℤ) * MvPolynomial.X 0 * (a1 * b1)) ≤ 2 * (l1Norm4 a1 * l1Norm4 b1) := by
    have h2x : l1Norm4 (MvPolynomial.C (2 : ℤ) * MvPolynomial.X 0) ≤ 2 := by
      refine (l1Norm4_mul_le _ _).trans ?_
      rw [l1Norm4_C, l1Norm4_X]; simp
    exact (l1Norm4_mul_le _ _).trans (Nat.mul_le_mul h2x h11)
  have hr0 := (l1Norm4_add_le (a0 * b0) (MvPolynomial.X 1 ^ 2 * (a1 * b1))).trans (Nat.add_le_add h00 hx1)
  have hr1 : l1Norm4 (a0 * b1 + a1 * b0 - MvPolynomial.C 2 * MvPolynomial.X 0 * (a1 * b1)) ≤
      l1Norm4 a0 * l1Norm4 b1 + l1Norm4 a1 * l1Norm4 b0 + 2 * (l1Norm4 a1 * l1Norm4 b1) :=
    (l1Norm4_sub_le _ _).trans (Nat.add_le_add ((l1Norm4_add_le _ _).trans (Nat.add_le_add h01 h10)) hx0)
  nlinarith

private theorem qMvL1_mul (a b : QuadMv4) :
    qMvL1 (qMvMul a b) ≤ 9 * qMvL1 a * qMvL1 b := by
  unfold qMvL1 qMvMul; dsimp only
  set p00 := mulWuMv a.p00 a.p10 b.p00 b.p10
  set p11 := mulWuMv a.p01 a.p11 b.p01 b.p11
  set p01 := mulWuMv a.p00 a.p10 b.p01 b.p11
  set p10 := mulWuMv a.p01 a.p11 b.p00 b.p10
  have h00 := mulWuMv_l1 a.p00 a.p10 b.p00 b.p10
  have h11 := mulWuMv_l1 a.p01 a.p11 b.p01 b.p11
  have h01 := mulWuMv_l1 a.p00 a.p10 b.p01 b.p11
  have h10 := mulWuMv_l1 a.p01 a.p11 b.p00 b.p10
  have h2x2 : l1Norm4 (MvPolynomial.C (2 : ℤ) * MvPolynomial.X 2) ≤ 2 := by
    refine (l1Norm4_mul_le _ _).trans ?_; rw [l1Norm4_C, l1Norm4_X]; simp
  have s00 := (l1Norm4_add_le p00.1 (MvPolynomial.X 3 ^ 2 * p11.1)).trans
    (Nat.add_le_add_left ((l1Norm4_mul_le _ _).trans (by simpa using Nat.mul_le_mul_right (l1Norm4 p11.1) (l1Norm4_X_sq 3))) _)
  have s10 := (l1Norm4_add_le p00.2 (MvPolynomial.X 3 ^ 2 * p11.2)).trans
    (Nat.add_le_add_left ((l1Norm4_mul_le _ _).trans (by simpa using Nat.mul_le_mul_right (l1Norm4 p11.2) (l1Norm4_X_sq 3))) _)
  have s01 := (l1Norm4_sub_le (p01.1 + p10.1) (MvPolynomial.C 2 * MvPolynomial.X 2 * p11.1)).trans
    (Nat.add_le_add (l1Norm4_add_le _ _) ((l1Norm4_mul_le _ _).trans (Nat.mul_le_mul_right _ h2x2)))
  have s11 := (l1Norm4_sub_le (p01.2 + p10.2) (MvPolynomial.C 2 * MvPolynomial.X 2 * p11.2)).trans
    (Nat.add_le_add (l1Norm4_add_le _ _) ((l1Norm4_mul_le _ _).trans (Nat.mul_le_mul_right _ h2x2)))
  nlinarith

private theorem mulWuMv_deg {d1 d2 : Nat} {a0 a1 b0 b1 : MvPolynomial (Fin 4) ℤ}
    (ha0 : ∀ m ∈ a0.support, m 0 + m 1 + m 2 + m 3 ≤ d1)
    (ha1 : ∀ m ∈ a1.support, m 0 + m 1 + m 2 + m 3 + 1 ≤ d1)
    (hb0 : ∀ m ∈ b0.support, m 0 + m 1 + m 2 + m 3 ≤ d2)
    (hb1 : ∀ m ∈ b1.support, m 0 + m 1 + m 2 + m 3 + 1 ≤ d2) :
    let (r0, r1) := mulWuMv a0 a1 b0 b1
    (∀ m ∈ r0.support, m 0 + m 1 + m 2 + m 3 ≤ d1 + d2) ∧
    (∀ m ∈ r1.support, m 0 + m 1 + m 2 + m 3 + 1 ≤ d1 + d2) := by
  unfold mulWuMv; dsimp only
  have hm11 : ∀ m ∈ (a1 * b1).support, m 0 + m 1 + m 2 + m 3 + 2 ≤ d1 + d2 := by
    intro m hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul a1 b1 hm) with ⟨m1, hm1, m2, hm2, rfl⟩
    have := ha1 m1 hm1; have := hb1 m2 hm2; simp only [Finsupp.coe_add, Pi.add_apply]; omega
  constructor
  · intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hasTotDeg4_mul ha0 hb0 m h
    · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h) with ⟨m1, hm1, m2, hm2, rfl⟩
      have := hasTotDeg4_X_sq 1 m1 hm1; have := hm11 m2 hm2
      simp only [Finsupp.coe_add, Pi.add_apply]; omega
  · intro m hm
    rw [sub_eq_add_neg] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h' | h'
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul a0 b1 h') with ⟨m1, hm1, m2, hm2, rfl⟩
        have := ha0 m1 hm1; have := hb1 m2 hm2; simp only [Finsupp.coe_add, Pi.add_apply]; omega
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul a1 b0 h') with ⟨m1, hm1, m2, hm2, rfl⟩
        have := ha1 m1 hm1; have := hb0 m2 hm2; simp only [Finsupp.coe_add, Pi.add_apply]; omega
    · rw [MvPolynomial.support_neg] at h
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h) with ⟨m1, hm1, m2, hm2, rfl⟩
      have := hasTotDeg4_smul_C 2 (hasTotDeg4_X 0) m1 hm1; have := hm11 m2 hm2
      simp only [Finsupp.coe_add, Pi.add_apply]; omega

private theorem hasQuadDeg_mul {d1 d2 : Nat} {a b : QuadMv4}
    (ha : HasQuadDeg d1 a) (hb : HasQuadDeg d2 b) :
    HasQuadDeg (d1 + d2) (qMvMul a b) := by
  -- Helper: shift bound on `(p01, p11)` by 1 when `d ≥ 1` (else both are `0`!)
  have h11_zero_of_lt : ∀ {d : Nat} {f : MvPolynomial (Fin 4) ℤ} {k : Nat},
      (∀ m ∈ f.support, m 0 + m 1 + m 2 + m 3 + k ≤ d) → d < k → f = 0 := by
    intro d f k hf hlt; ext m; rw [MvPolynomial.coeff_zero]; by_contra hne
    have := hf m (MvPolynomial.mem_support_iff.mpr hne); omega
  unfold qMvMul; dsimp only
  have h00 := mulWuMv_deg ha.1 ha.2.1 hb.1 hb.2.1
  dsimp only at h00
  have h01 : (∀ m ∈ (mulWuMv a.p00 a.p10 b.p01 b.p11).1.support, m 0 + m 1 + m 2 + m 3 + 1 ≤ d1 + d2) ∧
      (∀ m ∈ (mulWuMv a.p00 a.p10 b.p01 b.p11).2.support, m 0 + m 1 + m 2 + m 3 + 2 ≤ d1 + d2) := by
    by_cases hd2 : 1 ≤ d2
    · have := mulWuMv_deg (d1 := d1) (d2 := d2 - 1) ha.1 ha.2.1
        (fun m hm => by have := hb.2.2.1 m hm; omega) (fun m hm => by have := hb.2.2.2 m hm; omega)
      dsimp only at this
      exact ⟨fun m hm => by have := this.1 m hm; omega, fun m hm => by have := this.2 m hm; omega⟩
    · have hb01 : b.p01 = 0 := h11_zero_of_lt hb.2.2.1 (by omega)
      have hb11 : b.p11 = 0 := h11_zero_of_lt hb.2.2.2 (by omega)
      simp [hb01, hb11, mulWuMv]
  have h10 : (∀ m ∈ (mulWuMv a.p01 a.p11 b.p00 b.p10).1.support, m 0 + m 1 + m 2 + m 3 + 1 ≤ d1 + d2) ∧
      (∀ m ∈ (mulWuMv a.p01 a.p11 b.p00 b.p10).2.support, m 0 + m 1 + m 2 + m 3 + 2 ≤ d1 + d2) := by
    by_cases hd1 : 1 ≤ d1
    · have := mulWuMv_deg (d1 := d1 - 1) (d2 := d2)
        (fun m hm => by have := ha.2.2.1 m hm; omega) (fun m hm => by have := ha.2.2.2 m hm; omega)
        hb.1 hb.2.1
      dsimp only at this
      exact ⟨fun m hm => by have := this.1 m hm; omega, fun m hm => by have := this.2 m hm; omega⟩
    · have ha01 : a.p01 = 0 := h11_zero_of_lt ha.2.2.1 (by omega)
      have ha11 : a.p11 = 0 := h11_zero_of_lt ha.2.2.2 (by omega)
      simp [ha01, ha11, mulWuMv]
  have h11 : (∀ m ∈ (mulWuMv a.p01 a.p11 b.p01 b.p11).1.support, m 0 + m 1 + m 2 + m 3 + 2 ≤ d1 + d2) ∧
      (∀ m ∈ (mulWuMv a.p01 a.p11 b.p01 b.p11).2.support, m 0 + m 1 + m 2 + m 3 + 3 ≤ d1 + d2) := by
    by_cases hd : 1 ≤ d1 ∧ 1 ≤ d2
    · have := mulWuMv_deg (d1 := d1 - 1) (d2 := d2 - 1)
        (fun m hm => by have := ha.2.2.1 m hm; omega) (fun m hm => by have := ha.2.2.2 m hm; omega)
        (fun m hm => by have := hb.2.2.1 m hm; omega) (fun m hm => by have := hb.2.2.2 m hm; omega)
      dsimp only at this
      exact ⟨fun m hm => by have := this.1 m hm; omega, fun m hm => by have := this.2 m hm; omega⟩
    · rcases not_and_or.mp hd with h1 | h2
      · have ha01 : a.p01 = 0 := h11_zero_of_lt ha.2.2.1 (by omega)
        have ha11 : a.p11 = 0 := h11_zero_of_lt ha.2.2.2 (by omega)
        simp [ha01, ha11, mulWuMv]
      · have hb01 : b.p01 = 0 := h11_zero_of_lt hb.2.2.1 (by omega)
        have hb11 : b.p11 = 0 := h11_zero_of_lt hb.2.2.2 (by omega)
        simp [hb01, hb11, mulWuMv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact h00.1 m h
    · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h) with ⟨m1, hm1, m2, hm2, rfl⟩
      have := hasTotDeg4_X_sq 3 m1 hm1; have := h11.1 m2 hm2; simp only [Finsupp.coe_add, Pi.add_apply]; omega
  · intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact h00.2 m h
    · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h) with ⟨m1, hm1, m2, hm2, rfl⟩
      have := hasTotDeg4_X_sq 3 m1 hm1; have := h11.2 m2 hm2; simp only [Finsupp.coe_add, Pi.add_apply]; omega
  · intro m hm
    dsimp only at hm
    have hsub : ∀ {p q : MvPolynomial (Fin 4) ℤ}, m ∈ (p - q).support → m ∈ p.support ∪ q.support := by
      intro p q h
      rw [sub_eq_add_neg] at h
      rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h' | h'
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (by simpa [MvPolynomial.support_neg] using h')
    rcases Finset.mem_union.mp (hsub hm) with h | h
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h' | h'
      · exact h01.1 m h'
      · exact h10.1 m h'
    · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h) with ⟨m1, hm1, m2, hm2, rfl⟩
      have := hasTotDeg4_smul_C 2 (hasTotDeg4_X 2) m1 hm1; have := h11.1 m2 hm2
      simp only [Finsupp.coe_add, Pi.add_apply]; omega
  · intro m hm
    dsimp only at hm
    have hsub : ∀ {p q : MvPolynomial (Fin 4) ℤ}, m ∈ (p - q).support → m ∈ p.support ∪ q.support := by
      intro p q h
      rw [sub_eq_add_neg] at h
      rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h' | h'
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (by simpa [MvPolynomial.support_neg] using h')
    rcases Finset.mem_union.mp (hsub hm) with h | h
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h' | h'
      · exact h01.2 m h'
      · exact h10.2 m h'
    · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h) with ⟨m1, hm1, m2, hm2, rfl⟩
      have := hasTotDeg4_smul_C 2 (hasTotDeg4_X 2) m1 hm1; have := h11.2 m2 hm2
      simp only [Finsupp.coe_add, Pi.add_apply]; omega

/-- **4-Component Kronecker Uniqueness (`qMv_eq_of_kron_eq`):**
Applies `mvPoly4_eq_zero_of_kron_zero` to each of the 4 components `(p00, p10, p01, p11)`. -/
private theorem qMv_eq_of_kron_eq {D B : Nat} {a b : QuadMv4}
    (ha : HasQuadDeg D a) (hb : HasQuadDeg D b)
    (hmaj : qMvL1 a + qMvL1 b < 2 ^ B)
    (heq : q4Eq (qMvEvalKron D B a) (qMvEvalKron D B b) = true) :
    a = b := by
  unfold q4Eq qMvEvalKron at heq
  obtain ⟨e00, heq⟩ := (band_eq_true_iff _ _).mp heq
  obtain ⟨e10, heq⟩ := (band_eq_true_iff _ _).mp heq
  obtain ⟨e01, e11⟩ := (band_eq_true_iff _ _).mp heq
  have hcomp : ∀ (f g : MvPolynomial (Fin 4) ℤ),
      HasTotDeg4 D f → HasTotDeg4 D g →
      l1Norm4 f + l1Norm4 g < 2 ^ B →
      MvPolynomial.aeval (kronPt4 D B) f = MvPolynomial.aeval (kronPt4 D B) g →
      f = g := by
    intro f g hf hg hl hfg
    apply sub_eq_zero.mp
    refine mvPoly4_eq_zero_of_kron_zero
      (hasCoordDeg4_of_tot (hasTotDeg4_sub hf hg))
      ((l1Norm4_sub_le f g).trans_lt hl)
      (by rw [map_sub, hfg, sub_self])
  unfold qMvL1 at hmaj
  rcases a with ⟨a00, a10, a01, a11⟩
  rcases b with ⟨b00, b10, b01, b11⟩
  dsimp only at hmaj
  congr 1
  · exact hcomp a00 b00 ha.1 hb.1 (by omega) (intEq_sound e00)
  · exact hcomp a10 b10 (fun m hm => by have := ha.2.1 m hm; omega)
      (fun m hm => by have := hb.2.1 m hm; omega) (by omega) (intEq_sound e10)
  · exact hcomp a01 b01 (fun m hm => by have := ha.2.2.1 m hm; omega)
      (fun m hm => by have := hb.2.2.1 m hm; omega) (by omega) (intEq_sound e01)
  · exact hcomp a11 b11 (fun m hm => by have := ha.2.2.2 m hm; omega)
      (fun m hm => by have := hb.2.2.2 m hm; omega) (by omega) (intEq_sound e11)

/-! ### Canonical `Mon6` Embedding into `QuadMv4` -/

noncomputable def mon6BaseMv (m : Mon6) : MvPolynomial (Fin 4) ℤ :=
  mon4Mv (m.1, m.2.1, m.2.2.1, m.2.2.2.1)

noncomputable def mon6QuadMv (m : Mon6) (c : ℤ) : QuadMv4 :=
  let t := MvPolynomial.C c * mon6BaseMv m
  match m.2.2.2.2.1, m.2.2.2.2.2 with
  | 0, 0 => ⟨t, 0, 0, 0⟩
  | 1, 0 => ⟨0, t, 0, 0⟩
  | 0, 1 => ⟨0, 0, t, 0⟩
  | _, _ => ⟨0, 0, 0, t⟩

private theorem mon6BaseMv_eq_prod (m : Mon6) :
    mon6BaseMv m = MvPolynomial.X 0 ^ m.1 * MvPolynomial.X 1 ^ m.2.1 *
      MvPolynomial.X 2 ^ m.2.2.1 * MvPolynomial.X 3 ^ m.2.2.2.1 := by
  unfold mon6BaseMv mon4Mv
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]

private theorem mon6OddD_iff (m : Mon6) :
    mon6OddD m = true ↔ (m.2.1 + m.2.2.2.1) % 2 = 1 := by
  unfold mon6OddD
  rw [s_nat_mod_eq, beq_eq_true_iff]

private theorem flipD_mon6BaseMv (m : Mon6) :
    flipD (mon6BaseMv m) = (if mon6OddD m then -1 else 1) * mon6BaseMv m := by
  rw [mon6BaseMv_eq_prod]
  simp only [map_mul, map_pow, flipD_X0, flipD_X1, flipD_X2, flipD_X3]
  have hneg : (-MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ m.2.1 * (-MvPolynomial.X 3) ^ m.2.2.2.1 =
      ((-1 : MvPolynomial (Fin 4) ℤ) ^ (m.2.1 + m.2.2.2.1)) *
        (MvPolynomial.X 1 ^ m.2.1 * MvPolynomial.X 3 ^ m.2.2.2.1) := by
    rw [neg_pow, neg_pow, pow_add]; ring
  have hpow : (-1 : MvPolynomial (Fin 4) ℤ) ^ (m.2.1 + m.2.2.2.1) = if mon6OddD m then -1 else 1 := by
    rcases Nat.mod_two_eq_zero_or_one (m.2.1 + m.2.2.2.1) with h0 | h1
    · have hf : ¬ (mon6OddD m = true) := by rw [mon6OddD_iff]; omega
      rw [if_neg hf]; exact Even.neg_one_pow (Nat.even_iff.mpr h0)
    · have ht : mon6OddD m = true := (mon6OddD_iff m).mpr h1
      rw [if_pos ht]; exact Odd.neg_one_pow (Nat.odd_iff.mpr h1)
  have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ m.1 * (-MvPolynomial.X 1) ^ m.2.1 *
        MvPolynomial.X 2 ^ m.2.2.1 * (-MvPolynomial.X 3) ^ m.2.2.2.1 =
      MvPolynomial.X 0 ^ m.1 * MvPolynomial.X 2 ^ m.2.2.1 *
        ((-MvPolynomial.X 1) ^ m.2.1 * (-MvPolynomial.X 3) ^ m.2.2.2.1) := by ring
  rw [h1, hneg, hpow]; ring

private theorem aeval_kron_C_mul_mon6BaseMv (D B : Nat) (c : ℤ) (m : Mon6) :
    MvPolynomial.aeval (kronPt4 D B) (MvPolynomial.C c * mon6BaseMv m) =
      intShiftLeft c (Nat.mul B (slot6Base (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) m)) := by
  rw [mon6BaseMv_eq_prod, map_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_C,
      map_pow, map_pow, map_pow, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      intShiftLeft_eq]
  simp only [kronPt4, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    eq_intCast, Int.cast_id, ← pow_mul, ← pow_add, slot6Base, slot4, s_nat_mul_eq]
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [h3]; congr 1; congr 1; ring

private theorem q4AddCanonMon_eq (D B : Nat) (m : Mon6) (c : ℤ) (q : QuadMv4) :
    q4AddCanonMon B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) m c (qMvEvalKron D B q) =
      qMvEvalKron D B (qMvAdd q (mon6QuadMv m c)) := by
  rcases m with ⟨su, du, sv, dv, wu, wv⟩
  unfold q4AddCanonMon mon6QuadMv
  by_cases h0 : intEq c 0 = true
  · rw [if_pos h0]
    have hc0 : c = 0 := intEq_sound h0
    subst hc0
    cases wu with
    | zero =>
      cases wv with
      | zero => simp [qMvEvalKron, qMvAdd]
      | succ k => cases k <;> simp [qMvEvalKron, qMvAdd]
    | succ j =>
      cases j with
      | zero => cases wv <;> simp [qMvEvalKron, qMvAdd]
      | succ _ => simp [qMvEvalKron, qMvAdd]
  · rw [if_neg h0]
    have hae : ∀ wu' wv', MvPolynomial.aeval (kronPt4 D B) (MvPolynomial.C c * mon6BaseMv (su, du, sv, dv, wu', wv')) =
        intShiftLeft c (Nat.mul B (slot6Base (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) (su, du, sv, dv, wu', wv'))) :=
      fun wu' wv' => aeval_kron_C_mul_mon6BaseMv D B c (su, du, sv, dv, wu', wv')
    cases wu with
    | zero =>
      cases wv with
      | zero => simp only [qMvEvalKron, qMvAdd, withInt_eq, s_int_add_eq, map_add, map_zero, add_zero, hae]
      | succ k => cases k <;> simp only [qMvEvalKron, qMvAdd, withInt_eq, s_int_add_eq, map_add, map_zero, add_zero, hae]
    | succ j =>
      cases j with
      | zero => cases wv <;> simp only [qMvEvalKron, qMvAdd, withInt_eq, s_int_add_eq, map_add, map_zero, add_zero, hae]
      | succ _ => simp only [qMvEvalKron, qMvAdd, withInt_eq, s_int_add_eq, map_add, map_zero, add_zero, hae]

private theorem q4AddCanonMonBoth_eq (D B : Nat) (m : Mon6) (c : ℤ) (qp qn : QuadMv4) :
    q4AddCanonMonBoth B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) m c
        (qMvEvalKron D B qp) (qMvEvalKron D B qn) =
      (qMvEvalKron D B (qMvAdd qp (mon6QuadMv m c)),
       qMvEvalKron D B (qMvAdd qn (qMvFlipD (mon6QuadMv m c)))) := by
  rcases m with ⟨su, du, sv, dv, wu, wv⟩
  have hae : ∀ wu' wv', MvPolynomial.aeval (kronPt4 D B) (MvPolynomial.C c * mon6BaseMv (su, du, sv, dv, wu', wv')) =
      intShiftLeft c (Nat.mul B (slot6Base (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) (su, du, sv, dv, wu', wv'))) :=
    fun wu' wv' => aeval_kron_C_mul_mon6BaseMv D B c (su, du, sv, dv, wu', wv')
  have hfl : ∀ wu' wv', MvPolynomial.aeval (kronPt4 D B) (flipD (MvPolynomial.C c * mon6BaseMv (su, du, sv, dv, wu', wv'))) =
      if mon6OddD (su, du, sv, dv, wu', wv') then Int.neg (intShiftLeft c (Nat.mul B (slot6Base (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) (su, du, sv, dv, wu', wv'))))
      else intShiftLeft c (Nat.mul B (slot6Base (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) (su, du, sv, dv, wu', wv'))) := by
    intro wu' wv'
    rw [map_mul, flipD_C, flipD_mon6BaseMv]
    split_ifs
    · rw [neg_one_mul, mul_neg, map_neg, s_int_neg_eq, aeval_kron_C_mul_mon6BaseMv]
    · rw [one_mul, aeval_kron_C_mul_mon6BaseMv]
  unfold q4AddCanonMonBoth mon6QuadMv
  by_cases h0 : intEq c 0 = true
  · rw [if_pos h0]
    have hc0 : c = 0 := intEq_sound h0
    subst hc0
    cases wu with
    | zero =>
      cases wv with
      | zero => simp [qMvEvalKron, qMvAdd, qMvFlipD]
      | succ k => cases k <;> simp [qMvEvalKron, qMvAdd, qMvFlipD]
    | succ j =>
      cases j with
      | zero => cases wv <;> simp [qMvEvalKron, qMvAdd, qMvFlipD]
      | succ _ => simp [qMvEvalKron, qMvAdd, qMvFlipD]
  · rw [if_neg h0]
    cases wu with
    | zero =>
      cases wv with
      | zero => simp only [qMvEvalKron, qMvAdd, qMvFlipD, withInt_eq, s_int_add_eq, map_add, map_zero, add_zero, hae, hfl]
      | succ k => cases k <;> simp only [qMvEvalKron, qMvAdd, qMvFlipD, withInt_eq, s_int_add_eq, map_add, map_zero, add_zero, hae, hfl]
    | succ j =>
      cases j with
      | zero => cases wv <;> simp only [qMvEvalKron, qMvAdd, qMvFlipD, withInt_eq, s_int_add_eq, map_add, map_zero, add_zero, hae, hfl]
      | succ _ => simp only [qMvEvalKron, qMvAdd, qMvFlipD, withInt_eq, s_int_add_eq, map_add, map_zero, add_zero, hae, hfl]

private theorem mon6QuadMv_eval_real (m : Mon6) (c : ℤ) (hc : isCanon6 m) (su du sv dv wu wv : ℝ) :
    qMvEvalReal su du sv dv wu wv (mon6QuadMv m c) = (c : ℝ) * evalMon6 m su du sv dv wu wv := by
  have hbase : MvPolynomial.aeval (![su, du, sv, dv] : Fin 4 → ℝ) (MvPolynomial.C c * mon6BaseMv m) =
      (c : ℝ) * (su ^ m.1 * du ^ m.2.1 * sv ^ m.2.2.1 * dv ^ m.2.2.2.1) := by
    rw [map_mul, mon6BaseMv_eq_prod]
    simp
  unfold mon6QuadMv qMvEvalReal evalMon6
  rcases hc with ⟨hwu, hwv⟩
  have hu : m.2.2.2.2.1 = 0 ∨ m.2.2.2.2.1 = 1 := by omega
  have hv : m.2.2.2.2.2 = 0 ∨ m.2.2.2.2.2 = 1 := by omega
  rcases hu with hwu' | hwu' <;> rcases hv with hwv' | hwv' <;>
    simp only [hwu', hwv', hbase, map_zero, zero_mul, add_zero, zero_add, pow_zero, pow_one, mul_one] <;> ring

private theorem mon6QuadMv_l1 (m : Mon6) (c : ℤ) :
    qMvL1 (mon6QuadMv m c) = c.natAbs := by
  rcases m with ⟨su, du, sv, dv, wu, wv⟩
  have hl : ∀ wu' wv', l1Norm4 (MvPolynomial.C c * mon6BaseMv (su, du, sv, dv, wu', wv')) = c.natAbs := by
    intro wu' wv'; unfold mon6BaseMv mon4Mv
    rw [MvPolynomial.C_mul_monomial, mul_one, l1Norm4_monomial]
  unfold mon6QuadMv qMvL1
  cases wu with
  | zero =>
    cases wv with
    | zero => simp only [hl, l1Norm4_zero, add_zero, zero_add]
    | succ k => cases k <;> simp only [hl, l1Norm4_zero, add_zero, zero_add]
  | succ j =>
    cases j with
    | zero => cases wv <;> simp only [hl, l1Norm4_zero, add_zero, zero_add]
    | succ _ => simp only [hl, l1Norm4_zero, add_zero, zero_add]

private theorem mon6QuadMv_deg {D : Nat} (m : Mon6) (c : ℤ) (hc : isCanon6 m)
    (hd : mon6TotDeg m ≤ D) : HasQuadDeg D (mon6QuadMv m c) := by
  have hbase : ∀ k ∈ (MvPolynomial.C c * mon6BaseMv m).support,
      k 0 + k 1 + k 2 + k 3 ≤ m.1 + m.2.1 + m.2.2.1 + m.2.2.2.1 := by
    intro k hk
    unfold mon6BaseMv mon4Mv at hk
    rw [MvPolynomial.C_mul_monomial, mul_one] at hk
    have h1 := MvPolynomial.support_monomial_subset hk
    simp only [Finset.mem_singleton] at h1
    subst h1; simp
  rcases hc with ⟨hwu, hwv⟩
  have hu : m.2.2.2.2.1 = 0 ∨ m.2.2.2.2.1 = 1 := by omega
  have hv : m.2.2.2.2.2 = 0 ∨ m.2.2.2.2.2 = 1 := by omega
  unfold mon6TotDeg at hd
  unfold mon6QuadMv HasQuadDeg
  rcases hu with hwu' | hwu' <;> rcases hv with hwv' | hwv' <;>
    simp only [hwu', hwv'] at hd ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k hk <;>
    first | (simp at hk; done) | (have := hbase k hk; omega)

/-! ### Formal `QuadMv4` Builders for `SqrtSOSCertKron` -/

noncomputable def sparse6QuadMv : List (Mon6 × Int) → QuadMv4
  | [] => qMvZero
  | (m, c) :: rest => qMvAdd (mon6QuadMv m c) (sparse6QuadMv rest)

private theorem q4AddReducedPos_eq (D B : Nat) (terms : List (Mon6 × Int)) (acc : QuadMv4) :
    q4AddReducedPos B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) terms (qMvEvalKron D B acc) =
      qMvEvalKron D B (qMvAdd acc (sparse6QuadMv terms)) := by
  unfold q4AddReducedPos
  induction terms generalizing acc with
  | nil => simp [sparse6QuadMv, qMvAdd, qMvZero]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [List.foldl_cons, q4AddCanonMon_eq, ih, sparse6QuadMv]
    congr 1; unfold qMvAdd; congr 1 <;> ring

private theorem q4AddReducedBoth_eq (D B : Nat) (terms : List (Mon6 × Int)) (ap an : QuadMv4) :
    q4AddReducedBoth B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) terms
        (qMvEvalKron D B ap) (qMvEvalKron D B an) =
      (qMvEvalKron D B (qMvAdd ap (sparse6QuadMv terms)),
       qMvEvalKron D B (qMvAdd an (qMvFlipD (sparse6QuadMv terms)))) := by
  unfold q4AddReducedBoth
  induction terms generalizing ap an with
  | nil => simp [sparse6QuadMv, qMvAdd, qMvFlipD, qMvZero]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [List.foldl_cons, q4AddCanonMonBoth_eq, ih, sparse6QuadMv, qMvFlipD_add]
    refine Prod.ext ?_ ?_ <;> (congr 1; unfold qMvAdd; congr 1 <;> ring)

private theorem sparse6QuadMv_eval_real (terms : List (Mon6 × Int))
    (hc : ∀ t ∈ terms, isCanon6 t.1) (su du sv dv wu wv : ℝ) :
    qMvEvalReal su du sv dv wu wv (sparse6QuadMv terms) = evalSparse6 terms su du sv dv wu wv := by
  induction terms with
  | nil => simp [sparse6QuadMv, qMvEvalReal, qMvZero, evalSparse6]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    rw [sparse6QuadMv, qMvEvalReal_add, mon6QuadMv_eval_real _ _ (hc (m, c) (List.mem_cons_self ..)),
        ih (fun u hu => hc u (List.mem_cons_of_mem _ hu)), evalSparse6_cons]

private theorem sparse6QuadMv_l1 (terms : List (Mon6 × Int)) :
    qMvL1 (sparse6QuadMv terms) ≤ sparse6L1Aux terms 0 := by
  have haux : ∀ (ts : List (Mon6 × Int)) (acc : Nat), sparse6L1Aux ts acc = acc + sparse6L1Aux ts 0 := by
    intro ts
    induction ts with
    | nil => intro acc; simp [sparse6L1Aux]
    | cons t rest ih =>
      intro acc; rcases t with ⟨m, c⟩
      simp only [sparse6L1Aux, withNat_eq, zero_add]
      rw [ih (acc + c.natAbs), ih c.natAbs]; omega
  induction terms with
  | nil => simp [sparse6QuadMv, qMvL1, qMvZero, l1Norm4_zero]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [sparse6QuadMv, sparse6L1Aux, withNat_eq, zero_add]
    rw [haux ts c.natAbs]
    exact (qMvL1_add _ _).trans (by rw [mon6QuadMv_l1]; exact Nat.add_le_add_left ih _)

private theorem sparse6QuadMv_deg {D : Nat} (terms : List (Mon6 × Int))
    (hc : ∀ t ∈ terms, isCanon6 t.1) (hd : ∀ t ∈ terms, mon6TotDeg t.1 ≤ D) :
    HasQuadDeg D (sparse6QuadMv terms) := by
  induction terms with
  | nil => exact hasQuadDeg_zero D
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    exact hasQuadDeg_add
      (mon6QuadMv_deg m c (hc _ (List.mem_cons_self ..)) (hd _ (List.mem_cons_self ..)))
      (ih (fun u hu => hc u (List.mem_cons_of_mem _ hu)) (fun u hu => hd u (List.mem_cons_of_mem _ hu)))

/-! ### Reduction Degree, Parity & `L_1` Bounds for `reduceTerm6` and `expandLin6Prod` -/

private theorem reduceWu_deg_l1_par (su du sv dv : Nat) :
    ∀ (wu wv : Nat) (c : Int),
      (∀ t ∈ reduceWu su du sv dv wu wv c,
        mon6TotDeg t.1 = su + du + sv + dv + wu + wv ∧
        (t.1.2.1 + t.1.2.2.2.1) % 2 = (du + dv) % 2) ∧
      (wu ≤ 2 → sparse6L1Aux (reduceWu su du sv dv wu wv c) 0 ≤ 3 * c.natAbs)
  | 0, wv, c => by
    refine ⟨by simp [reduceWu, mon6TotDeg], fun _ => ?_⟩
    simp [reduceWu, sparse6L1Aux, withNat_eq]; omega
  | 1, wv, c => by
    refine ⟨by simp [reduceWu, mon6TotDeg], fun _ => ?_⟩
    simp [reduceWu, sparse6L1Aux, withNat_eq]; omega
  | wu + 2, wv, c => by
    have h1 := reduceWu_deg_l1_par su (du + 2) sv dv wu wv c
    have h2 := reduceWu_deg_l1_par (su + 1) du sv dv (wu + 1) wv (-2 * c)
    refine ⟨?_, ?_⟩
    · intro t ht
      unfold reduceWu at ht
      rcases List.mem_append.mp ht with ht1 | ht2
      · obtain ⟨hd, hp⟩ := h1.1 t ht1; exact ⟨by omega, by omega⟩
      · obtain ⟨hd, hp⟩ := h2.1 t ht2; exact ⟨by omega, by omega⟩
    · intro hwu2
      have hwu0 : wu = 0 := by omega
      subst hwu0
      simp only [reduceWu, List.singleton_append, sparse6L1Aux, withNat_eq, zero_add,
        Int.natAbs_mul]
      have h2a : (-2 : Int).natAbs = 2 := rfl
      rw [h2a]; omega

private theorem reduceWv_deg_l1_par (su du sv dv wu : Nat) :
    ∀ (wv : Nat) (c : Int),
      (∀ t ∈ reduceWv su du sv dv wu wv c,
        mon6TotDeg t.1 = su + du + sv + dv + wu + wv ∧
        (t.1.2.1 + t.1.2.2.2.1) % 2 = (du + dv) % 2) ∧
      (wv ≤ 2 → sparse6L1Aux (reduceWv su du sv dv wu wv c) 0 ≤ 3 * c.natAbs)
  | 0, c => by
    refine ⟨by simp [reduceWv, mon6TotDeg], fun _ => ?_⟩
    simp [reduceWv, sparse6L1Aux, withNat_eq]; omega
  | 1, c => by
    refine ⟨by simp [reduceWv, mon6TotDeg], fun _ => ?_⟩
    simp [reduceWv, sparse6L1Aux, withNat_eq]; omega
  | wv + 2, c => by
    have h1 := reduceWv_deg_l1_par su du sv (dv + 2) wu wv c
    have h2 := reduceWv_deg_l1_par su du (sv + 1) dv wu (wv + 1) (-2 * c)
    refine ⟨?_, ?_⟩
    · intro t ht
      unfold reduceWv at ht
      rcases List.mem_append.mp ht with ht1 | ht2
      · obtain ⟨hd, hp⟩ := h1.1 t ht1; exact ⟨by omega, by omega⟩
      · obtain ⟨hd, hp⟩ := h2.1 t ht2; exact ⟨by omega, by omega⟩
    · intro hwv2
      have hwv0 : wv = 0 := by omega
      subst hwv0
      simp only [reduceWv, List.singleton_append, sparse6L1Aux, withNat_eq, zero_add,
        Int.natAbs_mul]
      have h2a : (-2 : Int).natAbs = 2 := rfl
      rw [h2a]; omega

private theorem sparse6L1Aux_append (p q : List (Mon6 × Int)) (acc : Nat) :
    sparse6L1Aux (p ++ q) acc = sparse6L1Aux q (sparse6L1Aux p acc) := by
  induction p generalizing acc with
  | nil => rfl
  | cons t ts ih => rcases t with ⟨m, c⟩; simp only [List.cons_append, sparse6L1Aux, withNat_eq]; exact ih _

private theorem sparse6L1Aux_shift (p : List (Mon6 × Int)) (acc : Nat) :
    sparse6L1Aux p acc = acc + sparse6L1Aux p 0 := by
  induction p generalizing acc with
  | nil => simp [sparse6L1Aux]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [sparse6L1Aux, withNat_eq, zero_add]
    rw [ih (acc + c.natAbs), ih c.natAbs]; omega

private theorem reduceTerm6_deg_l1_par (m : Mon6) (c : Int) :
    (∀ t ∈ reduceTerm6 m c,
      mon6TotDeg t.1 = mon6TotDeg m ∧
      (t.1.2.1 + t.1.2.2.2.1) % 2 = (m.2.1 + m.2.2.2.1) % 2) ∧
    (m.2.2.2.2.1 ≤ 2 → m.2.2.2.2.2 ≤ 2 →
      sparse6L1Aux (reduceTerm6 m c) 0 ≤ 9 * c.natAbs) := by
  unfold reduceTerm6
  have h1 := reduceWu_deg_l1_par m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 c
  have hfold_deg : ∀ (l : List (Mon6 × Int)),
      (∀ t ∈ l, mon6TotDeg t.1 = mon6TotDeg m ∧ (t.1.2.1 + t.1.2.2.2.1) % 2 = (m.2.1 + m.2.2.2.1) % 2) →
      ∀ t ∈ l.foldr (fun (m', c') acc =>
        reduceWv m'.1 m'.2.1 m'.2.2.1 m'.2.2.2.1 m'.2.2.2.2.1 m'.2.2.2.2.2 c' ++ acc) [],
        mon6TotDeg t.1 = mon6TotDeg m ∧ (t.1.2.1 + t.1.2.2.2.1) % 2 = (m.2.1 + m.2.2.2.1) % 2 := by
    intro l
    induction l with
    | nil => intro _ _ ht; nomatch ht
    | cons u us ih =>
      intro hl t ht
      rcases u with ⟨m', c'⟩
      simp only [List.foldr_cons] at ht
      rcases List.mem_append.mp ht with ht1 | ht2
      · obtain ⟨hd', hp'⟩ := hl (m', c') (List.mem_cons_self ..)
        obtain ⟨hd2, hp2⟩ := (reduceWv_deg_l1_par m'.1 m'.2.1 m'.2.2.1 m'.2.2.2.1 m'.2.2.2.2.1 m'.2.2.2.2.2 c').1 t ht1
        dsimp only at hd' hp'
        unfold mon6TotDeg at hd' hd2 ⊢
        exact ⟨by omega, by omega⟩
      · exact ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)) t ht2
  have hfold_l1 : ∀ (l : List (Mon6 × Int)),
      (∀ t ∈ l, t.1.2.2.2.2.2 ≤ 2) →
      sparse6L1Aux (l.foldr (fun (m', c') acc =>
        reduceWv m'.1 m'.2.1 m'.2.2.1 m'.2.2.2.1 m'.2.2.2.2.1 m'.2.2.2.2.2 c' ++ acc) []) 0 ≤
        3 * sparse6L1Aux l 0 := by
    intro l
    induction l with
    | nil => intro _; simp [sparse6L1Aux]
    | cons u us ih =>
      intro hl
      rcases u with ⟨m', c'⟩
      simp only [List.foldr_cons, sparse6L1Aux_append, sparse6L1Aux, withNat_eq, zero_add]
      rw [sparse6L1Aux_shift (us.foldr (fun (m', c') acc =>
            reduceWv m'.1 m'.2.1 m'.2.2.1 m'.2.2.2.1 m'.2.2.2.2.1 m'.2.2.2.2.2 c' ++ acc) [])
            (sparse6L1Aux (reduceWv m'.1 m'.2.1 m'.2.2.1 m'.2.2.2.1 m'.2.2.2.2.1 m'.2.2.2.2.2 c') 0),
          sparse6L1Aux_shift us c'.natAbs]
      have hrv := (reduceWv_deg_l1_par m'.1 m'.2.1 m'.2.2.1 m'.2.2.2.1 m'.2.2.2.2.1 m'.2.2.2.2.2 c').2
        (hl (m', c') (List.mem_cons_self ..))
      have hus := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
      omega
  refine ⟨hfold_deg _ (fun t ht => by simpa [mon6TotDeg] using h1.1 t ht), fun hwu hwv => ?_⟩
  have hwv_pres : ∀ (su du sv dv wu wv : Nat) (z : Int),
      ∀ t ∈ reduceWu su du sv dv wu wv z, t.1.2.2.2.2.2 = wv := by
    intro su du sv dv wu
    induction wu using Nat.strong_induction_on generalizing su du sv dv with
    | _ n ih =>
      intro wv z t ht
      match n with
      | 0 => simp [reduceWu] at ht; subst ht; rfl
      | 1 => simp [reduceWu] at ht; subst ht; rfl
      | k + 2 =>
        unfold reduceWu at ht
        rcases List.mem_append.mp ht with h | h
        · exact ih k (by omega) su (du + 2) sv dv wv z t h
        · exact ih (k + 1) (by omega) (su + 1) du sv dv wv (-2 * z) t h
  have hl1 := hfold_l1 (reduceWu m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 c) (fun t ht => by
    rw [hwv_pres m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 c t ht]; exact hwv)
  have h1l := h1.2 hwu
  exact hl1.trans (by omega)

private theorem expandLin6Prod_canon_deg (ms : List Lin6) :
    ∀ t ∈ expandLin6Prod ms, isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ ms.length := by
  have hadd : ∀ {D : Nat} {m : Mon6} {c : Int} {p : List (Mon6 × Int)},
      isCanon6 m → mon6TotDeg m ≤ D →
      (∀ t ∈ p, isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ D) →
      ∀ t ∈ addTermSparse6 m c p, isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ D := by
    intro D m c p hcm hdm hp
    induction p with
    | nil => unfold addTermSparse6; split_ifs <;> simp [hcm, hdm]
    | cons t ts ih =>
      rcases t with ⟨m', c'⟩
      unfold addTermSparse6
      have hm' := hp (m', c') (List.mem_cons_self ..)
      have hts : ∀ u ∈ ts, isCanon6 u.1 ∧ mon6TotDeg u.1 ≤ D := fun u hu => hp u (List.mem_cons_of_mem _ hu)
      by_cases heq : (m == m') = true
      · rw [if_pos heq]; dsimp only
        split_ifs
        · exact hts
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exacts [hm', hts x hx']
      · rw [if_neg heq]
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exacts [hm', ih hts x hx']
  induction ms with
  | nil => simp [expandLin6Prod, isCanon6, mon6TotDeg]
  | cons l ls ih =>
    simp only [expandLin6Prod, List.length_cons]
    have hl : ∀ t ∈ lin6Terms l, isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ 1 := by
      cases l <;> intro t ht <;> simp [lin6Terms] at ht <;>
        rcases ht with rfl | rfl | rfl <;> simp [isCanon6, mon6TotDeg]
    unfold mulSparse6Mod
    have hfold : ∀ (p' acc : List (Mon6 × Int)),
        (∀ t ∈ p', isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ 1) →
        (∀ t ∈ acc, isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ ls.length + 1) →
        ∀ t ∈ p'.foldl (fun a (m1, c1) =>
          (expandLin6Prod ls).foldl (fun a2 (m2, c2) =>
            (reduceTerm6 (mulMon6Raw m1 m2) (c1 * c2)).foldl (fun a3 (mr, cr) =>
              addTermSparse6 mr cr a3) a2) a) acc,
          isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ ls.length + 1 := by
      intro p'
      induction p' with
      | nil => intro acc _ ha; exact ha
      | cons u us ihp =>
        intro acc hu ha
        rcases u with ⟨m1, c1⟩
        have hm1 := hu (m1, c1) (List.mem_cons_self ..)
        apply ihp _ (fun v hv => hu v (List.mem_cons_of_mem _ hv))
        have hqfold : ∀ (q' acc2 : List (Mon6 × Int)),
            (∀ t ∈ q', isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ ls.length) →
            (∀ t ∈ acc2, isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ ls.length + 1) →
            ∀ t ∈ q'.foldl (fun a2 (m2, c2) =>
              (reduceTerm6 (mulMon6Raw m1 m2) (c1 * c2)).foldl (fun a3 (mr, cr) =>
                addTermSparse6 mr cr a3) a2) acc2,
              isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ ls.length + 1 := by
          intro q'
          induction q' with
          | nil => intro acc2 _ ha2; exact ha2
          | cons v vs ihq =>
            intro acc2 hv ha2
            rcases v with ⟨m2, c2⟩
            have hm2 := hv (m2, c2) (List.mem_cons_self ..)
            apply ihq _ (fun w hw => hv w (List.mem_cons_of_mem _ hw))
            have hrfold : ∀ (r' acc3 : List (Mon6 × Int)),
                (∀ t ∈ r', isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ ls.length + 1) →
                (∀ t ∈ acc3, isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ ls.length + 1) →
                ∀ t ∈ r'.foldl (fun a3 (mr, cr) => addTermSparse6 mr cr a3) acc3,
                  isCanon6 t.1 ∧ mon6TotDeg t.1 ≤ ls.length + 1 := by
              intro r'
              induction r' with
              | nil => intro acc3 _ ha3; exact ha3
              | cons w ws ihr =>
                intro acc3 hw ha3
                rcases w with ⟨mr, cr⟩
                have hmr := hw (mr, cr) (List.mem_cons_self ..)
                exact ihr _ (fun z hz => hw z (List.mem_cons_of_mem _ hz)) (hadd hmr.1 hmr.2 ha3)
            refine hrfold _ acc2 (fun t ht => ?_) ha2
            have hcan := reduceTerm6_canon (mulMon6Raw m1 m2) (c1 * c2) t ht
            have hdeg := (reduceTerm6_deg_l1_par (mulMon6Raw m1 m2) (c1 * c2)).1 t ht
            have hraw : mon6TotDeg (mulMon6Raw m1 m2) ≤ ls.length + 1 := by
              have h1d := hm1.2; have h2d := hm2.2; dsimp only at h1d h2d
              unfold mon6TotDeg mulMon6Raw; dsimp only
              unfold mon6TotDeg at h1d h2d; omega
            exact ⟨hcan, by omega⟩
        exact hqfold (expandLin6Prod ls) acc ih ha
    exact hfold (lin6Terms l) [] hl (fun _ h => nomatch h)

/-! ### `SqrtSOSBlockKron` Formal `QuadMv4` Builders -/

noncomputable def sqrtColMv : List Int → List Mon6 → QuadMv4
  | c :: cs, m :: ms => qMvAdd (mon6QuadMv m c) (sqrtColMv cs ms)
  | _, _ => qMvZero

noncomputable def sumSqrtColsMv (basis : List Mon6) : List (List Int) → QuadMv4
  | [] => qMvZero
  | col :: cols => qMvAdd (qMvMul (sqrtColMv col basis) (sqrtColMv col basis)) (sumSqrtColsMv basis cols)

noncomputable def sqrtRDiagMv : List Int → List Mon6 → QuadMv4
  | d :: ds, m :: ms =>
    qMvAdd (sparse6QuadMv (reduceTerm6 (mulMon6Raw m m) d)) (sqrtRDiagMv ds ms)
  | _, _ => qMvZero

noncomputable def sqrtROffMv (basis : List Mon6) : List (Nat × Nat × Int) → QuadMv4
  | [] => qMvZero
  | (i, j, v) :: rest =>
    qMvAdd (sparse6QuadMv (reduceTerm6 (mulMon6Raw (getMon6D basis i) (getMon6D basis j)) (2 * v)))
      (sqrtROffMv basis rest)

noncomputable def sqrtBlockMv (blk : SqrtSOSBlockKron) : QuadMv4 :=
  let g := sparse6QuadMv (expandLin6Prod blk.mult)
  let q := qMvAdd (qMvScale blk.cScale (sumSqrtColsMv blk.basis blk.cCols))
                  (qMvScale blk.rScale (qMvAdd (sqrtRDiagMv blk.rDiag blk.basis) (sqrtROffMv blk.basis blk.rOff)))
  qMvAdd (qMvMul g q) (qMvFlipD (qMvMul g q))

private theorem qMvAdd_assoc (a b c : QuadMv4) :
    qMvAdd (qMvAdd a b) c = qMvAdd a (qMvAdd b c) := by
  unfold qMvAdd; congr 1 <;> ring

private theorem qMvAdd_zero (a : QuadMv4) : qMvAdd a qMvZero = a := by
  cases a; simp [qMvAdd, qMvZero]

private theorem qMvZero_add (a : QuadMv4) : qMvAdd qMvZero a = a := by
  cases a; simp [qMvAdd, qMvZero]

private theorem qMvFlipD_zero : qMvFlipD qMvZero = qMvZero := by
  simp [qMvFlipD, qMvZero]

private theorem foldl_add_shift_s {α : Type*} (f : α → ℝ) (xs : List α) (init : ℝ) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x), add_assoc]

private theorem evalSqrtColPosAux_eq (D B : Nat) :
    ∀ (cs : List Int) (ms : List Mon6) (acc : QuadMv4),
      evalSqrtColPosAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) cs ms (qMvEvalKron D B acc) =
        qMvEvalKron D B (qMvAdd acc (sqrtColMv cs ms))
  | [], _, acc => by simp [evalSqrtColPosAux, sqrtColMv, qMvAdd_zero]
  | _ :: _, [], acc => by simp [evalSqrtColPosAux, sqrtColMv, qMvAdd_zero]
  | c :: cs, m :: ms, acc => by
    simp only [evalSqrtColPosAux, q4AddCanonMon_eq, evalSqrtColPosAux_eq D B cs ms, sqrtColMv, qMvAdd_assoc]

private theorem evalSqrtColBothAux_eq (D B : Nat) :
    ∀ (cs : List Int) (ms : List Mon6) (ap an : QuadMv4),
      evalSqrtColBothAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) cs ms
          (qMvEvalKron D B ap) (qMvEvalKron D B an) =
        (qMvEvalKron D B (qMvAdd ap (sqrtColMv cs ms)),
         qMvEvalKron D B (qMvAdd an (qMvFlipD (sqrtColMv cs ms))))
  | [], _, ap, an => by simp [evalSqrtColBothAux, sqrtColMv, qMvFlipD_zero, qMvAdd_zero]
  | _ :: _, [], ap, an => by simp [evalSqrtColBothAux, sqrtColMv, qMvFlipD_zero, qMvAdd_zero]
  | c :: cs, m :: ms, ap, an => by
    simp only [evalSqrtColBothAux, q4AddCanonMonBoth_eq, evalSqrtColBothAux_eq D B cs ms,
      sqrtColMv, qMvFlipD_add, qMvAdd_assoc]

private theorem sumSqrtColsPosAux_eq (D B : Nat) (basis : List Mon6) (cols : List (List Int)) (acc : QuadMv4) :
    sumSqrtColsPosAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) basis cols (qMvEvalKron D B acc) =
      qMvEvalKron D B (qMvAdd acc (sumSqrtColsMv basis cols)) := by
  induction cols generalizing acc with
  | nil => simp [sumSqrtColsPosAux, sumSqrtColsMv, qMvAdd_zero]
  | cons col rest ih =>
    unfold sumSqrtColsPosAux
    dsimp only
    have h0 : q4Zero = qMvEvalKron D B qMvZero := by simp [q4Zero, qMvEvalKron, qMvZero]
    rw [h0, evalSqrtColPosAux_eq, qMvZero_add, qMvEvalKron_sq, qMvEvalKron_add, ih, sumSqrtColsMv, qMvAdd_assoc]

private theorem sumSqrtColsBothAux_eq (D B : Nat) (basis : List Mon6) (cols : List (List Int)) (sp sn : QuadMv4) :
    sumSqrtColsBothAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) basis cols
        (qMvEvalKron D B sp) (qMvEvalKron D B sn) =
      (qMvEvalKron D B (qMvAdd sp (sumSqrtColsMv basis cols)),
       qMvEvalKron D B (qMvAdd sn (qMvFlipD (sumSqrtColsMv basis cols)))) := by
  induction cols generalizing sp sn with
  | nil => simp [sumSqrtColsBothAux, sumSqrtColsMv, qMvFlipD_zero, qMvAdd_zero]
  | cons col rest ih =>
    unfold sumSqrtColsBothAux
    dsimp only
    have h0 : q4Zero = qMvEvalKron D B qMvZero := by simp [q4Zero, qMvEvalKron, qMvZero]
    rw [h0, evalSqrtColBothAux_eq]
    dsimp only
    rw [qMvZero_add, qMvZero_add, qMvEvalKron_sq, qMvEvalKron_sq,
        qMvEvalKron_add, qMvEvalKron_add, ih, sumSqrtColsMv, qMvFlipD_add, qMvFlipD_mul,
        qMvAdd_assoc, qMvAdd_assoc]

private theorem sparse6QuadMv_reduce_zero (m : Mon6) :
    sparse6QuadMv (reduceTerm6 m 0) = qMvZero := by
  have hw : ∀ (su du sv dv wu wv : Nat), ∀ t ∈ reduceWu su du sv dv wu wv 0, t.2 = 0 := by
    intro su du sv dv wu
    induction wu using Nat.strong_induction_on generalizing su du sv dv with
    | _ n ih =>
      intro wv t ht
      match n with
      | 0 => simp [reduceWu] at ht; exact congrArg Prod.snd ht
      | 1 => simp [reduceWu] at ht; exact congrArg Prod.snd ht
      | k + 2 =>
        unfold reduceWu at ht
        rcases List.mem_append.mp ht with h | h
        · exact ih k (by omega) su (du + 2) sv dv wv t h
        · simpa using ih (k + 1) (by omega) (su + 1) du sv dv wv t h
  have hv : ∀ (su du sv dv wu wv : Nat), ∀ t ∈ reduceWv su du sv dv wu wv 0, t.2 = 0 := by
    intro su du sv dv wu wv
    induction wv using Nat.strong_induction_on generalizing su du sv dv with
    | _ n ih =>
      intro t ht
      match n with
      | 0 => simp [reduceWv] at ht; exact congrArg Prod.snd ht
      | 1 => simp [reduceWv] at ht; exact congrArg Prod.snd ht
      | k + 2 =>
        unfold reduceWv at ht
        rcases List.mem_append.mp ht with h | h
        · exact ih k (by omega) su du sv (dv + 2) t h
        · simpa using ih (k + 1) (by omega) su du (sv + 1) dv t h
  have hall : ∀ t ∈ reduceTerm6 m 0, t.2 = 0 := by
    unfold reduceTerm6
    have hfold : ∀ (l : List (Mon6 × Int)), (∀ u ∈ l, u.2 = 0) →
        ∀ t ∈ l.foldr (fun (m', c') acc =>
          reduceWv m'.1 m'.2.1 m'.2.2.1 m'.2.2.2.1 m'.2.2.2.2.1 m'.2.2.2.2.2 c' ++ acc) [],
          t.2 = 0 := by
      intro l
      induction l with
      | nil => intro _ _ ht; nomatch ht
      | cons u us ih =>
        intro hl t ht; rcases u with ⟨m', c'⟩
        simp only [List.foldr_cons] at ht
        have hc0 : c' = 0 := hl (m', c') (List.mem_cons_self ..)
        subst hc0
        rcases List.mem_append.mp ht with h | h
        · exact hv _ _ _ _ _ _ t h
        · exact ih (fun v hv' => hl v (List.mem_cons_of_mem _ hv')) t h
    exact hfold _ (hw _ _ _ _ _ _)
  have hsp : ∀ (l : List (Mon6 × Int)), (∀ t ∈ l, t.2 = 0) → sparse6QuadMv l = qMvZero := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons u us ih =>
      intro hl; rcases u with ⟨m', c'⟩
      have hc0 : c' = 0 := hl (m', c') (List.mem_cons_self ..)
      subst hc0
      rw [sparse6QuadMv, ih (fun v hv' => hl v (List.mem_cons_of_mem _ hv')), qMvAdd_zero]
      unfold mon6QuadMv; cases m'.2.2.2.2.1 with
      | zero => cases m'.2.2.2.2.2 with | zero => simp [qMvZero] | succ k => cases k <;> simp [qMvZero]
      | succ j => cases j with | zero => cases m'.2.2.2.2.2 <;> simp [qMvZero] | succ _ => simp [qMvZero]
  exact hsp _ hall

private theorem evalSqrtRDiagPosAux_eq (D B : Nat) :
    ∀ (ds : List Int) (ms : List Mon6) (acc : QuadMv4),
      evalSqrtRDiagPosAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) ds ms (qMvEvalKron D B acc) =
        qMvEvalKron D B (qMvAdd acc (sqrtRDiagMv ds ms))
  | [], _, acc => by simp [evalSqrtRDiagPosAux, sqrtRDiagMv, qMvAdd_zero]
  | _ :: _, [], acc => by simp [evalSqrtRDiagPosAux, sqrtRDiagMv, qMvAdd_zero]
  | d :: ds, m :: ms, acc => by
    unfold evalSqrtRDiagPosAux
    split_ifs with h0
    · have hd0 : d = 0 := intEq_sound h0
      subst hd0
      rw [evalSqrtRDiagPosAux_eq D B ds ms, sqrtRDiagMv, sparse6QuadMv_reduce_zero, qMvZero_add]
    · dsimp only
      rw [q4AddReducedPos_eq, evalSqrtRDiagPosAux_eq D B ds ms, sqrtRDiagMv, qMvAdd_assoc]

private theorem evalSqrtROffPosAux_eq (D B : Nat) (basis : List Mon6) (rOff : List (Nat × Nat × Int)) (acc : QuadMv4) :
    evalSqrtROffPosAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) basis rOff (qMvEvalKron D B acc) =
      qMvEvalKron D B (qMvAdd acc (sqrtROffMv basis rOff)) := by
  induction rOff generalizing acc with
  | nil => simp [evalSqrtROffPosAux, sqrtROffMv, qMvAdd_zero]
  | cons t ts ih =>
    rcases t with ⟨i, j, v⟩
    unfold evalSqrtROffPosAux
    split_ifs with h0
    · have hv0 : v = 0 := intEq_sound h0
      subst hv0
      rw [ih, sqrtROffMv, mul_zero, sparse6QuadMv_reduce_zero, qMvZero_add]
    · dsimp only
      rw [s_int_mul_eq, q4AddReducedPos_eq, ih, sqrtROffMv, qMvAdd_assoc]

private theorem evalSqrtROffBothAux_eq (D B : Nat) (basis : List Mon6) (rOff : List (Nat × Nat × Int)) (ap an : QuadMv4) :
    evalSqrtROffBothAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) basis rOff
        (qMvEvalKron D B ap) (qMvEvalKron D B an) =
      (qMvEvalKron D B (qMvAdd ap (sqrtROffMv basis rOff)),
       qMvEvalKron D B (qMvAdd an (qMvFlipD (sqrtROffMv basis rOff)))) := by
  induction rOff generalizing ap an with
  | nil => simp [evalSqrtROffBothAux, sqrtROffMv, qMvFlipD_zero, qMvAdd_zero]
  | cons t ts ih =>
    rcases t with ⟨i, j, v⟩
    unfold evalSqrtROffBothAux
    split_ifs with h0
    · have hv0 : v = 0 := intEq_sound h0
      subst hv0
      rw [ih, sqrtROffMv, mul_zero, sparse6QuadMv_reduce_zero, qMvZero_add]
    · dsimp only
      rw [s_int_mul_eq, q4AddReducedBoth_eq, ih, sqrtROffMv, qMvFlipD_add, qMvAdd_assoc, qMvAdd_assoc]

private theorem mon6QuadMv_flipD (m : Mon6) (c : ℤ) :
    qMvFlipD (mon6QuadMv m c) = qMvScale (if mon6OddD m then -1 else 1) (mon6QuadMv m c) := by
  rcases m with ⟨su, du, sv, dv, wu, wv⟩
  have h1 : ∀ wu' wv', flipD (MvPolynomial.C c * mon6BaseMv (su, du, sv, dv, wu', wv')) =
      MvPolynomial.C (if mon6OddD (su, du, sv, dv, wu', wv') then -1 else 1) *
        (MvPolynomial.C c * mon6BaseMv (su, du, sv, dv, wu', wv')) := by
    intro wu' wv'
    rw [map_mul, flipD_C, flipD_mon6BaseMv]
    split_ifs <;> simp <;> ring
  unfold qMvFlipD qMvScale mon6QuadMv
  cases wu with
  | zero =>
    cases wv with
    | zero => simp only [map_zero, mul_zero, h1]
    | succ k => cases k <;> simp only [map_zero, mul_zero, h1]
  | succ j =>
    cases j with
    | zero => cases wv <;> simp only [map_zero, mul_zero, h1]
    | succ _ => simp only [map_zero, mul_zero, h1]

private theorem sparse6QuadMv_flipD_even (terms : List (Mon6 × Int))
    (hev : ∀ t ∈ terms, (t.1.2.1 + t.1.2.2.2.1) % 2 = 0) :
    qMvFlipD (sparse6QuadMv terms) = sparse6QuadMv terms := by
  induction terms with
  | nil => simp [sparse6QuadMv, qMvFlipD_zero]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    rw [sparse6QuadMv, qMvFlipD_add, mon6QuadMv_flipD, ih (fun u hu => hev u (List.mem_cons_of_mem _ hu))]
    have hne : ¬ (mon6OddD m = true) := by
      rw [mon6OddD_iff]; have h0 := hev (m, c) (List.mem_cons_self ..); dsimp only at h0; omega
    rw [if_neg hne]
    unfold qMvScale; simp

private theorem sqrtRDiagMv_flipD : ∀ (ds : List Int) (ms : List Mon6),
    qMvFlipD (sqrtRDiagMv ds ms) = sqrtRDiagMv ds ms
  | [], _ => by simp [sqrtRDiagMv, qMvFlipD_zero]
  | _ :: _, [] => by simp [sqrtRDiagMv, qMvFlipD_zero]
  | d :: ds, m :: ms => by
    rw [sqrtRDiagMv, qMvFlipD_add, sqrtRDiagMv_flipD ds ms, sparse6QuadMv_flipD_even]
    intro t ht
    have hp := ((reduceTerm6_deg_l1_par (mulMon6Raw m m) d).1 t ht).2
    unfold mulMon6Raw at hp; dsimp only at hp; omega

private theorem allEvenDMult6_flipD (p : List (Mon6 × Int)) (h : allEvenDMult6 p = true) :
    qMvFlipD (sparse6QuadMv p) = sparse6QuadMv p := by
  refine sparse6QuadMv_flipD_even p ?_
  induction p with
  | nil => intro _ ht; nomatch ht
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    unfold allEvenDMult6 at h
    obtain ⟨hm, hts⟩ := (band_eq_true_iff _ _).mp h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · have hodd : ¬ (mon6OddD m = true) := by cases h0 : mon6OddD m <;> simp_all
      rw [mon6OddD_iff] at hodd; dsimp only; omega
    · exact ih hts u hu'

private theorem allSameParity6_colMv (par : Bool) :
    ∀ (cs : List Int) (ms : List Mon6),
      allSameParity6 par ms = true →
      qMvFlipD (sqrtColMv cs ms) = qMvScale (if par then -1 else 1) (sqrtColMv cs ms)
  | [], _, _ => by simp only [sqrtColMv, qMvFlipD_zero]; unfold qMvScale qMvZero; simp
  | _ :: _, [], _ => by simp only [sqrtColMv, qMvFlipD_zero]; unfold qMvScale qMvZero; simp
  | c :: cs, m :: ms, h => by
    unfold allSameParity6 at h
    obtain ⟨hm, hrest⟩ := (band_eq_true_iff _ _).mp h
    have hpar : mon6OddD m = par := beq_iff_eq.mp hm
    rw [sqrtColMv, qMvFlipD_add, mon6QuadMv_flipD, hpar, allSameParity6_colMv par cs ms hrest]
    unfold qMvAdd qMvScale; congr 1 <;> ring

private theorem allSameParity6_sumColsMv (par : Bool) (basis : List Mon6) (cols : List (List Int))
    (h : allSameParity6 par basis = true) :
    qMvFlipD (sumSqrtColsMv basis cols) = sumSqrtColsMv basis cols := by
  induction cols with
  | nil => simp [sumSqrtColsMv, qMvFlipD_zero]
  | cons col rest ih =>
    rw [sumSqrtColsMv, qMvFlipD_add, qMvFlipD_mul, allSameParity6_colMv par col basis h, ih]
    congr 1
    generalize sqrtColMv col basis = q
    rcases q with ⟨q00, q10, q01, q11⟩
    cases par
    · unfold qMvScale; simp
    · simp only [↓reduceIte, qMvScale, qMvMul, mulWuMv, map_neg, MvPolynomial.C_1,
        neg_mul, mul_neg, neg_neg, one_mul]

private theorem allSameParity6_rOffMv (par : Bool) (basis : List Mon6) (rOff : List (Nat × Nat × Int))
    (h : allSameParity6 par basis = true) (hbnd : checkOffBounds basis.length rOff = true) :
    qMvFlipD (sqrtROffMv basis rOff) = sqrtROffMv basis rOff := by
  have hall : ∀ idx < basis.length, mon6OddD (getMon6D basis idx) = par := by
    intro idx hlt
    unfold getMon6D
    rw [List.getD_eq_getElem _ _ hlt]
    have hmem : ∀ (ms : List Mon6), allSameParity6 par ms = true → ∀ m ∈ ms, mon6OddD m = par := by
      intro ms
      induction ms with
      | nil => intro _ _ hm; nomatch hm
      | cons x xs ih =>
        intro hms m hm; unfold allSameParity6 at hms
        obtain ⟨hx, hxs⟩ := (band_eq_true_iff _ _).mp hms
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact beq_iff_eq.mp hx
        · exact ih hxs m hm'
    exact hmem basis h _ (List.getElem_mem hlt)
  induction rOff with
  | nil => simp [sqrtROffMv, qMvFlipD, qMvZero]
  | cons t ts ih =>
    rcases t with ⟨i, j, v⟩
    unfold checkOffBounds at hbnd
    obtain ⟨hij_jb, hrest⟩ := (band_eq_true_iff _ _).mp hbnd
    obtain ⟨hij, hj⟩ := (band_eq_true_iff _ _).mp hij_jb
    have hij' : i < j := (blt_eq_true_iff _ _).mp hij
    have hj' : j < basis.length := (blt_eq_true_iff _ _).mp hj
    have hi' : i < basis.length := Nat.lt_trans hij' hj'
    rw [sqrtROffMv, qMvFlipD_add, ih hrest, sparse6QuadMv_flipD_even]
    intro u hu
    have hp := ((reduceTerm6_deg_l1_par _ (2 * v)).1 u hu).2
    have hpi := hall i hi'; have hpj := hall j hj'
    unfold mulMon6Raw at hp; dsimp only at hp
    cases par
    · have hi0 : ((getMon6D basis i).2.1 + (getMon6D basis i).2.2.2.1) % 2 ≠ 1 := fun h1 => by
        have := (mon6OddD_iff _).mpr h1; simp [hpi] at this
      have hj0 : ((getMon6D basis j).2.1 + (getMon6D basis j).2.2.2.1) % 2 ≠ 1 := fun h1 => by
        have := (mon6OddD_iff _).mpr h1; simp [hpj] at this
      omega
    · have hi1 := (mon6OddD_iff _).mp hpi
      have hj1 := (mon6OddD_iff _).mp hpj
      omega

private theorem evalSqrtBlockKron_eq (D B : Nat) (blk : SqrtSOSBlockKron)
    (hok : checkSqrtBlockStructKron D blk (expandLin6Prod blk.mult) = true) :
    evalSqrtBlockKron B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1))
      (expandLin6Prod blk.mult) blk = qMvEvalKron D B (sqrtBlockMv blk) := by
  unfold checkSqrtBlockStructKron at hok
  obtain ⟨_, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨_, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨_, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hrlen, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hdom, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨_, hinv⟩ := (band_eq_true_iff _ _).mp hok
  have hrlen' : blk.rDiag.length = blk.basis.length := (beq_eq_true_iff _ _).mp hrlen
  have hbnd : checkOffBounds blk.basis.length blk.rOff = true := by
    unfold checkDiagDom at hdom; rw [hrlen'] at hdom; exact ((band_eq_true_iff _ _).mp hdom).1
  have h0 : q4Zero = qMvEvalKron D B qMvZero := by simp [q4Zero, qMvEvalKron, qMvZero]
  unfold evalSqrtBlockKron sqrtBlockMv
  dsimp only
  split_ifs with hbi
  · rw [if_pos hbi] at hinv
    unfold checkSqrtBlockInvOk at hinv
    obtain ⟨hmult, hbas⟩ := (band_eq_true_iff _ _).mp hinv
    have hfl_g := allEvenDMult6_flipD _ hmult
    have hfl_q : qMvFlipD (qMvAdd (qMvScale blk.cScale (sumSqrtColsMv blk.basis blk.cCols))
        (qMvScale blk.rScale (qMvAdd (sqrtRDiagMv blk.rDiag blk.basis) (sqrtROffMv blk.basis blk.rOff)))) =
        qMvAdd (qMvScale blk.cScale (sumSqrtColsMv blk.basis blk.cCols))
        (qMvScale blk.rScale (qMvAdd (sqrtRDiagMv blk.rDiag blk.basis) (sqrtROffMv blk.basis blk.rOff))) := by
      cases hb : blk.basis with
      | nil =>
        have hoff : blk.rOff = [] := by
          cases ho : blk.rOff with
          | nil => rfl
          | cons t ts =>
            rcases t with ⟨i, j, v⟩
            rw [hb, ho] at hbnd; unfold checkOffBounds at hbnd
            obtain ⟨h1, _⟩ := (band_eq_true_iff _ _).mp hbnd
            obtain ⟨_, h2⟩ := (band_eq_true_iff _ _).mp h1
            have := (blt_eq_true_iff _ _).mp h2; simp at this
        have hsc : sumSqrtColsMv [] blk.cCols = qMvZero := by
          induction blk.cCols with
          | nil => rfl
          | cons _ _ ih => simp [sumSqrtColsMv, sqrtColMv, ih, qMvMul, mulWuMv, qMvAdd, qMvZero]
        simp [hb, hoff, hsc, sqrtRDiagMv, sqrtROffMv, qMvAdd, qMvScale, qMvFlipD, qMvZero]
      | cons m0 ms =>
        rw [hb] at hbas hbnd
        have hall : allSameParity6 (mon6OddD m0) (m0 :: ms) = true := by
          unfold allSameParity6; exact (band_eq_true_iff _ _).mpr ⟨beq_self_eq_true _, hbas⟩
        rw [qMvFlipD_add, qMvFlipD_scale, qMvFlipD_scale, qMvFlipD_add,
            allSameParity6_sumColsMv _ _ _ hall, sqrtRDiagMv_flipD,
            allSameParity6_rOffMv _ _ _ hall hbnd]
    rw [h0, q4AddReducedPos_eq, sumSqrtColsPosAux_eq, evalSqrtRDiagPosAux_eq, evalSqrtROffPosAux_eq,
        qMvZero_add, qMvZero_add, qMvZero_add, qMvZero_add,
        qMvEvalKron_add, qMvEvalKron_scale, qMvEvalKron_scale, qMvEvalKron_add,
        qMvEvalKron_mul, qMvEvalKron_scale]
    rw [qMvFlipD_mul, hfl_g, hfl_q]
    congr 1; unfold qMvScale qMvAdd; congr 1 <;> (simp only [map_ofNat]; ring)
  · rw [h0, q4AddReducedBoth_eq, sumSqrtColsBothAux_eq, evalSqrtRDiagPosAux_eq, evalSqrtROffBothAux_eq]
    dsimp only
    rw [qMvZero_add, qMvZero_add, qMvZero_add, qMvZero_add, qMvZero_add, qMvZero_add, qMvZero_add,
        qMvEvalKron_add, qMvEvalKron_add, qMvEvalKron_scale, qMvEvalKron_scale,
        qMvEvalKron_scale, qMvEvalKron_scale, qMvEvalKron_add, qMvEvalKron_add,
        qMvEvalKron_mul, qMvEvalKron_mul, qMvEvalKron_add]
    congr 1
    rw [qMvFlipD_mul, qMvFlipD_add, qMvFlipD_scale, qMvFlipD_scale, qMvFlipD_add, sqrtRDiagMv_flipD]

private theorem allBasis6Ok_sound {D multLen : Nat} {basis : List Mon6}
    (h : allBasis6Ok D multLen basis = true) :
    ∀ m ∈ basis, isCanon6 m ∧ 2 * mon6TotDeg m + multLen ≤ D := by
  induction basis with
  | nil => intro _ hm; nomatch hm
  | cons m ms ih =>
    unfold allBasis6Ok at h
    obtain ⟨hcan, hrest⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hdeg, hms⟩ := (band_eq_true_iff _ _).mp hrest
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · unfold mon6IsCanon at hcan
      obtain ⟨hu, hv⟩ := (band_eq_true_iff _ _).mp hcan
      have hu' : x.2.2.2.2.1 ≤ 1 := (s_ble_eq_true _ _).mp hu
      have hv' : x.2.2.2.2.2 ≤ 1 := (s_ble_eq_true _ _).mp hv
      exact ⟨⟨by omega, by omega⟩, (s_ble_eq_true _ _).mp hdeg⟩
    · exact ih hms x hx'

private theorem sqrtBlockMv_props {D : Nat} (blk : SqrtSOSBlockKron)
    (hok : checkSqrtBlockStructKron D blk (expandLin6Prod blk.mult) = true) :
    HasQuadDeg D (sqrtBlockMv blk) ∧
    qMvL1 (sqrtBlockMv blk) ≤ sqrtBlockKronL1 (expandLin6Prod blk.mult) blk ∧
    ∀ a b h k : ℝ, a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + k ∈ Icc (0 : ℝ) 1 → b - k ∈ Icc (0 : ℝ) 1 →
      let su := (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2
      let du := (Real.sqrt (a + h) - Real.sqrt (a - h)) / 2
      let sv := (Real.sqrt (b + k) + Real.sqrt (b - k)) / 2
      let dv := (Real.sqrt (b + k) - Real.sqrt (b - k)) / 2
      let wu := Real.sqrt a - su
      let wv := Real.sqrt b - sv
      0 ≤ qMvEvalReal su du sv dv wu wv (sqrtBlockMv blk) := by
  unfold checkSqrtBlockStructKron at hok
  obtain ⟨hc0, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hr0, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨_, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hrlen, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hdom, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hbas_ok, _⟩ := (band_eq_true_iff _ _).mp hok
  have hrlen' : blk.rDiag.length = blk.basis.length := (beq_eq_true_iff _ _).mp hrlen
  have hbnd : checkOffBounds blk.basis.length blk.rOff = true := by
    unfold checkDiagDom at hdom; rw [hrlen'] at hdom; exact ((band_eq_true_iff _ _).mp hdom).1
  have hbas := allBasis6Ok_sound hbas_ok
  let dHalf := (D - blk.mult.length) / 2
  have hbas_d : ∀ m ∈ blk.basis, isCanon6 m ∧ mon6TotDeg m ≤ dHalf := fun m hm => by
    have := hbas m hm; exact ⟨this.1, by omega⟩
  have hcol_deg : ∀ col, HasQuadDeg dHalf (sqrtColMv col blk.basis) := by
    intro col
    have hgen : ∀ (cs : List Int) (ms : List Mon6),
        (∀ m ∈ ms, isCanon6 m ∧ mon6TotDeg m ≤ dHalf) → HasQuadDeg dHalf (sqrtColMv cs ms) := by
      intro cs
      induction cs with
      | nil => intro ms _; exact hasQuadDeg_zero dHalf
      | cons c cs ih =>
        intro ms hms
        cases ms with
        | nil => exact hasQuadDeg_zero dHalf
        | cons m ms =>
          have hm := hms m (List.mem_cons_self ..)
          exact hasQuadDeg_add (mon6QuadMv_deg m c hm.1 hm.2) (ih ms fun x hx => hms x (List.mem_cons_of_mem _ hx))
    exact hgen col blk.basis hbas_d
  have hsc_deg : HasQuadDeg (dHalf + dHalf) (sumSqrtColsMv blk.basis blk.cCols) := by
    induction blk.cCols with
    | nil => exact hasQuadDeg_zero _
    | cons col rest ih => exact hasQuadDeg_add (hasQuadDeg_mul (hcol_deg col) (hcol_deg col)) ih
  have hrd_deg : HasQuadDeg (dHalf + dHalf) (sqrtRDiagMv blk.rDiag blk.basis) := by
    have hgen : ∀ (ds : List Int) (ms : List Mon6),
        (∀ m ∈ ms, isCanon6 m ∧ mon6TotDeg m ≤ dHalf) → HasQuadDeg (dHalf + dHalf) (sqrtRDiagMv ds ms) := by
      intro ds
      induction ds with
      | nil => intro ms _; exact hasQuadDeg_zero _
      | cons d ds ih =>
        intro ms hms
        cases ms with
        | nil => exact hasQuadDeg_zero _
        | cons m ms =>
          have hm := hms m (List.mem_cons_self ..)
          refine hasQuadDeg_add (sparse6QuadMv_deg _ (reduceTerm6_canon _ _) ?_)
            (ih ms fun x hx => hms x (List.mem_cons_of_mem _ hx))
          intro t ht
          have htd := ((reduceTerm6_deg_l1_par (mulMon6Raw m m) d).1 t ht).1
          have hd' := hm.2
          unfold mon6TotDeg at htd hd' ⊢; unfold mulMon6Raw at htd; dsimp only at htd; omega
    exact hgen blk.rDiag blk.basis hbas_d
  have hget_bas : ∀ idx, isCanon6 (getMon6D blk.basis idx) ∧ mon6TotDeg (getMon6D blk.basis idx) ≤ dHalf := by
    intro idx; unfold getMon6D
    by_cases hlt : idx < blk.basis.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hbas_d _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; simp [isCanon6, mon6TotDeg]
  have hro_deg : HasQuadDeg (dHalf + dHalf) (sqrtROffMv blk.basis blk.rOff) := by
    induction blk.rOff with
    | nil => exact hasQuadDeg_zero _
    | cons t ts ih =>
      rcases t with ⟨i, j, v⟩
      refine hasQuadDeg_add (sparse6QuadMv_deg _ (reduceTerm6_canon _ _) ?_) ih
      intro u hu
      have hud := ((reduceTerm6_deg_l1_par _ (2 * v)).1 u hu).1
      have hi := (hget_bas i).2; have hj := (hget_bas j).2
      unfold mon6TotDeg at hud hi hj ⊢; unfold mulMon6Raw at hud; dsimp only at hud; omega
  have hg_deg : HasQuadDeg blk.mult.length (sparse6QuadMv (expandLin6Prod blk.mult)) :=
    sparse6QuadMv_deg _ (fun t ht => (expandLin6Prod_canon_deg blk.mult t ht).1)
      (fun t ht => (expandLin6Prod_canon_deg blk.mult t ht).2)
  have hgq_deg : HasQuadDeg D
      (qMvMul (sparse6QuadMv (expandLin6Prod blk.mult))
        (qMvAdd (qMvScale blk.cScale (sumSqrtColsMv blk.basis blk.cCols))
                (qMvScale blk.rScale (qMvAdd (sqrtRDiagMv blk.rDiag blk.basis) (sqrtROffMv blk.basis blk.rOff))))) := by
    by_cases hne : blk.basis = []
    · have hoff : blk.rOff = [] := by
        cases ho : blk.rOff with
        | nil => rfl
        | cons t ts =>
          rcases t with ⟨i, j, v⟩; rw [hne, ho] at hbnd; unfold checkOffBounds at hbnd
          obtain ⟨h1, _⟩ := (band_eq_true_iff _ _).mp hbnd
          obtain ⟨_, h2⟩ := (band_eq_true_iff _ _).mp h1
          have := (blt_eq_true_iff _ _).mp h2; simp at this
      have hsc0 : sumSqrtColsMv [] blk.cCols = qMvZero := by
        induction blk.cCols with
        | nil => rfl
        | cons _ _ ih => simp [sumSqrtColsMv, sqrtColMv, ih, qMvMul, mulWuMv, qMvAdd, qMvZero]
      have hzero : qMvMul (sparse6QuadMv (expandLin6Prod blk.mult))
          (qMvAdd (qMvScale blk.cScale (sumSqrtColsMv blk.basis blk.cCols))
                  (qMvScale blk.rScale (qMvAdd (sqrtRDiagMv blk.rDiag blk.basis) (sqrtROffMv blk.basis blk.rOff)))) = qMvZero := by
        simp [hne, hoff, hsc0, sqrtRDiagMv, sqrtROffMv, qMvAdd, qMvScale, qMvMul, mulWuMv, qMvZero]
      rw [hzero]; exact hasQuadDeg_zero D
    · obtain ⟨m0, hm0⟩ := List.exists_mem_of_ne_nil blk.basis hne
      have hml : blk.mult.length ≤ D := by have := (hbas m0 hm0).2; omega
      exact hasQuadDeg_mono
        (hasQuadDeg_mul hg_deg (hasQuadDeg_add (hasQuadDeg_scale _ hsc_deg)
          (hasQuadDeg_scale _ (hasQuadDeg_add hrd_deg hro_deg)))) (by omega)
  refine ⟨hasQuadDeg_add hgq_deg (hasQuadDeg_flipD hgq_deg), ?_, ?_⟩
  · -- L1 bound
    have hcol_l1 : ∀ (cs : List Int) (ms : List Mon6), qMvL1 (sqrtColMv cs ms) ≤ listIntL1 cs := by
      intro cs
      induction cs with
      | nil => intro ms; simp [sqrtColMv, qMvL1, qMvZero, l1Norm4_zero]
      | cons c cs ih =>
        intro ms; cases ms with
        | nil => simp [sqrtColMv, qMvL1, qMvZero, l1Norm4_zero]
        | cons m ms =>
          have hsh : listIntL1 (c :: cs) = c.natAbs + listIntL1 cs := by
            unfold listIntL1; simp only [listIntL1Aux, withNat_eq, zero_add]
            have hgen : ∀ (xs : List Int) (acc : Nat), listIntL1Aux xs acc = acc + listIntL1Aux xs 0 := by
              intro xs; induction xs with
              | nil => intro acc; simp [listIntL1Aux]
              | cons y ys ihy =>
                intro acc; simp only [listIntL1Aux, withNat_eq, zero_add]
                rw [ihy (acc + y.natAbs), ihy y.natAbs]; omega
            exact hgen cs c.natAbs
          rw [sqrtColMv, hsh]
          exact (qMvL1_add _ _).trans (by rw [mon6QuadMv_l1]; exact Nat.add_le_add_left (ih ms) _)
    have hsc_l1 : qMvL1 (sumSqrtColsMv blk.basis blk.cCols) ≤ 9 * sumColL1SqAux blk.cCols 0 := by
      have hsh : ∀ (cols : List (List Int)) (acc : Nat), sumColL1SqAux cols acc = acc + sumColL1SqAux cols 0 := by
        intro cols; induction cols with
        | nil => intro acc; simp [sumColL1SqAux]
        | cons col rest ih =>
          intro acc; simp only [sumColL1SqAux, withNat_eq, zero_add]
          rw [ih (acc + listIntL1 col * listIntL1 col), ih (listIntL1 col * listIntL1 col)]; omega
      induction blk.cCols with
      | nil => simp [sumSqrtColsMv, qMvL1, qMvZero, l1Norm4_zero]
      | cons col rest ih =>
        simp only [sumSqrtColsMv, sumColL1SqAux, withNat_eq, zero_add]
        rw [hsh rest (listIntL1 col * listIntL1 col), Nat.mul_add]
        refine (qMvL1_add _ _).trans (Nat.add_le_add ?_ ih)
        have h1 := hcol_l1 col blk.basis
        have hm := qMvL1_mul (sqrtColMv col blk.basis) (sqrtColMv col blk.basis)
        nlinarith
    have hrd_l1 : qMvL1 (sqrtRDiagMv blk.rDiag blk.basis) ≤ 9 * listIntL1 blk.rDiag := by
      have hgen : ∀ (ds : List Int) (ms : List Mon6),
          (∀ m ∈ ms, isCanon6 m) → qMvL1 (sqrtRDiagMv ds ms) ≤ 9 * listIntL1 ds := by
        intro ds; induction ds with
        | nil => intro ms _; simp [sqrtRDiagMv, qMvL1, qMvZero, l1Norm4_zero]
        | cons d ds ih =>
          intro ms hms; cases ms with
          | nil => simp [sqrtRDiagMv, qMvL1, qMvZero, l1Norm4_zero]
          | cons m ms =>
            have hsh : listIntL1 (d :: ds) = d.natAbs + listIntL1 ds := by
              unfold listIntL1; simp only [listIntL1Aux, withNat_eq, zero_add]
              have hax : ∀ (xs : List Int) (acc : Nat), listIntL1Aux xs acc = acc + listIntL1Aux xs 0 := by
                intro xs; induction xs with
                | nil => intro acc; simp [listIntL1Aux]
                | cons y ys ihy =>
                  intro acc; simp only [listIntL1Aux, withNat_eq, zero_add]
                  rw [ihy (acc + y.natAbs), ihy y.natAbs]; omega
              exact hax ds d.natAbs
            rw [sqrtRDiagMv, hsh, Nat.mul_add]
            refine (qMvL1_add _ _).trans (Nat.add_le_add ?_ (ih ms fun x hx => hms x (List.mem_cons_of_mem _ hx)))
            have hcm := hms m (List.mem_cons_self ..)
            refine (sparse6QuadMv_l1 _).trans ((reduceTerm6_deg_l1_par _ d).2 ?_ ?_) <;>
              (unfold mulMon6Raw; dsimp only; rcases hcm with ⟨h1, h2⟩; omega)
      exact hgen blk.rDiag blk.basis (fun m hm => (hbas_d m hm).1)
    have hro_l1 : qMvL1 (sqrtROffMv blk.basis blk.rOff) ≤ 9 * (2 * rOffL1Aux blk.rOff 0) := by
      have hsh : ∀ (ro : List (Nat × Nat × Int)) (acc : Nat), rOffL1Aux ro acc = acc + rOffL1Aux ro 0 := by
        intro ro; induction ro with
        | nil => intro acc; simp [rOffL1Aux]
        | cons t ts ih =>
          intro acc; rcases t with ⟨i, j, v⟩
          simp only [rOffL1Aux, withNat_eq, zero_add]
          rw [ih (acc + v.natAbs), ih v.natAbs]; omega
      induction blk.rOff with
      | nil => simp [sqrtROffMv, qMvL1, qMvZero, l1Norm4_zero]
      | cons t ts ih =>
        rcases t with ⟨i, j, v⟩
        simp only [sqrtROffMv, rOffL1Aux, withNat_eq, zero_add]
        rw [hsh ts v.natAbs]
        refine (qMvL1_add _ _).trans ?_
        have hci := (hget_bas i).1; have hcj := (hget_bas j).1
        have hr : qMvL1 (sparse6QuadMv (reduceTerm6 (mulMon6Raw (getMon6D blk.basis i) (getMon6D blk.basis j)) (2 * v))) ≤
            9 * (2 * v).natAbs :=
          (sparse6QuadMv_l1 _).trans ((reduceTerm6_deg_l1_par _ (2 * v)).2
            (by unfold mulMon6Raw; dsimp only; rcases hci with ⟨a1, _⟩; rcases hcj with ⟨b1, _⟩; omega)
            (by unfold mulMon6Raw; dsimp only; rcases hci with ⟨_, a2⟩; rcases hcj with ⟨_, b2⟩; omega))
        have h2v : (2 * v).natAbs = 2 * v.natAbs := by rw [Int.natAbs_mul]; rfl
        rw [h2v] at hr; omega
    unfold sqrtBlockMv sqrtBlockKronL1
    dsimp only
    set p := qMvMul (sparse6QuadMv (expandLin6Prod blk.mult))
      (qMvAdd (qMvScale blk.cScale (sumSqrtColsMv blk.basis blk.cCols))
              (qMvScale blk.rScale (qMvAdd (sqrtRDiagMv blk.rDiag blk.basis) (sqrtROffMv blk.basis blk.rOff))))
    have hfl := qMvL1_flipD p
    have hadd := qMvL1_add p (qMvFlipD p)
    have hp : qMvL1 p ≤ 9 * sparse6L1Aux (expandLin6Prod blk.mult) 0 *
        (9 * blk.cScale.natAbs * sumColL1SqAux blk.cCols 0 +
         9 * blk.rScale.natAbs * (listIntL1 blk.rDiag + 2 * rOffL1Aux blk.rOff 0)) := by
      have h1 := qMvL1_mul (sparse6QuadMv (expandLin6Prod blk.mult))
        (qMvAdd (qMvScale blk.cScale (sumSqrtColsMv blk.basis blk.cCols))
                (qMvScale blk.rScale (qMvAdd (sqrtRDiagMv blk.rDiag blk.basis) (sqrtROffMv blk.basis blk.rOff))))
      have hg := sparse6QuadMv_l1 (expandLin6Prod blk.mult)
      have hq : qMvL1 (qMvAdd (qMvScale blk.cScale (sumSqrtColsMv blk.basis blk.cCols))
          (qMvScale blk.rScale (qMvAdd (sqrtRDiagMv blk.rDiag blk.basis) (sqrtROffMv blk.basis blk.rOff)))) ≤
          9 * blk.cScale.natAbs * sumColL1SqAux blk.cCols 0 +
          9 * blk.rScale.natAbs * (listIntL1 blk.rDiag + 2 * rOffL1Aux blk.rOff 0) := by
        refine (qMvL1_add _ _).trans (Nat.add_le_add ?_ ?_)
        · have := (qMvL1_scale blk.cScale _).trans (Nat.mul_le_mul_left _ hsc_l1); nlinarith
        · have := (qMvL1_scale blk.rScale _).trans
            (Nat.mul_le_mul_left _ ((qMvL1_add _ _).trans (Nat.add_le_add hrd_l1 hro_l1))); nlinarith
      nlinarith
    nlinarith
  · -- Nonnegativity over ℝ
    intro a b h k hahp hahm hbkp hbkm su du sv dv wu wv
    have ha_nn : 0 ≤ a := by linarith [hahp.1, hahm.1]
    have hb_nn : 0 ≤ b := by linarith [hbkp.1, hbkm.1]
    have hwu_id : wu ^ 2 = du ^ 2 - 2 * su * wu := by
      have hsq : Real.sqrt a ^ 2 = su ^ 2 + du ^ 2 := by
        dsimp only [su, du]
        rw [Real.sq_sqrt ha_nn]
        have hp : Real.sqrt (a + h) ^ 2 = a + h := Real.sq_sqrt hahp.1
        have hm : Real.sqrt (a - h) ^ 2 = a - h := Real.sq_sqrt hahm.1
        nlinarith
      dsimp only [wu]; nlinarith
    have hwv_id : wv ^ 2 = dv ^ 2 - 2 * sv * wv := by
      have hsq : Real.sqrt b ^ 2 = sv ^ 2 + dv ^ 2 := by
        dsimp only [sv, dv]
        rw [Real.sq_sqrt hb_nn]
        have hp : Real.sqrt (b + k) ^ 2 = b + k := Real.sq_sqrt hbkp.1
        have hm : Real.sqrt (b - k) ^ 2 = b - k := Real.sq_sqrt hbkm.1
        nlinarith
      dsimp only [wv]; nlinarith
    have hpt : ∀ (du' dv' : ℝ)
        (h_id_u : wu ^ 2 = du' ^ 2 - 2 * su * wu) (h_id_v : wv ^ 2 = dv' ^ 2 - 2 * sv * wv)
        (hg_nn : 0 ≤ evalSparse6 (expandLin6Prod blk.mult) su du' sv dv' wu wv),
        0 ≤ qMvEvalReal su du' sv dv' wu wv
          (qMvMul (sparse6QuadMv (expandLin6Prod blk.mult))
            (qMvAdd (qMvScale blk.cScale (sumSqrtColsMv blk.basis blk.cCols))
                    (qMvScale blk.rScale (qMvAdd (sqrtRDiagMv blk.rDiag blk.basis) (sqrtROffMv blk.basis blk.rOff))))) := by
      intro du' dv' hiu hiv hgnn
      rw [qMvEvalReal_mul hiu hiv, sparse6QuadMv_eval_real _ (fun t ht => (expandLin6Prod_canon_deg blk.mult t ht).1),
          qMvEvalReal_add, qMvEvalReal_scale, qMvEvalReal_scale, qMvEvalReal_add]
      have hsc_nn : 0 ≤ qMvEvalReal su du' sv dv' wu wv (sumSqrtColsMv blk.basis blk.cCols) := by
        induction blk.cCols with
        | nil => simp [sumSqrtColsMv, qMvEvalReal, qMvZero]
        | cons col rest ih =>
          rw [sumSqrtColsMv, qMvEvalReal_add, qMvEvalReal_mul hiu hiv]
          exact add_nonneg (mul_self_nonneg _) ih
      have hrd_eq : qMvEvalReal su du' sv dv' wu wv (sqrtRDiagMv blk.rDiag blk.basis) =
          quadDiag blk.rDiag (blk.basis.map fun m => evalMon6 m su du' sv dv' wu wv) := by
        have hgen : ∀ (ds : List Int) (ms : List Mon6),
            qMvEvalReal su du' sv dv' wu wv (sqrtRDiagMv ds ms) =
              quadDiag ds (ms.map fun m => evalMon6 m su du' sv dv' wu wv) := by
          intro ds; induction ds with
          | nil => intro ms; simp [sqrtRDiagMv, qMvEvalReal, qMvZero, quadDiag]
          | cons d ds ih =>
            intro ms; cases ms with
            | nil => simp [sqrtRDiagMv, qMvEvalReal, qMvZero, quadDiag]
            | cons m ms =>
              rw [sqrtRDiagMv, qMvEvalReal_add, sparse6QuadMv_eval_real _ (reduceTerm6_canon _ _),
                  reduceTerm6_sound hiu hiv, ih ms]
              have hsq : evalMon6 (mulMon6Raw m m) su du' sv dv' wu wv =
                  evalMon6 m su du' sv dv' wu wv * evalMon6 m su du' sv dv' wu wv := by
                simp [evalMon6, mulMon6Raw, pow_add]; ring
              rw [hsq, List.map_cons]
              unfold quadDiag; simp only [List.zip_cons_cons, List.foldl_cons, zero_add]
              rw [foldl_add_shift_s (init := (d : ℝ) * evalMon6 m su du' sv dv' wu wv * evalMon6 m su du' sv dv' wu wv)]
              ring
        exact hgen blk.rDiag blk.basis
      have hro_eq : qMvEvalReal su du' sv dv' wu wv (sqrtROffMv blk.basis blk.rOff) =
          quadOff blk.rOff (blk.basis.map fun m => evalMon6 m su du' sv dv' wu wv) := by
        have hget : ∀ idx < blk.basis.length, evalMon6 (getMon6D blk.basis idx) su du' sv dv' wu wv =
            (blk.basis.map fun m => evalMon6 m su du' sv dv' wu wv).getD idx 0 := by
          intro idx hlt; unfold getMon6D
          rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
        have hgen : ∀ (ro : List (Nat × Nat × Int)), checkOffBounds blk.basis.length ro = true →
            qMvEvalReal su du' sv dv' wu wv (sqrtROffMv blk.basis ro) =
              quadOff ro (blk.basis.map fun m => evalMon6 m su du' sv dv' wu wv) := by
          intro ro; induction ro with
          | nil => intro _; simp [sqrtROffMv, qMvEvalReal, qMvZero, quadOff]
          | cons t ts ih =>
            intro hro; rcases t with ⟨i, j, v⟩
            unfold checkOffBounds at hro
            obtain ⟨hij_jb, hrest⟩ := (band_eq_true_iff _ _).mp hro
            obtain ⟨hij, hj⟩ := (band_eq_true_iff _ _).mp hij_jb
            have hj' : j < blk.basis.length := (blt_eq_true_iff _ _).mp hj
            have hi' : i < blk.basis.length := Nat.lt_trans ((blt_eq_true_iff _ _).mp hij) hj'
            rw [sqrtROffMv, qMvEvalReal_add, sparse6QuadMv_eval_real _ (reduceTerm6_canon _ _),
                reduceTerm6_sound hiu hiv, ih hrest]
            have hmul : evalMon6 (mulMon6Raw (getMon6D blk.basis i) (getMon6D blk.basis j)) su du' sv dv' wu wv =
                evalMon6 (getMon6D blk.basis i) su du' sv dv' wu wv *
                evalMon6 (getMon6D blk.basis j) su du' sv dv' wu wv := by
              simp [evalMon6, mulMon6Raw, pow_add]; ring
            rw [hmul, hget i hi', hget j hj']
            unfold quadOff; simp only [List.foldl_cons, zero_add]
            rw [foldl_add_shift_s
              (init := 2 * (v : ℝ) * (blk.basis.map fun m => evalMon6 m su du' sv dv' wu wv).getD i 0 *
                (blk.basis.map fun m => evalMon6 m su du' sv dv' wu wv).getD j 0)
              (f := fun (t : Nat × Nat × Int) => 2 * (t.2.2 : ℝ) *
                (blk.basis.map fun m => evalMon6 m su du' sv dv' wu wv).getD t.1 0 *
                (blk.basis.map fun m => evalMon6 m su du' sv dv' wu wv).getD t.2.1 0)]
            push_cast; ring
        exact hgen blk.rOff hbnd
      rw [hrd_eq, hro_eq]
      have hdd := quadDiagDom_nonneg (vals := blk.basis.map fun m => evalMon6 m su du' sv dv' wu wv)
        (by rw [hrlen', List.length_map]) hdom
      exact mul_nonneg hgnn (add_nonneg (mul_nonneg (intNonneg_sound hc0) hsc_nn)
        (mul_nonneg (intNonneg_sound hr0) hdd))
    unfold sqrtBlockMv; dsimp only
    rw [qMvEvalReal_add, qMvEvalReal_flipD]
    have hg1 := evalSparse6_expandLin6Prod_nonneg blk.mult hahp hahm hbkp hbkm
    have hg2 : 0 ≤ evalSparse6 (expandLin6Prod blk.mult) su (-du) sv (-dv) wu wv := by
      have h' := evalSparse6_expandLin6Prod_nonneg blk.mult
        (h := -h) (k := -k) (by simpa [sub_eq_add_neg] using hahm) (by simpa [sub_neg_eq_add] using hahp)
        (by simpa [sub_eq_add_neg] using hbkm) (by simpa [sub_neg_eq_add] using hbkp)
      have e1 : (Real.sqrt (a + -h) + Real.sqrt (a - -h)) / 2 = su := by
        dsimp only [su]; rw [← sub_eq_add_neg, sub_neg_eq_add]; ring
      have e2 : (Real.sqrt (a + -h) - Real.sqrt (a - -h)) / 2 = -du := by
        dsimp only [du]; rw [← sub_eq_add_neg, sub_neg_eq_add]; ring
      have e3 : (Real.sqrt (b + -k) + Real.sqrt (b - -k)) / 2 = sv := by
        dsimp only [sv]; rw [← sub_eq_add_neg, sub_neg_eq_add]; ring
      have e4 : (Real.sqrt (b + -k) - Real.sqrt (b - -k)) / 2 = -dv := by
        dsimp only [dv]; rw [← sub_eq_add_neg, sub_neg_eq_add]; ring
      have e5 : Real.sqrt a - (Real.sqrt (a + -h) + Real.sqrt (a - -h)) / 2 = wu := by rw [e1]
      have e6 : Real.sqrt b - (Real.sqrt (b + -k) + Real.sqrt (b - -k)) / 2 = wv := by rw [e3]
      simpa only [e1, e2, e3, e4, e5, e6] using h'
    exact add_nonneg (hpt du dv hwu_id hwv_id hg1)
      (hpt (-du) (-dv) (by simpa [neg_sq] using hwu_id) (by simpa [neg_sq] using hwv_id) hg2)

/-! ### Formal `QuadMv4` for `2 * lhsScale * rDen * pDen * Δ_r[P(√a, √b)]` -/

noncomputable def sqrtPosMvQ (rNum rDen c2 : Int) (i j p : Nat) : Nat → QuadMv4
  | 0 =>
    if Nat.beq (Nat.mod p 2) 0 then
      mon6QuadMv (i - p, p, j, 0, 0, 0) (c2 * rDen * Int.ofNat (chooseNat i p))
    else qMvZero
  | q + 1 =>
    let q' := q + 1
    let prev := sqrtPosMvQ rNum rDen c2 i j p q
    let pOdd := Nat.beq (Nat.mod p 2) 1
    let qOdd := Nat.beq (Nat.mod q' 2) 1
    if Bool.and (!pOdd) (!qOdd) then
      qMvAdd prev (mon6QuadMv (i - p, p, j - q', q', 0, 0) (c2 * rDen * Int.ofNat (chooseNat i p * chooseNat j q')))
    else if Bool.and pOdd qOdd then
      qMvAdd prev (mon6QuadMv (i - p, p, j - q', q', 0, 0) (c2 * rNum * Int.ofNat (chooseNat i p * chooseNat j q')))
    else prev

noncomputable def sqrtPosMvP (rNum rDen c2 : Int) (i j : Nat) : Nat → QuadMv4
  | 0 => sqrtPosMvQ rNum rDen c2 i j 0 j
  | p + 1 => qMvAdd (sqrtPosMvP rNum rDen c2 i j p) (sqrtPosMvQ rNum rDen c2 i j (p + 1) j)

noncomputable def sqrtNegMvLeaf (w : Int) (su du sv dv eu ev : Nat) : QuadMv4 :=
  match eu, ev with
  | 0, 0 => mon6QuadMv (su, du, sv, dv, 0, 0) w
  | 1, 0 => qMvAdd (mon6QuadMv (su + 1, du, sv, dv, 0, 0) w) (mon6QuadMv (su, du, sv, dv, 1, 0) w)
  | 0, 1 => qMvAdd (mon6QuadMv (su, du, sv + 1, dv, 0, 0) w) (mon6QuadMv (su, du, sv, dv, 0, 1) w)
  | _, _ =>
    qMvAdd (qMvAdd (qMvAdd (mon6QuadMv (su + 1, du, sv + 1, dv, 0, 0) w)
                           (mon6QuadMv (su + 1, du, sv, dv, 0, 1) w))
                   (mon6QuadMv (su, du, sv + 1, dv, 1, 0) w))
           (mon6QuadMv (su, du, sv, dv, 1, 1) w)

noncomputable def sqrtNegMvKv (ncr : Int) (nu nv eu ev ku : Nat) : Nat → QuadMv4
  | 0 => sqrtNegMvLeaf (ncr * Int.ofNat (chooseNat nu ku)) (2 * (nu - ku)) (2 * ku) (2 * nv) 0 eu ev
  | kv + 1 =>
    qMvAdd (sqrtNegMvKv ncr nu nv eu ev ku kv)
      (sqrtNegMvLeaf (ncr * Int.ofNat (chooseNat nu ku * chooseNat nv (kv + 1)))
        (2 * (nu - ku)) (2 * ku) (2 * (nv - (kv + 1))) (2 * (kv + 1)) eu ev)

noncomputable def sqrtNegMvKu (ncr : Int) (nu nv eu ev : Nat) : Nat → QuadMv4
  | 0 => sqrtNegMvKv ncr nu nv eu ev 0 nv
  | ku + 1 => qMvAdd (sqrtNegMvKu ncr nu nv eu ev ku) (sqrtNegMvKv ncr nu nv eu ev (ku + 1) nv)

noncomputable def sqrtLhsMv (rNum : Int) (rDen lhsScale : Nat) (pTerms : List (Nat × Nat × Int)) : QuadMv4 :=
  pTerms.foldl (fun acc (i, j, c) =>
    let c2 := Int.ofNat (2 * lhsScale) * c
    qMvAdd (qMvAdd acc (sqrtPosMvP rNum (Int.ofNat rDen) c2 i j i))
      (sqrtNegMvKu (-(c2 * Int.ofNat rDen)) (i / 2) (j / 2) (i % 2) (j % 2) (i / 2))) qMvZero

private theorem evalSqrtPosKronQ_eq (D B : Nat) (rNum rDen c2 : Int) (i j p : Nat) :
    ∀ (q : Nat) (acc : QuadMv4),
      evalSqrtPosKronQ B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) rNum rDen c2 i j p q (qMvEvalKron D B acc) =
        qMvEvalKron D B (qMvAdd acc (sqrtPosMvQ rNum rDen c2 i j p q))
  | 0, acc => by
    unfold evalSqrtPosKronQ sqrtPosMvQ
    split_ifs
    · exact q4AddCanonMon_eq D B _ _ acc
    · rw [qMvAdd_zero]
  | q + 1, acc => by
    unfold evalSqrtPosKronQ sqrtPosMvQ; dsimp only
    rw [evalSqrtPosKronQ_eq D B rNum rDen c2 i j p q acc]
    split_ifs
    · rw [q4AddCanonMon_eq, qMvAdd_assoc]
    · rw [q4AddCanonMon_eq, qMvAdd_assoc]
    · rfl

private theorem evalSqrtPosKronP_eq (D B : Nat) (rNum rDen c2 : Int) (i j : Nat) :
    ∀ (p : Nat) (acc : QuadMv4),
      evalSqrtPosKronP B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) rNum rDen c2 i j p (qMvEvalKron D B acc) =
        qMvEvalKron D B (qMvAdd acc (sqrtPosMvP rNum rDen c2 i j p))
  | 0, acc => evalSqrtPosKronQ_eq D B rNum rDen c2 i j 0 j acc
  | p + 1, acc => by
    unfold evalSqrtPosKronP sqrtPosMvP
    rw [evalSqrtPosKronP_eq D B rNum rDen c2 i j p acc, evalSqrtPosKronQ_eq, qMvAdd_assoc]

private theorem evalSqrtNegKronLeaf_eq (D B : Nat) (w : Int) (su du sv dv eu ev : Nat) (acc : QuadMv4) :
    evalSqrtNegKronLeaf B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) w su du sv dv eu ev (qMvEvalKron D B acc) =
      qMvEvalKron D B (qMvAdd acc (sqrtNegMvLeaf w su du sv dv eu ev)) := by
  unfold evalSqrtNegKronLeaf sqrtNegMvLeaf
  cases eu with
  | zero =>
    cases ev with
    | zero => exact q4AddCanonMon_eq D B _ _ acc
    | succ k => cases k <;> simp [q4AddCanonMon_eq, qMvAdd_assoc]
  | succ j =>
    cases j with
    | zero => cases ev <;> simp [q4AddCanonMon_eq, qMvAdd_assoc]
    | succ _ => simp [q4AddCanonMon_eq, qMvAdd_assoc]

private theorem evalSqrtNegKronKv_eq (D B : Nat) (ncr : Int) (nu nv eu ev ku : Nat) :
    ∀ (kv : Nat) (acc : QuadMv4),
      evalSqrtNegKronKv B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) ncr nu nv eu ev ku kv (qMvEvalKron D B acc) =
        qMvEvalKron D B (qMvAdd acc (sqrtNegMvKv ncr nu nv eu ev ku kv))
  | 0, acc => evalSqrtNegKronLeaf_eq D B _ _ _ _ _ eu ev acc
  | kv + 1, acc => by
    unfold evalSqrtNegKronKv sqrtNegMvKv; dsimp only
    rw [evalSqrtNegKronKv_eq D B ncr nu nv eu ev ku kv acc, evalSqrtNegKronLeaf_eq, qMvAdd_assoc]

private theorem evalSqrtNegKronKu_eq (D B : Nat) (ncr : Int) (nu nv eu ev : Nat) :
    ∀ (ku : Nat) (acc : QuadMv4),
      evalSqrtNegKronKu B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) ncr nu nv eu ev ku (qMvEvalKron D B acc) =
        qMvEvalKron D B (qMvAdd acc (sqrtNegMvKu ncr nu nv eu ev ku))
  | 0, acc => evalSqrtNegKronKv_eq D B ncr nu nv eu ev 0 nv acc
  | ku + 1, acc => by
    unfold evalSqrtNegKronKu sqrtNegMvKu
    rw [evalSqrtNegKronKu_eq D B ncr nu nv eu ev ku acc, evalSqrtNegKronKv_eq, qMvAdd_assoc]

private theorem evalSqrtLhsKron_eq (D B : Nat) (rNum : Int) (rDen lhsScale : Nat)
    (pTerms : List (Nat × Nat × Int)) :
    evalSqrtLhsKron B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) rNum rDen lhsScale pTerms =
      qMvEvalKron D B (sqrtLhsMv rNum rDen lhsScale pTerms) := by
  unfold evalSqrtLhsKron sqrtLhsMv
  have hgen : ∀ (ps : List (Nat × Nat × Int)) (acc : QuadMv4),
      ps.foldl (fun a (i, j, c) =>
        withInt (Int.ofNat (2 * lhsScale) * c) fun c2 =>
          let a1 := evalSqrtPosKronP B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) rNum (Int.ofNat rDen) c2 i j i a
          withInt (-(c2 * Int.ofNat rDen)) fun ncr =>
            evalSqrtNegKronKu B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2) a1)
        (qMvEvalKron D B acc) =
      qMvEvalKron D B (ps.foldl (fun a (i, j, c) =>
        let c2 := Int.ofNat (2 * lhsScale) * c
        qMvAdd (qMvAdd a (sqrtPosMvP rNum (Int.ofNat rDen) c2 i j i))
          (sqrtNegMvKu (-(c2 * Int.ofNat rDen)) (i / 2) (j / 2) (i % 2) (j % 2) (i / 2))) acc) := by
    intro ps
    induction ps with
    | nil => intro acc; rfl
    | cons t ts ih =>
      intro acc; rcases t with ⟨i, j, c⟩
      rw [List.foldl_cons, List.foldl_cons]
      dsimp only
      rw [withInt_eq, evalSqrtPosKronP_eq, withInt_eq, evalSqrtNegKronKu_eq]
      exact ih _
  have h0 : q4Zero = qMvEvalKron D B qMvZero := by simp [q4Zero, qMvEvalKron, qMvZero]
  rw [h0]
  exact hgen pTerms qMvZero

private theorem sqrtPosMv_deg_l1 {D : Nat} {rNum : Int} {rDen : Nat} (c2 : Int)
    (hr : rNum.natAbs ≤ rDen) {i j : Nat} (hij : i + j ≤ D) :
    HasQuadDeg D (sqrtPosMvP rNum (Int.ofNat rDen) c2 i j i) ∧
    qMvL1 (sqrtPosMvP rNum (Int.ofNat rDen) c2 i j i) ≤ c2.natAbs * rDen * 2 ^ (i + j) := by
  have hQ : ∀ p ≤ i, ∀ q ≤ j,
      HasQuadDeg D (sqrtPosMvQ rNum (Int.ofNat rDen) c2 i j p q) ∧
      qMvL1 (sqrtPosMvQ rNum (Int.ofNat rDen) c2 i j p q) ≤
        c2.natAbs * rDen * chooseNat i p * (∑ k ∈ Finset.range (q + 1), chooseNat j k) := by
    intro p hp q
    induction q with
    | zero =>
      intro _
      unfold sqrtPosMvQ
      simp only [Nat.zero_add, Finset.sum_range_one, chooseNat, mul_one]
      split_ifs
      · refine ⟨mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega), ?_⟩
        rw [mon6QuadMv_l1, Int.natAbs_mul, Int.natAbs_mul]
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; exact le_rfl
      · exact ⟨hasQuadDeg_zero D, by simp [qMvL1, qMvZero, l1Norm4_zero]⟩
    | succ q ih =>
      intro hq
      obtain ⟨hd0, hl0⟩ := ih (by omega)
      unfold sqrtPosMvQ; dsimp only
      rw [Finset.sum_range_succ, mul_add]
      split_ifs
      · refine ⟨hasQuadDeg_add hd0 (mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega)),
          (qMvL1_add _ _).trans (Nat.add_le_add hl0 ?_)⟩
        rw [mon6QuadMv_l1, Int.natAbs_mul, Int.natAbs_mul]
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; ring_nf; exact le_rfl
      · refine ⟨hasQuadDeg_add hd0 (mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega)),
          (qMvL1_add _ _).trans (Nat.add_le_add hl0 ?_)⟩
        rw [mon6QuadMv_l1, Int.natAbs_mul, Int.natAbs_mul]
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
        have : c2.natAbs * rNum.natAbs * (chooseNat i p * chooseNat j (q + 1)) ≤
            c2.natAbs * rDen * (chooseNat i p * chooseNat j (q + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
        linarith
      · exact ⟨hd0, hl0.trans (Nat.le_add_right _ _)⟩
  have hsum_ch : ∀ n, ∑ k ∈ Finset.range (n + 1), chooseNat n k = 2 ^ n := fun n => by
    have : ∑ k ∈ Finset.range (n + 1), chooseNat n k = ∑ k ∈ Finset.range (n + 1), Nat.choose n k :=
      Finset.sum_congr rfl fun k _ => chooseNat_eq_choose n k
    rw [this, Nat.sum_range_choose]
  have hP : ∀ p ≤ i,
      HasQuadDeg D (sqrtPosMvP rNum (Int.ofNat rDen) c2 i j p) ∧
      qMvL1 (sqrtPosMvP rNum (Int.ofNat rDen) c2 i j p) ≤
        c2.natAbs * rDen * (∑ k ∈ Finset.range (p + 1), chooseNat i k) * 2 ^ j := by
    intro p
    induction p with
    | zero =>
      intro hp
      simpa [sqrtPosMvP, Finset.sum_range_one, chooseNat, hsum_ch] using hQ 0 hp j le_rfl
    | succ p ih =>
      intro hp
      obtain ⟨hd0, hl0⟩ := ih (by omega)
      obtain ⟨hd1, hl1⟩ := hQ (p + 1) hp j le_rfl
      rw [hsum_ch] at hl1
      unfold sqrtPosMvP
      rw [Finset.sum_range_succ, mul_add, add_mul]
      exact ⟨hasQuadDeg_add hd0 hd1, (qMvL1_add _ _).trans (Nat.add_le_add hl0 hl1)⟩
  obtain ⟨hd, hl⟩ := hP i le_rfl
  rw [hsum_ch] at hl
  rw [pow_add]
  exact ⟨hd, by nlinarith⟩

private theorem sqrtNegMv_deg_l1 {D : Nat} (ncr : Int) {i j : Nat} (hij : i + j ≤ D) :
    HasQuadDeg D (sqrtNegMvKu ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2)) ∧
    qMvL1 (sqrtNegMvKu ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2)) ≤ 4 * ncr.natAbs * 2 ^ (i + j) := by
  have hleaf : ∀ (w : Int) (su du sv dv eu ev : Nat),
      eu < 2 → ev < 2 → su + du + sv + dv + eu + ev ≤ D →
      HasQuadDeg D (sqrtNegMvLeaf w su du sv dv eu ev) ∧
      qMvL1 (sqrtNegMvLeaf w su du sv dv eu ev) ≤ 4 * w.natAbs := by
    intro w su du sv dv eu ev heu hev htot
    have hu : eu = 0 ∨ eu = 1 := by omega
    have hv : ev = 0 ∨ ev = 1 := by omega
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [sqrtNegMvLeaf]
    · exact ⟨mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega),
        by rw [mon6QuadMv_l1]; omega⟩
    · refine ⟨hasQuadDeg_add (mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega))
          (mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega)),
        (qMvL1_add _ _).trans (by rw [mon6QuadMv_l1, mon6QuadMv_l1]; omega)⟩
    · refine ⟨hasQuadDeg_add (mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega))
          (mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega)),
        (qMvL1_add _ _).trans (by rw [mon6QuadMv_l1, mon6QuadMv_l1]; omega)⟩
    · refine ⟨hasQuadDeg_add (hasQuadDeg_add (hasQuadDeg_add
          (mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega))
          (mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega)))
          (mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega)))
          (mon6QuadMv_deg _ _ (by simp [isCanon6]) (by unfold mon6TotDeg; dsimp only; omega)), ?_⟩
      refine (qMvL1_add _ _).trans ((Nat.add_le_add ((qMvL1_add _ _).trans
        (Nat.add_le_add (qMvL1_add _ _) le_rfl)) le_rfl).trans ?_)
      simp only [mon6QuadMv_l1]; omega
  have hsum_ch : ∀ n, ∑ k ∈ Finset.range (n + 1), chooseNat n k = 2 ^ n := fun n => by
    have : ∑ k ∈ Finset.range (n + 1), chooseNat n k = ∑ k ∈ Finset.range (n + 1), Nat.choose n k :=
      Finset.sum_congr rfl fun k _ => chooseNat_eq_choose n k
    rw [this, Nat.sum_range_choose]
  have hKv : ∀ ku ≤ i / 2, ∀ kv ≤ j / 2,
      HasQuadDeg D (sqrtNegMvKv ncr (i / 2) (j / 2) (i % 2) (j % 2) ku kv) ∧
      qMvL1 (sqrtNegMvKv ncr (i / 2) (j / 2) (i % 2) (j % 2) ku kv) ≤
        4 * ncr.natAbs * chooseNat (i / 2) ku * (∑ k ∈ Finset.range (kv + 1), chooseNat (j / 2) k) := by
    intro ku hku kv
    induction kv with
    | zero =>
      intro _
      unfold sqrtNegMvKv
      simp only [Nat.zero_add, Finset.sum_range_one, chooseNat, mul_one]
      obtain ⟨hd, hl⟩ := hleaf (ncr * Int.ofNat (chooseNat (i / 2) ku))
        (2 * (i / 2 - ku)) (2 * ku) (2 * (j / 2)) 0 (i % 2) (j % 2)
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by omega)
      refine ⟨hd, hl.trans ?_⟩
      rw [Int.natAbs_mul]; simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; nlinarith
    | succ kv ih =>
      intro hkv
      obtain ⟨hd0, hl0⟩ := ih (by omega)
      obtain ⟨hd1, hl1⟩ := hleaf (ncr * Int.ofNat (chooseNat (i / 2) ku * chooseNat (j / 2) (kv + 1)))
        (2 * (i / 2 - ku)) (2 * ku) (2 * (j / 2 - (kv + 1))) (2 * (kv + 1)) (i % 2) (j % 2)
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by omega)
      unfold sqrtNegMvKv
      rw [Finset.sum_range_succ (n := kv + 1), Nat.mul_add (4 * ncr.natAbs * chooseNat (i / 2) ku)]
      have hl1' : qMvL1 (sqrtNegMvLeaf (ncr * Int.ofNat (chooseNat (i / 2) ku * chooseNat (j / 2) (kv + 1)))
          (2 * (i / 2 - ku)) (2 * ku) (2 * (j / 2 - (kv + 1))) (2 * (kv + 1)) (i % 2) (j % 2)) ≤
          4 * ncr.natAbs * chooseNat (i / 2) ku * chooseNat (j / 2) (kv + 1) := by
        refine hl1.trans ?_
        rw [Int.natAbs_mul]; simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; nlinarith
      exact ⟨hasQuadDeg_add hd0 hd1, (qMvL1_add _ _).trans (Nat.add_le_add hl0 hl1')⟩
  have hKu : ∀ ku ≤ i / 2,
      HasQuadDeg D (sqrtNegMvKu ncr (i / 2) (j / 2) (i % 2) (j % 2) ku) ∧
      qMvL1 (sqrtNegMvKu ncr (i / 2) (j / 2) (i % 2) (j % 2) ku) ≤
        4 * ncr.natAbs * (∑ k ∈ Finset.range (ku + 1), chooseNat (i / 2) k) * 2 ^ (j / 2) := by
    intro ku
    induction ku with
    | zero =>
      intro hku
      simpa [sqrtNegMvKu, Finset.sum_range_one, chooseNat, hsum_ch] using hKv 0 hku (j / 2) le_rfl
    | succ ku ih =>
      intro hku
      obtain ⟨hd0, hl0⟩ := ih (by omega)
      obtain ⟨hd1, hl1⟩ := hKv (ku + 1) hku (j / 2) le_rfl
      rw [hsum_ch] at hl1
      unfold sqrtNegMvKu
      rw [Finset.sum_range_succ, mul_add, add_mul]
      exact ⟨hasQuadDeg_add hd0 hd1, (qMvL1_add _ _).trans (Nat.add_le_add hl0 hl1)⟩
  obtain ⟨hd, hl⟩ := hKu (i / 2) le_rfl
  rw [hsum_ch] at hl
  have hpow : 2 ^ (i / 2) * 2 ^ (j / 2) ≤ 2 ^ (i + j) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨hd, ?_⟩
  calc qMvL1 (sqrtNegMvKu ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2))
      ≤ 4 * ncr.natAbs * 2 ^ (i / 2) * 2 ^ (j / 2) := hl
    _ = 4 * ncr.natAbs * (2 ^ (i / 2) * 2 ^ (j / 2)) := by ring
    _ ≤ 4 * ncr.natAbs * 2 ^ (i + j) := Nat.mul_le_mul_left _ hpow

private theorem sqrtLhsMv_deg_and_l1 {D : Nat} {rNum : Int} {rDen lhsScale : Nat}
    {pTerms : List (Nat × Nat × Int)}
    (hr : rNum.natAbs ≤ rDen) (hdeg : allPTermsDegOk D pTerms = true) :
    HasQuadDeg D (sqrtLhsMv rNum rDen lhsScale pTerms) ∧
    qMvL1 (sqrtLhsMv rNum rDen lhsScale pTerms) ≤
      lhsSqrtL1Aux (2 * lhsScale * rDen) pTerms 0 := by
  unfold sqrtLhsMv
  have hgen : ∀ (ps : List (Nat × Nat × Int)) (accP : QuadMv4) (accN : Nat),
      allPTermsDegOk D ps = true →
      HasQuadDeg D accP →
      qMvL1 accP ≤ accN →
      HasQuadDeg D (ps.foldl (fun acc (i, j, c) =>
        let c2 := Int.ofNat (2 * lhsScale) * c
        qMvAdd (qMvAdd acc (sqrtPosMvP rNum (Int.ofNat rDen) c2 i j i))
          (sqrtNegMvKu (-(c2 * Int.ofNat rDen)) (i / 2) (j / 2) (i % 2) (j % 2) (i / 2))) accP) ∧
      qMvL1 (ps.foldl (fun acc (i, j, c) =>
        let c2 := Int.ofNat (2 * lhsScale) * c
        qMvAdd (qMvAdd acc (sqrtPosMvP rNum (Int.ofNat rDen) c2 i j i))
          (sqrtNegMvKu (-(c2 * Int.ofNat rDen)) (i / 2) (j / 2) (i % 2) (j % 2) (i / 2))) accP) ≤
        lhsSqrtL1Aux (2 * lhsScale * rDen) ps accN := by
    intro ps; induction ps with
    | nil => intro accP accN _ hd hl; exact ⟨hd, hl⟩
    | cons t ts ih =>
      intro accP accN hps hd hl; rcases t with ⟨i, j, c⟩
      unfold allPTermsDegOk at hps
      obtain ⟨hij, hts⟩ := (band_eq_true_iff _ _).mp hps
      have hij' : i + j ≤ D := (s_ble_eq_true _ _).mp hij
      obtain ⟨hpd, hpl⟩ := sqrtPosMv_deg_l1 (Int.ofNat (2 * lhsScale) * c) hr hij'
      obtain ⟨hnd, hnl⟩ := sqrtNegMv_deg_l1 (-(Int.ofNat (2 * lhsScale) * c * Int.ofNat rDen)) hij'
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul] at hnl
      rw [Int.natAbs_mul] at hpl
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at hpl hnl
      simp only [List.foldl_cons, lhsSqrtL1Aux, withNat_eq]
      apply ih _ _ hts (hasQuadDeg_add (hasQuadDeg_add hd hpd) hnd)
      refine (qMvL1_add _ _).trans (Nat.add_le_add ((qMvL1_add _ _).trans (Nat.add_le_add hl hpl)) hnl |>.trans ?_)
      simp only [s_nat_shiftLeft_eq, one_mul]
      nlinarith
  exact hgen pTerms qMvZero 0 hdeg (hasQuadDeg_zero D) (by simp [qMvL1, qMvZero, l1Norm4_zero])

private theorem sqrtLhsMv_eval_real (rNum : Int) (rDen lhsScale : Nat)
    (pTerms : List (Nat × Nat × Int))
    {su du sv dv wu wv u v : ℝ}
    (hu_eq : u = su + wu) (hv_eq : v = sv + wv)
    (hu_sq : u ^ 2 = su ^ 2 + du ^ 2) (hv_sq : v ^ 2 = sv ^ 2 + dv ^ 2) :
    qMvEvalReal su du sv dv wu wv (sqrtLhsMv rNum rDen lhsScale pTerms) =
      2 * (lhsScale : ℝ) * (
        (((rDen : ℝ) + (rNum : ℝ)) / 4) *
          (evalPolyXY pTerms (su + du) (sv + dv) + evalPolyXY pTerms (su - du) (sv - dv)) +
        (((rDen : ℝ) - (rNum : ℝ)) / 4) *
          (evalPolyXY pTerms (su + du) (sv - dv) + evalPolyXY pTerms (su - du) (sv + dv)) -
        (rDen : ℝ) * evalPolyXY pTerms u v) := by
  have hposQ : ∀ (c2 : Int) (i j p q : Nat),
      qMvEvalReal su du sv dv wu wv (sqrtPosMvQ rNum (Int.ofNat rDen) c2 i j p q) =
      (c2 : ℝ) * ∑ k ∈ Finset.range (q + 1),
        if p % 2 = 0 ∧ k % 2 = 0 then
          (rDen : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j k : ℝ) *
            su ^ (i - p) * du ^ p * sv ^ (j - k) * dv ^ k
        else if p % 2 = 1 ∧ k % 2 = 1 then
          (rNum : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j k : ℝ) *
            su ^ (i - p) * du ^ p * sv ^ (j - k) * dv ^ k
        else 0 := by
    intro c2 i j p q
    induction q with
    | zero =>
      unfold sqrtPosMvQ
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
        mul_one, Nat.sub_zero, pow_zero, Nat.zero_mod, and_true]
      by_cases hpe : p % 2 = 0
      · have hpe' : Nat.beq (Nat.mod p 2) 0 = true := by rw [s_nat_mod_eq, beq_eq_true_iff]; exact hpe
        rw [if_pos hpe', if_pos hpe, mon6QuadMv_eval_real _ _ (by simp [isCanon6])]
        simp only [evalMon6, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast,
          chooseNat_eq_choose, pow_zero, mul_one]; ring
      · have hpe' : Nat.beq (Nat.mod p 2) 0 = false := by rw [s_nat_mod_eq, beq_eq_false_iff]; exact hpe
        rw [if_neg (by simp [hpe']), if_neg hpe, if_neg (by omega)]
        simp [qMvEvalReal, qMvZero]
    | succ q ih =>
      unfold sqrtPosMvQ; dsimp only
      rw [Finset.sum_range_succ, mul_add, ← ih]
      rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
      rcases Nat.mod_two_eq_zero_or_one (q + 1) with hq | hq
      · have h1 : Nat.beq (Nat.mod p 2) 1 = false := by rw [s_nat_mod_eq, beq_eq_false_iff]; omega
        have h2 : Nat.beq (Nat.mod (q + 1) 2) 1 = false := by rw [s_nat_mod_eq, beq_eq_false_iff]; omega
        rw [if_pos (by simp [h1, h2]), if_pos ⟨hp, hq⟩, qMvEvalReal_add,
            mon6QuadMv_eval_real _ _ (by simp [isCanon6])]
        simp only [evalMon6, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast,
          Nat.cast_mul, chooseNat_eq_choose, pow_zero, mul_one]; ring
      · have h1 : Nat.beq (Nat.mod p 2) 1 = false := by rw [s_nat_mod_eq, beq_eq_false_iff]; omega
        have h2 : Nat.beq (Nat.mod (q + 1) 2) 1 = true := by rw [s_nat_mod_eq, beq_eq_true_iff]; exact hq
        rw [if_neg (by simp [h1, h2]), if_neg (by simp [h1, h2]), if_neg (by omega), if_neg (by omega),
            mul_zero, add_zero]
      · have h1 : Nat.beq (Nat.mod p 2) 1 = true := by rw [s_nat_mod_eq, beq_eq_true_iff]; exact hp
        have h2 : Nat.beq (Nat.mod (q + 1) 2) 1 = false := by rw [s_nat_mod_eq, beq_eq_false_iff]; omega
        rw [if_neg (by simp [h1, h2]), if_neg (by simp [h1, h2]), if_neg (by omega), if_neg (by omega),
            mul_zero, add_zero]
      · have h1 : Nat.beq (Nat.mod p 2) 1 = true := by rw [s_nat_mod_eq, beq_eq_true_iff]; exact hp
        have h2 : Nat.beq (Nat.mod (q + 1) 2) 1 = true := by rw [s_nat_mod_eq, beq_eq_true_iff]; exact hq
        rw [if_neg (by simp [h1, h2]), if_pos (by simp [h1, h2]), if_neg (by omega), if_pos ⟨hp, hq⟩,
            qMvEvalReal_add, mon6QuadMv_eval_real _ _ (by simp [isCanon6])]
        simp only [evalMon6, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast,
          Nat.cast_mul, chooseNat_eq_choose, pow_zero, mul_one]; ring
  have hposP : ∀ (c2 : Int) (i j : Nat),
      qMvEvalReal su du sv dv wu wv (sqrtPosMvP rNum (Int.ofNat rDen) c2 i j i) =
      (c2 : ℝ) * (
        (((rDen : ℝ) + (rNum : ℝ)) / 4) * ((su + du) ^ i * (sv + dv) ^ j + (su - du) ^ i * (sv - dv) ^ j) +
        (((rDen : ℝ) - (rNum : ℝ)) / 4) * ((su + du) ^ i * (sv - dv) ^ j + (su - du) ^ i * (sv + dv) ^ j)) := by
    intro c2 i j
    have hsumP : ∀ p, qMvEvalReal su du sv dv wu wv (sqrtPosMvP rNum (Int.ofNat rDen) c2 i j p) =
        (c2 : ℝ) * ∑ u' ∈ Finset.range (p + 1), ∑ k' ∈ Finset.range (j + 1),
          if u' % 2 = 0 ∧ k' % 2 = 0 then
            (rDen : ℝ) * (Nat.choose i u' : ℝ) * (Nat.choose j k' : ℝ) *
              su ^ (i - u') * du ^ u' * sv ^ (j - k') * dv ^ k'
          else if u' % 2 = 1 ∧ k' % 2 = 1 then
            (rNum : ℝ) * (Nat.choose i u' : ℝ) * (Nat.choose j k' : ℝ) *
              su ^ (i - u') * du ^ u' * sv ^ (j - k') * dv ^ k'
          else 0 := by
      intro p; induction p with
      | zero => simpa [sqrtPosMvP, Finset.sum_range_one] using hposQ c2 i j 0 j
      | succ p ih =>
        rw [sqrtPosMvP, qMvEvalReal_add, ih, hposQ, Finset.sum_range_succ (n := p + 1), mul_add]
    rw [hsumP i]
    -- Expand 4 binomial products directly
    have hexp : ∀ (s1 s2 : ℝ),
        (su + s1 * du) ^ i * (sv + s2 * dv) ^ j =
        ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
          (s1 ^ p * s2 ^ q) * ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
            su ^ (i - p) * du ^ p * sv ^ (j - q) * dv ^ q) := by
      intro s1 s2
      rw [add_comm su (s1 * du), add_pow, add_comm sv (s2 * dv), add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_pow, mul_pow]; ring
    have hpp := hexp 1 1; have hmm := hexp (-1) (-1); have hpm := hexp 1 (-1); have hmp := hexp (-1) 1
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hpp hmm hpm hmp
    rw [hpp, hmm, hpm, hmp]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
    rcases Nat.mod_two_eq_zero_or_one q with hq | hq
    · have hp1 : (-1 : ℝ) ^ p = 1 := Even.neg_one_pow (Nat.even_iff.mpr hp)
      have hq1 : (-1 : ℝ) ^ q = 1 := Even.neg_one_pow (Nat.even_iff.mpr hq)
      rw [if_pos ⟨hp, hq⟩, hp1, hq1]; simp; ring
    · have hp1 : (-1 : ℝ) ^ p = 1 := Even.neg_one_pow (Nat.even_iff.mpr hp)
      have hq1 : (-1 : ℝ) ^ q = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hq)
      rw [if_neg (by omega), if_neg (by omega), hp1, hq1]; simp
    · have hp1 : (-1 : ℝ) ^ p = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hp)
      have hq1 : (-1 : ℝ) ^ q = 1 := Even.neg_one_pow (Nat.even_iff.mpr hq)
      rw [if_neg (by omega), if_neg (by omega), hp1, hq1]; simp
    · have hp1 : (-1 : ℝ) ^ p = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hp)
      have hq1 : (-1 : ℝ) ^ q = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hq)
      rw [if_neg (by omega), if_pos ⟨hp, hq⟩, hp1, hq1]; simp; ring
  have hnegFull : ∀ (ncr : Int) (i j : Nat),
      qMvEvalReal su du sv dv wu wv (sqrtNegMvKu ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2)) =
        (ncr : ℝ) * u ^ i * v ^ j := by
    intro ncr i j
    have hleaf : ∀ (w : Int) (esu edu esv edv eu ev : Nat), eu < 2 → ev < 2 →
        qMvEvalReal su du sv dv wu wv (sqrtNegMvLeaf w esu edu esv edv eu ev) =
          (w : ℝ) * su ^ esu * du ^ edu * sv ^ esv * dv ^ edv * (su + wu) ^ eu * (sv + wv) ^ ev := by
      intro w esu edu esv edv eu ev heu hev
      have hu : eu = 0 ∨ eu = 1 := by omega
      have hv : ev = 0 ∨ ev = 1 := by omega
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [sqrtNegMvLeaf]
      · rw [mon6QuadMv_eval_real _ _ (by simp [isCanon6])]; simp [evalMon6]; ring
      · rw [qMvEvalReal_add, mon6QuadMv_eval_real _ _ (by simp [isCanon6]),
            mon6QuadMv_eval_real _ _ (by simp [isCanon6])]; simp [evalMon6, pow_succ]; ring
      · rw [qMvEvalReal_add, mon6QuadMv_eval_real _ _ (by simp [isCanon6]),
            mon6QuadMv_eval_real _ _ (by simp [isCanon6])]; simp [evalMon6, pow_succ]; ring
      · rw [qMvEvalReal_add, qMvEvalReal_add, qMvEvalReal_add,
            mon6QuadMv_eval_real _ _ (by simp [isCanon6]), mon6QuadMv_eval_real _ _ (by simp [isCanon6]),
            mon6QuadMv_eval_real _ _ (by simp [isCanon6]), mon6QuadMv_eval_real _ _ (by simp [isCanon6])]
        simp [evalMon6, pow_succ]; ring
    have hKv : ∀ ku kv,
        qMvEvalReal su du sv dv wu wv (sqrtNegMvKv ncr (i / 2) (j / 2) (i % 2) (j % 2) ku kv) =
        (ncr : ℝ) * (Nat.choose (i / 2) ku : ℝ) * su ^ (2 * (i / 2 - ku)) * du ^ (2 * ku) *
          (su + wu) ^ (i % 2) * (sv + wv) ^ (j % 2) *
          ∑ kv' ∈ Finset.range (kv + 1),
            (Nat.choose (j / 2) kv' : ℝ) * sv ^ (2 * (j / 2 - kv')) * dv ^ (2 * kv') := by
      intro ku kv; induction kv with
      | zero =>
        unfold sqrtNegMvKv
        rw [hleaf _ _ _ _ _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
        simp [Finset.sum_range_one, chooseNat_eq_choose]; ring
      | succ kv ih =>
        unfold sqrtNegMvKv
        rw [qMvEvalReal_add, ih, hleaf _ _ _ _ _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
            Finset.sum_range_succ (n := kv + 1)]
        simp [chooseNat_eq_choose]; ring
    have hKu : ∀ ku,
        qMvEvalReal su du sv dv wu wv (sqrtNegMvKu ncr (i / 2) (j / 2) (i % 2) (j % 2) ku) =
        (ncr : ℝ) * (su + wu) ^ (i % 2) * (sv + wv) ^ (j % 2) *
          (∑ ku' ∈ Finset.range (ku + 1),
            (Nat.choose (i / 2) ku' : ℝ) * su ^ (2 * (i / 2 - ku')) * du ^ (2 * ku')) *
          (∑ kv' ∈ Finset.range (j / 2 + 1),
            (Nat.choose (j / 2) kv' : ℝ) * sv ^ (2 * (j / 2 - kv')) * dv ^ (2 * kv')) := by
      intro ku; induction ku with
      | zero =>
        unfold sqrtNegMvKu
        rw [hKv, Finset.sum_range_one]
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, mul_zero, pow_zero, mul_one]
        ring
      | succ ku ih =>
        unfold sqrtNegMvKu
        rw [qMvEvalReal_add, ih, hKv, Finset.sum_range_succ (n := ku + 1)]; ring
    rw [hKu (i / 2)]
    have hbu : (∑ ku' ∈ Finset.range (i / 2 + 1),
        (Nat.choose (i / 2) ku' : ℝ) * su ^ (2 * (i / 2 - ku')) * du ^ (2 * ku')) =
        (su ^ 2 + du ^ 2) ^ (i / 2) := by
      rw [add_comm (su ^ 2) (du ^ 2), add_pow]
      refine Finset.sum_congr rfl fun ku' _ => by rw [pow_mul, pow_mul]; ring
    have hbv : (∑ kv' ∈ Finset.range (j / 2 + 1),
        (Nat.choose (j / 2) kv' : ℝ) * sv ^ (2 * (j / 2 - kv')) * dv ^ (2 * kv')) =
        (sv ^ 2 + dv ^ 2) ^ (j / 2) := by
      rw [add_comm (sv ^ 2) (dv ^ 2), add_pow]
      refine Finset.sum_congr rfl fun kv' _ => by rw [pow_mul, pow_mul]; ring
    rw [hbu, hbv, ← hu_sq, ← hv_sq, ← hu_eq, ← hv_eq]
    have hui : u ^ i = (u ^ 2) ^ (i / 2) * u ^ (i % 2) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have hvj : v ^ j = (v ^ 2) ^ (j / 2) * v ^ (j % 2) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hui, hvj]; ring
  unfold sqrtLhsMv
  have hgen : ∀ (ps : List (Nat × Nat × Int)) (acc : QuadMv4),
      qMvEvalReal su du sv dv wu wv (ps.foldl (fun a (i, j, c) =>
        let c2 := Int.ofNat (2 * lhsScale) * c
        qMvAdd (qMvAdd a (sqrtPosMvP rNum (Int.ofNat rDen) c2 i j i))
          (sqrtNegMvKu (-(c2 * Int.ofNat rDen)) (i / 2) (j / 2) (i % 2) (j % 2) (i / 2))) acc) =
      qMvEvalReal su du sv dv wu wv acc +
      2 * (lhsScale : ℝ) * (
        (((rDen : ℝ) + (rNum : ℝ)) / 4) *
          (evalPolyXY ps (su + du) (sv + dv) + evalPolyXY ps (su - du) (sv - dv)) +
        (((rDen : ℝ) - (rNum : ℝ)) / 4) *
          (evalPolyXY ps (su + du) (sv - dv) + evalPolyXY ps (su - du) (sv + dv)) -
        (rDen : ℝ) * evalPolyXY ps u v) := by
    intro ps; induction ps with
    | nil => intro acc; simp [evalPolyXY]
    | cons t ts ih =>
      intro acc; rcases t with ⟨i, j, c⟩
      simp only [List.foldl_cons]
      rw [ih, qMvEvalReal_add, qMvEvalReal_add, hposP, hnegFull]
      have hcons : ∀ x y : ℝ, evalPolyXY ((i, j, c) :: ts) x y = (c : ℝ) * x ^ i * y ^ j + evalPolyXY ts x y := by
        intro x y; unfold evalPolyXY; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift_s]
      rw [hcons (su + du) (sv + dv), hcons (su - du) (sv - dv), hcons (su + du) (sv - dv),
          hcons (su - du) (sv + dv), hcons u v]
      simp only [Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
      ring
  simpa [qMvEvalReal, qMvZero] using hgen pTerms qMvZero

noncomputable def sqrtBlocksMv : List SqrtSOSBlockKron → QuadMv4
  | [] => qMvZero
  | blk :: rest => qMvAdd (sqrtBlockMv blk) (sqrtBlocksMv rest)

private theorem checkAndEvalSqrtBlocksKron_sound (D B : Nat) (blks : List SqrtSOSBlockKron)
    (acc : QuadMv4) (accMaj : Nat)
    (hok : (checkAndEvalSqrtBlocksKron D B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1))
      blks (qMvEvalKron D B acc) accMaj).2.2 = true) :
    (checkAndEvalSqrtBlocksKron D B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1))
      blks (qMvEvalKron D B acc) accMaj).1 = qMvEvalKron D B (qMvAdd acc (sqrtBlocksMv blks)) ∧
    qMvL1 (sqrtBlocksMv blks) + accMaj ≤
      (checkAndEvalSqrtBlocksKron D B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1))
        blks (qMvEvalKron D B acc) accMaj).2.1 ∧
    HasQuadDeg D (sqrtBlocksMv blks) ∧
    ∀ a b h k : ℝ, a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + k ∈ Icc (0 : ℝ) 1 → b - k ∈ Icc (0 : ℝ) 1 →
      let su := (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2
      let du := (Real.sqrt (a + h) - Real.sqrt (a - h)) / 2
      let sv := (Real.sqrt (b + k) + Real.sqrt (b - k)) / 2
      let dv := (Real.sqrt (b + k) - Real.sqrt (b - k)) / 2
      0 ≤ qMvEvalReal su du sv dv (Real.sqrt a - su) (Real.sqrt b - sv) (sqrtBlocksMv blks) := by
  induction blks generalizing acc accMaj with
  | nil =>
    refine ⟨by simp [checkAndEvalSqrtBlocksKron, sqrtBlocksMv, qMvAdd_zero],
            by simp [checkAndEvalSqrtBlocksKron, sqrtBlocksMv, qMvL1, qMvZero, l1Norm4_zero],
            hasQuadDeg_zero D, fun _ _ _ _ _ _ _ _ => by simp [sqrtBlocksMv, qMvEvalReal, qMvZero]⟩
  | cons blk rest ih =>
    unfold checkAndEvalSqrtBlocksKron at hok ⊢
    dsimp only at hok ⊢
    split_ifs at hok with hbad
    have hblk : checkSqrtBlockStructKron D blk (expandLin6Prod blk.mult) = true := by
      cases h0 : checkSqrtBlockStructKron D blk (expandLin6Prod blk.mult) <;> simp_all
    rw [if_neg (by simp [hblk])]
    rw [evalSqrtBlockKron_eq D B blk hblk, qMvEvalKron_add] at hok ⊢
    simp only [withNat_eq] at hok ⊢
    obtain ⟨heval_r, hmaj_r, hdeg_r, hnn_r⟩ := ih _ _ hok
    obtain ⟨hdeg_b, hmaj_b, hnn_b⟩ := sqrtBlockMv_props blk hblk
    refine ⟨?_, ?_, hasQuadDeg_add hdeg_b hdeg_r, ?_⟩
    · rw [heval_r, sqrtBlocksMv, qMvAdd_assoc]
    · rw [sqrtBlocksMv]
      have hl1 := qMvL1_add (sqrtBlockMv blk) (sqrtBlocksMv rest)
      omega
    · intro a b h k ha1 ha2 hb1 hb2
      rw [sqrtBlocksMv, qMvEvalReal_add]
      exact add_nonneg (hnn_b a b h k ha1 ha2 hb1 hb2) (hnn_r a b h k ha1 ha2 hb1 hb2)

/-- The continuous 2-point subsolution `Φ(a, b) = max (P(√a, √b)) (max 0 (a + b - 1))`
associated with a `SqrtSOSCertKron`. -/
noncomputable def sqrtPhiKron (cert : SqrtSOSCertKron) (a b : ℝ) : ℝ :=
  max (evalSqrtAB cert.pTerms cert.pDen a b) (max 0 (a + b - 1))

/-- **Main Fast `Quad4` Kronecker Mod-Ideal SOS Soundness (`twoPointValid_of_sqrtIdealSOSKron`):** -/
theorem twoPointValid_of_sqrtIdealSOSKron {cert : SqrtSOSCertKron}
    (hcert : checkSqrtSOSCertKron cert = true) :
    TwoPointValid ((cert.rNum : ℝ) / (cert.rDen : ℝ)) (sqrtPhiKron cert) := by
  unfold checkSqrtSOSCertKron at hcert
  dsimp only at hcert
  split_ifs at hcert with hpar hblks hmaj
  have hokP : (band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (band (Nat.blt 0 cert.bits)
                (band (allPTermsDegOk cert.deg cert.pTerms)
                  (checkSqrtCorners cert.pDen cert.pTerms)))))))) = true := by
    cases h0 : band (Nat.blt 0 cert.rDen) _ <;> simp_all
  obtain ⟨hrDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hrNum0, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hrNum1, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hpDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hlhsScale, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hptDeg, hcorn⟩ := (band_eq_true_iff _ _).mp hokP
  have h0 : q4Zero = qMvEvalKron cert.deg cert.bits qMvZero := by simp [q4Zero, qMvEvalKron, qMvZero]
  have hokBlks : (checkAndEvalSqrtBlocksKron cert.deg cert.bits (cert.deg + 1)
      ((cert.deg + 1) * (cert.deg + 1)) (((cert.deg + 1) * (cert.deg + 1)) * (cert.deg + 1))
      cert.blocks (qMvEvalKron cert.deg cert.bits qMvZero) 0).2.2 = true := by
    rw [← h0]
    cases h1 : (checkAndEvalSqrtBlocksKron cert.deg cert.bits _ _ _ cert.blocks q4Zero 0).2.2 <;> simp_all
  have hmaj_lt : lhsSqrtL1Aux (2 * cert.lhsScale * cert.rDen) cert.pTerms 0 +
      (checkAndEvalSqrtBlocksKron cert.deg cert.bits (cert.deg + 1)
        ((cert.deg + 1) * (cert.deg + 1)) (((cert.deg + 1) * (cert.deg + 1)) * (cert.deg + 1))
        cert.blocks (qMvEvalKron cert.deg cert.bits qMvZero) 0).2.1 < 2 ^ cert.bits := by
    rw [← h0]
    have hblt : Nat.blt (lhsSqrtL1Aux (2 * cert.lhsScale * cert.rDen) cert.pTerms 0 +
        (checkAndEvalSqrtBlocksKron cert.deg cert.bits (cert.deg + 1)
          ((cert.deg + 1) * (cert.deg + 1)) (((cert.deg + 1) * (cert.deg + 1)) * (cert.deg + 1))
          cert.blocks q4Zero 0).2.1) (Nat.shiftLeft 1 cert.bits) = true := by
      cases h1 : Nat.blt (lhsSqrtL1Aux (2 * cert.lhsScale * cert.rDen) cert.pTerms 0 +
          (checkAndEvalSqrtBlocksKron cert.deg cert.bits (cert.deg + 1)
            ((cert.deg + 1) * (cert.deg + 1)) (((cert.deg + 1) * (cert.deg + 1)) * (cert.deg + 1))
            cert.blocks q4Zero 0).2.1) (Nat.shiftLeft 1 cert.bits)
      · exfalso; rw [h1] at hmaj; exact hmaj rfl
      · rfl
    have hlt := (blt_eq_true_iff _ _).mp hblt
    rw [s_nat_shiftLeft_eq, one_mul] at hlt
    exact hlt
  have hrDen_pos : (0 : ℝ) < (cert.rDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hrDen
  have hpDen_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpDen
  have hlhs_pos : (0 : ℝ) < (cert.lhsScale : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hlhsScale
  have hrNum_nnR : (0 : ℝ) ≤ (cert.rNum : ℝ) := intNonneg_sound hrNum0
  have hrNum_leR : (cert.rNum : ℝ) ≤ (cert.rDen : ℝ) := by simpa using intLe_sound hrNum1
  have hrNum_nn : (0 : ℤ) ≤ cert.rNum := by exact_mod_cast hrNum_nnR
  have hrNum_le : cert.rNum ≤ (cert.rDen : ℤ) := by exact_mod_cast hrNum_leR
  have hr_natAbs : cert.rNum.natAbs ≤ cert.rDen := by omega
  have hr_abs : |(cert.rNum : ℝ) / (cert.rDen : ℝ)| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith [div_nonneg hrNum_nnR hrDen_pos.le], (div_le_one hrDen_pos).mpr hrNum_leR⟩
  obtain ⟨hlhs_deg, hlhs_l1⟩ := sqrtLhsMv_deg_and_l1 (lhsScale := cert.lhsScale) hr_natAbs hptDeg
  obtain ⟨hrhs_eval, hrhs_l1, hrhs_deg, hrhs_nn⟩ :=
    checkAndEvalSqrtBlocksKron_sound cert.deg cert.bits cert.blocks qMvZero 0 hokBlks
  rw [qMvZero_add] at hrhs_eval
  have heq_kron : q4Eq (qMvEvalKron cert.deg cert.bits (sqrtLhsMv cert.rNum cert.rDen cert.lhsScale cert.pTerms))
      (qMvEvalKron cert.deg cert.bits (sqrtBlocksMv cert.blocks)) = true := by
    rw [← evalSqrtLhsKron_eq, ← hrhs_eval, ← h0]
    exact hcert
  have hpoly_eq : sqrtLhsMv cert.rNum cert.rDen cert.lhsScale cert.pTerms = sqrtBlocksMv cert.blocks :=
    qMv_eq_of_kron_eq hlhs_deg hrhs_deg (by omega) heq_kron
  unfold checkSqrtCorners at hcorn
  obtain ⟨hc00, hcorn⟩ := (band_eq_true_iff _ _).mp hcorn
  obtain ⟨hc01, hcorn⟩ := (band_eq_true_iff _ _).mp hcorn
  obtain ⟨hc10, hc11⟩ := (band_eq_true_iff _ _).mp hcorn
  have hP00 : evalSqrtAB cert.pTerms cert.pDen 0 0 ≤ 0 := by
    unfold evalSqrtAB; refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc00; rw [evalCornerSqrt_eq] at this; norm_num at this ⊢; exact this
  have hP01 : evalSqrtAB cert.pTerms cert.pDen 0 1 ≤ 0 := by
    unfold evalSqrtAB; refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc01; rw [evalCornerSqrt_eq] at this; norm_num at this ⊢; exact this
  have hP10 : evalSqrtAB cert.pTerms cert.pDen 1 0 ≤ 0 := by
    unfold evalSqrtAB; refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc10; rw [evalCornerSqrt_eq] at this; norm_num at this ⊢; exact this
  have hP11 : evalSqrtAB cert.pTerms cert.pDen 1 1 ≤ 1 := by
    unfold evalSqrtAB; rw [div_le_one hpDen_pos]
    have := intLe_sound hc11; rw [evalCornerSqrt_eq] at this; norm_num at this ⊢; exact this
  obtain ⟨M0, hM0, hbd0⟩ := evalPolyXY_bounded_01 cert.pTerms
  refine twoPointValid_of_twoPtOp_and_corners hr_abs (M := M0 / (cert.pDen : ℝ))
    (div_nonneg hM0 hpDen_pos.le) ?_ ?_ hP00 hP01 hP10 hP11
  · intro a ha b hb
    unfold evalSqrtAB; rw [abs_div, abs_of_pos hpDen_pos]
    exact div_le_div_of_nonneg_right
      (hbd0 (Real.sqrt a) ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ha.2⟩
            (Real.sqrt b) ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hb.2⟩) hpDen_pos.le
  · intro a b h k hahp hahm hbkp hbkm
    set su := (Real.sqrt (a + h) + Real.sqrt (a - h)) / 2
    set du := (Real.sqrt (a + h) - Real.sqrt (a - h)) / 2
    set sv := (Real.sqrt (b + k) + Real.sqrt (b - k)) / 2
    set dv := (Real.sqrt (b + k) - Real.sqrt (b - k)) / 2
    have ha_nn : 0 ≤ a := by linarith [hahp.1, hahm.1]
    have hb_nn : 0 ≤ b := by linarith [hbkp.1, hbkm.1]
    have hu_sq : Real.sqrt a ^ 2 = su ^ 2 + du ^ 2 := by
      rw [Real.sq_sqrt ha_nn]
      have hp := Real.sq_sqrt hahp.1; have hm := Real.sq_sqrt hahm.1
      dsimp only [su, du]; nlinarith
    have hv_sq : Real.sqrt b ^ 2 = sv ^ 2 + dv ^ 2 := by
      rw [Real.sq_sqrt hb_nn]
      have hp := Real.sq_sqrt hbkp.1; have hm := Real.sq_sqrt hbkm.1
      dsimp only [sv, dv]; nlinarith
    have hnn := hrhs_nn a b h k hahp hahm hbkp hbkm
    dsimp only at hnn
    change 0 ≤ qMvEvalReal su du sv dv (Real.sqrt a - su) (Real.sqrt b - sv) (sqrtBlocksMv cert.blocks) at hnn
    rw [← hpoly_eq, sqrtLhsMv_eval_real cert.rNum cert.rDen cert.lhsScale cert.pTerms
      (u := Real.sqrt a) (v := Real.sqrt b) (by ring) (by ring) hu_sq hv_sq] at hnn
    have hscale_pos : (0 : ℝ) < 2 * (cert.lhsScale : ℝ) * (cert.rDen : ℝ) * (cert.pDen : ℝ) := by positivity
    have h2pt : 2 * (cert.lhsScale : ℝ) * (cert.rDen : ℝ) * (cert.pDen : ℝ) *
        twoPtOp ((cert.rNum : ℝ) / (cert.rDen : ℝ)) (evalSqrtAB cert.pTerms cert.pDen) a b h k =
        2 * (cert.lhsScale : ℝ) * (
          (((cert.rDen : ℝ) + (cert.rNum : ℝ)) / 4) *
            (evalPolyXY cert.pTerms (su + du) (sv + dv) + evalPolyXY cert.pTerms (su - du) (sv - dv)) +
          (((cert.rDen : ℝ) - (cert.rNum : ℝ)) / 4) *
            (evalPolyXY cert.pTerms (su + du) (sv - dv) + evalPolyXY cert.pTerms (su - du) (sv + dv)) -
          (cert.rDen : ℝ) * evalPolyXY cert.pTerms (Real.sqrt a) (Real.sqrt b)) := by
      have e1 : su + du = Real.sqrt (a + h) := by dsimp only [su, du]; ring
      have e2 : su - du = Real.sqrt (a - h) := by dsimp only [su, du]; ring
      have e3 : sv + dv = Real.sqrt (b + k) := by dsimp only [sv, dv]; ring
      have e4 : sv - dv = Real.sqrt (b - k) := by dsimp only [sv, dv]; ring
      rw [e1, e2, e3, e4]
      unfold twoPtOp evalSqrtAB
      field_simp [hrDen_pos.ne', hpDen_pos.ne']
    exact nonneg_of_mul_nonneg_right (by rw [h2pt]; exact hnn) hscale_pos

/-- **1D Legendre-Dual Upper Bound Soundness for `SqrtSOSCertKron` (`U_Phi_le_of_sqrtU1DKron`):** -/
theorem U_Phi_le_of_sqrtU1DKron {cert : SqrtSOSCertKron} {u : SqrtU1DCert}
    (_hcert : checkSqrtSOSCertKron cert = true) (hu : checkSqrtU1DKron cert u = true) :
    U_Phi (sqrtPhiKron cert) ((u.tauNum : ℝ) / (u.tauDen : ℝ)) ((u.muNum : ℝ) / (u.muDen : ℝ)) ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
  let dummy : SqrtSOSCert := ⟨0, cert.rNum, cert.rDen, cert.pDen, cert.lhsScale, cert.pTerms, []⟩
  have hu' : checkSqrtU1D dummy u = true := hu
  unfold checkSqrtU1D at hu'
  dsimp only [dummy] at hu'
  split_ifs at hu' with hpar hslice
  have hokP : (band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.cDen)
          (band (Nat.blt 0 u.tauDen)
            (band (Nat.blt 0 u.uDen)
              (band (Nat.blt 1 u.deg) (checkSqrtMuBounds u))))))) = true := by
    cases h : band (Nat.blt 0 cert.pDen) _ <;> simp_all
  have hslice_ok : (sqrtSliceVLo u.cLoNum u.cHiNum u.cDen u.deg cert.pTerms).2 = true := by
    cases h : (sqrtSliceVLo u.cLoNum u.cHiNum u.cDen u.deg cert.pTerms).2 <;> simp_all
  obtain ⟨hpDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hmuDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hcDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨htauDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨huDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨_, hmuBnd⟩ := (band_eq_true_iff _ _).mp hokP
  have hpDen_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpDen
  have hmuDen_pos : (0 : ℝ) < (u.muDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hmuDen
  have hcDen_pos : (0 : ℝ) < (u.cDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hcDen
  have htauDen_pos : (0 : ℝ) < (u.tauDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp htauDen
  have huDen_pos : (0 : ℝ) < (u.uDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp huDen
  obtain ⟨hcLo0, hcLo, hcHi⟩ := checkSqrtMuBounds_sound hmuDen_pos hcDen_pos hmuBnd
  unfold U_Phi
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  unfold lorenzObj
  set v := Real.sqrt α
  have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hα.2⟩
  have hv_sq : v ^ 2 = α := Real.sq_sqrt hα.1
  have hnonneg := checkPolyNonneg01_sound hu' v hv_mem
  rw [evalPoly1_polyAdd, evalPoly1_polyScale] at hnonneg
  have hslice_le := sqrtSliceVLo_sound u.cLoNum u.cHiNum u.cDen u.deg hcDen_pos cert.pTerms
    hcLo0 hcLo hcHi hv_mem.1 hslice_ok
  have htauu_nn : 0 ≤ ((Int.ofNat u.tauDen * Int.ofNat u.uDen : Int) : ℝ) := by
    rw [Int.cast_mul]; change 0 ≤ ((u.tauDen : ℤ) : ℝ) * ((u.uDen : ℤ) : ℝ); positivity
  have hnonneg' : 0 ≤ ((Int.ofNat u.tauDen * Int.ofNat u.uDen : Int) : ℝ) *
      ((u.cDen : ℝ) ^ u.deg * evalPolyXY cert.pTerms (Real.sqrt (1 - (u.muNum : ℝ) / (u.muDen : ℝ))) v) +
      evalPoly1
        [withInt (intPow (Int.ofNat u.cDen) u.deg * Int.ofNat cert.pDen * Int.ofNat u.tauDen * u.uNum) id,
         0,
         withInt (-(intPow (Int.ofNat u.cDen) u.deg * Int.ofNat cert.pDen *
           (Int.ofNat u.tauDen - u.tauNum) * Int.ofNat u.uDen)) id] v :=
    le_trans hnonneg (add_le_add (mul_le_mul_of_nonneg_left hslice_le htauu_nn) le_rfl)
  simp only [evalPoly1, withInt_eq, id, mul_zero, add_zero, zero_add, Int.cast_mul, Int.cast_neg,
    Int.cast_sub, Int.cast_zero, intPow_cast] at hnonneg'
  have hcast_c : ((Int.ofNat u.cDen : Int) : ℝ) = (u.cDen : ℝ) := by norm_cast
  have hcast_p : ((Int.ofNat cert.pDen : Int) : ℝ) = (cert.pDen : ℝ) := by norm_cast
  have hcast_t : ((Int.ofNat u.tauDen : Int) : ℝ) = (u.tauDen : ℝ) := by norm_cast
  have hcast_u : ((Int.ofNat u.uDen : Int) : ℝ) = (u.uDen : ℝ) := by norm_cast
  simp only [hcast_c, hcast_p, hcast_t, hcast_u] at hnonneg'
  have hS_pos : (0 : ℝ) < (u.cDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uDen : ℝ) := by positivity
  have hP_le : (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α -
      evalSqrtAB cert.pTerms cert.pDen (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
    unfold evalSqrtAB
    have hdiff : ((u.uNum : ℝ) / (u.uDen : ℝ) +
        evalPolyXY cert.pTerms (Real.sqrt (1 - (u.muNum : ℝ) / (u.muDen : ℝ))) v / (cert.pDen : ℝ) -
        (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α) *
        ((u.cDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uDen : ℝ)) =
        (u.tauDen : ℝ) * (u.uDen : ℝ) *
          ((u.cDen : ℝ) ^ u.deg * evalPolyXY cert.pTerms (Real.sqrt (1 - (u.muNum : ℝ) / (u.muDen : ℝ))) v) +
        ((u.cDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uNum : ℝ) +
          v * (v * -((u.cDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * ((u.tauDen : ℝ) - (u.tauNum : ℝ)) *
            (u.uDen : ℝ)))) := by
      rw [← hv_sq]; field_simp [hpDen_pos.ne', htauDen_pos.ne', huDen_pos.ne']; ring
    have h0 : 0 ≤ (u.uNum : ℝ) / (u.uDen : ℝ) +
        evalPolyXY cert.pTerms (Real.sqrt (1 - (u.muNum : ℝ) / (u.muDen : ℝ))) v / (cert.pDen : ℝ) -
        (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α :=
      nonneg_of_mul_nonneg_left (by rw [hdiff]; exact hnonneg') hS_pos
    linarith
  have hΦ_ge : evalSqrtAB cert.pTerms cert.pDen (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α ≤
      sqrtPhiKron cert (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α := le_max_left _ _
  linarith

/-- **Direct 1-Function Lorenz Bound from Fast `Quad4` Kronecker `SqrtSOSCertKron` + `SqrtU1D`:** -/
theorem lorenz_one_func_of_sqrtIdealSOSKron {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cert : SqrtSOSCertKron} {u : SqrtU1DCert}
    (hcert : checkSqrtSOSCertKron cert = true) (hu : checkSqrtU1DKron cert u = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ (cert.rNum : ℝ) / (cert.rDen : ℝ))
    {h : (ι → Bool) → ℝ} (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hEh : QStab.E h ≤ (u.muNum : ℝ) / (u.muDen : ℝ))
    (hmu1 : (u.muNum : ℝ) / (u.muDen : ℝ) ≤ 1) :
    QStab.E (fun x => max (QStab.T r' h x - (u.tauNum : ℝ) / (u.tauDen : ℝ)) 0) ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
  have hvalid := twoPointValid_of_sqrtIdealSOSKron hcert
  have hr1 : (cert.rNum : ℝ) / (cert.rDen : ℝ) ≤ 1 := by
    unfold checkSqrtSOSCertKron at hcert
    dsimp only at hcert
    split_ifs at hcert with hpar hblks hmaj
    have hokP : (band (Nat.blt 0 cert.rDen)
        (band (intNonneg cert.rNum)
          (band (intLe cert.rNum (Int.ofNat cert.rDen))
            (band (Nat.blt 0 cert.pDen)
              (band (Nat.blt 0 cert.lhsScale)
                (band (Nat.blt 0 cert.bits)
                  (band (allPTermsDegOk cert.deg cert.pTerms)
                    (checkSqrtCorners cert.pDen cert.pTerms)))))))) = true := by
      cases h0 : band (Nat.blt 0 cert.rDen) _ <;> simp_all
    obtain ⟨hrDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
    obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
    obtain ⟨hrNum1, _⟩ := (band_eq_true_iff _ _).mp hokP
    have hrDen_pos : (0 : ℝ) < (cert.rDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hrDen
    exact (div_le_one hrDen_pos).mpr (by simpa using intLe_sound hrNum1)
  exact (lorenz_one_func_box hr'0 hrr hr1 hvalid hh hEh hmu1 _).trans
    (U_Phi_le_of_sqrtU1DKron hcert hu)

end SqrtKronSound

end YuQ9.Ell


