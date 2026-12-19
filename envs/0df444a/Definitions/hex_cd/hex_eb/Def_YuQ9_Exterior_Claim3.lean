-- Prove2me | Definitions.hex_cd.hex_eb.Def_YuQ9_Exterior_Claim3
-- name    : YuQ9_Exterior_Claim3
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T19:13:19.581761+00:00
-- url     : https://prove2.me/theorems/cdeb0477-2aff-55d1-ae27-279b00a57b17
-- title:
--   YuQ9.Exterior.Claim3: verbatim lift of upstream YuQ9/Exterior/Claim3.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Exterior/Claim3.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 5 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_36.hex_9a.Def_YuQ9_Bridge_Defs
import Definitions.hex_6d.hex_84.Def_YuQ9_Exterior_Claim1
import Definitions.hex_95.hex_0f.Def_YuQ9_Exterior_Claim3Eval
import Definitions.hex_5f.hex_03.Def_YuQ9_Exterior_Claim3HC
import Definitions.hex_47.hex_25.Def_YuQ9_Exterior_Claim3Sound
import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.WithTop

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim3`: Unconditional Near-Dictator Stability (Proposition 2.3)

Proves **Proposition 2.3 (Claim 3)** of `refs/yu_q9_end_to_end_proof.tex` **unconditionally**
(no `PeanoSteinKhintchine` assumption needed!):

For every `N ≥ 1`, every balanced monotone Boolean non-dictator `g : (Fin N → Bool) → ℝ`
at Hamming distance `0 < d(g) ≤ 1/32` from a dictator (equivalently `∃ i₀, 15/16 ≤ ĝ({i₀})`),
and every `ρ ∈ [3/20, 1)`:
`YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ`.

Also exports the closed-interval `≤` forms on `[3/20, 1]` (allowing dictators and `ρ = 1`)
and wrappers taking `¬ DistToDictatorsGe g (1 / 32)` or `distToSignedDictator g i₀ σ ≤ 1 / 32`.

## Proof Architecture
1. Coordinate-fiber noise identities for `i₀`-independent functions (`T_indep_coord`,
   `T_sgn_mul_indep`) proved via `QStab.T_comp_reflectMask` and `QStab.sum_comp_reflectMask`.
2. Monotone fiber decomposition `Aplus`, `Aminus` along `i₀` (`Aplus * Aminus = 0`,
   `E[Aplus] = E[Aminus] = δ := (1 - ĝ({i₀})) / 2 ∈ (0, 1/32]`), yielding the exact identity
   `E[F₉(T_ρ g)] - F₉(ρ) = E[H₉(ρ, p_+, p_-)]` where `p_± := T_ρ A_±`.
3. Moment bounds via `bonami_beckner_indicator` (`k = 2, 4`) and Parseval (`E[(p_+ - p_-)^2] ≤ 2 ρ² δ`).
4. Analytic tail `ρ ∈ [15/16, 1)` via `checkNDPoly_simplex_bound checkTailPoly_ok`,
   convexity of `x ↦ (1/32)^x` (`convexOn_exp`), and `claim3_tail_exp_neg`.
5. `16` contiguous interior boxes covering `[3/20, 15/16]` via `checkNDPoly_simplex_bound`,
   monotonicity in `ρ ≤ rh` and `δ ≤ 1/32`, and `claim3_interior_exp_neg`.
-/

namespace YuQ9.Exterior

open Finset
open YuQ9.Exterior.Claim3Eval

/-! ## 1. Coordinate-Fiber Properties of `QStab.T` -/

/-- Reflection mask flipping only coordinate `i₀`. -/
private def flipCoordMask {N : ℕ} (i₀ : Fin N) : Fin N → Bool :=
  fun j => decide (j = i₀)

private lemma reflectMask_flipCoord {N : ℕ} (i₀ : Fin N) (x : Fin N → Bool) :
    QStab.reflectMask (flipCoordMask i₀) x = Function.update x i₀ (!(x i₀)) := by
  funext j
  by_cases hj : j = i₀
  · subst hj; simp [QStab.reflectMask, flipCoordMask]
  · simp [QStab.reflectMask, flipCoordMask, hj]

/-- If `h` does not depend on coordinate `i₀`, then `T_ρ h` does not depend on coordinate `i₀`. -/
private lemma T_indep_coord {N : ℕ} (i₀ : Fin N) (ρ : ℝ) {h : (Fin N → Bool) → ℝ}
    (hind : ∀ x b, h (Function.update x i₀ b) = h x) (x : Fin N → Bool) (b : Bool) :
    QStab.T ρ h (Function.update x i₀ b) = QStab.T ρ h x := by
  by_cases hb : b = x i₀
  · subst hb
    have hEq : Function.update x i₀ (x i₀) = x := Function.update_eq_self i₀ x
    rw [hEq]
  · have hbn : b = !(x i₀) := by cases b <;> cases hx : x i₀ <;> simp_all
    rw [hbn, ← reflectMask_flipCoord i₀ x, ← QStab.T_comp_reflectMask]
    congr 1
    funext y
    rw [reflectMask_flipCoord, hind]

/-- If `d` does not depend on coordinate `i₀`, then
`T_ρ (fun y => sgn (y i₀) * d y) x = ρ * sgn (x i₀) * T_ρ d x`. -/
private lemma T_sgn_mul_indep {N : ℕ} (i₀ : Fin N) (ρ : ℝ) {d : (Fin N → Bool) → ℝ}
    (hind : ∀ x b, d (Function.update x i₀ b) = d x) (x : Fin N → Bool) :
    QStab.T ρ (fun y => QStab.sgn (y i₀) * d y) x =
      ρ * QStab.sgn (x i₀) * QStab.T ρ d x := by
  let m := flipCoordMask i₀
  let K : (Fin N → Bool) → ℝ := fun y => ∏ j : Fin N, QStab.kfac ρ (x j) (y j)
  let P : (Fin N → Bool) → ℝ := fun y => ∏ j ∈ Finset.univ.erase i₀, QStab.kfac ρ (x j) (y j)
  have hK : ∀ y, K y = QStab.kfac ρ (x i₀) (y i₀) * P y := fun y =>
    (Finset.mul_prod_erase Finset.univ (fun j => QStab.kfac ρ (x j) (y j)) (Finset.mem_univ i₀)).symm
  have hP_m : ∀ y, P (QStab.reflectMask m y) = P y := fun y =>
    Finset.prod_congr rfl fun j hj => by
      rw [reflectMask_flipCoord, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hK_m : ∀ y, K (QStab.reflectMask m y) = QStab.kfac ρ (x i₀) (!(y i₀)) * P y := fun y => by
    rw [hK, hP_m, reflectMask_flipCoord, Function.update_self]
  have hd_m : ∀ y, d (QStab.reflectMask m y) = d y := fun y => by
    rw [reflectMask_flipCoord, hind]
  have hsgn_m : ∀ y, QStab.sgn (QStab.reflectMask m y i₀) = QStab.sgn (!(y i₀)) := fun y => by
    rw [reflectMask_flipCoord, Function.update_self]
  have hbool : ∀ a b : Bool,
      QStab.kfac ρ a b * QStab.sgn b + QStab.kfac ρ a (!b) * QStab.sgn (!b) =
        ρ * QStab.sgn a * (QStab.kfac ρ a b + QStab.kfac ρ a (!b)) := by
    intro a b; cases a <;> cases b <;> simp [QStab.kfac, QStab.sgn] <;> ring
  have hsumL : 2 * QStab.T ρ (fun y => QStab.sgn (y i₀) * d y) x =
      ∑ y : Fin N → Bool,
        (K y * (QStab.sgn (y i₀) * d y) +
         K (QStab.reflectMask m y) * (QStab.sgn (QStab.reflectMask m y i₀) * d (QStab.reflectMask m y))) := by
    rw [Finset.sum_add_distrib,
        QStab.sum_comp_reflectMask m (fun y => K y * (QStab.sgn (y i₀) * d y))]
    change 2 * (∑ y : Fin N → Bool, K y * (QStab.sgn (y i₀) * d y)) = _
    ring
  have hsumR : 2 * QStab.T ρ d x =
      ∑ y : Fin N → Bool, (K y * d y + K (QStab.reflectMask m y) * d (QStab.reflectMask m y)) := by
    rw [Finset.sum_add_distrib, QStab.sum_comp_reflectMask m (fun y => K y * d y)]
    change 2 * (∑ y : Fin N → Bool, K y * d y) = _
    ring
  have hpt : ∀ y : Fin N → Bool,
      K y * (QStab.sgn (y i₀) * d y) +
        K (QStab.reflectMask m y) * (QStab.sgn (QStab.reflectMask m y i₀) * d (QStab.reflectMask m y)) =
      ρ * QStab.sgn (x i₀) * (K y * d y + K (QStab.reflectMask m y) * d (QStab.reflectMask m y)) := by
    intro y
    rw [hK, hK_m, hd_m, hsgn_m]
    have hb := hbool (x i₀) (y i₀)
    calc QStab.kfac ρ (x i₀) (y i₀) * P y * (QStab.sgn (y i₀) * d y) +
          QStab.kfac ρ (x i₀) (!y i₀) * P y * (QStab.sgn (!y i₀) * d y)
        = (QStab.kfac ρ (x i₀) (y i₀) * QStab.sgn (y i₀) +
           QStab.kfac ρ (x i₀) (!y i₀) * QStab.sgn (!y i₀)) * (P y * d y) := by ring
      _ = (ρ * QStab.sgn (x i₀) * (QStab.kfac ρ (x i₀) (y i₀) + QStab.kfac ρ (x i₀) (!y i₀))) *
            (P y * d y) := by rw [hb]
      _ = ρ * QStab.sgn (x i₀) *
            (QStab.kfac ρ (x i₀) (y i₀) * P y * d y + QStab.kfac ρ (x i₀) (!y i₀) * P y * d y) := by
            ring
  have h2 : 2 * QStab.T ρ (fun y => QStab.sgn (y i₀) * d y) x =
      2 * (ρ * QStab.sgn (x i₀) * QStab.T ρ d x) := by
    rw [hsumL]
    simp_rw [hpt]
    rw [← Finset.mul_sum, ← hsumR]
    ring
  linarith

/-- Nonnegativity of `T_ρ f` for `|ρ| ≤ 1` and nonnegative `f`. -/
private lemma T_nonneg_of {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (Fin N → Bool) → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : Fin N → Bool) : 0 ≤ QStab.T ρ f x := by
  have hk : ∀ a b, 0 ≤ QStab.kfac ρ a b := by
    intro a b
    have h := abs_le.mp hρ
    unfold QStab.kfac
    split_ifs <;> linarith
  exact Finset.sum_nonneg fun y _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => hk _ _) (hf y)

/-- Monotonicity of `T_ρ` for `|ρ| ≤ 1`. -/
private lemma T_mono {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f h : (Fin N → Bool) → ℝ}
    (hfh : ∀ y, f y ≤ h y) (x : Fin N → Bool) : QStab.T ρ f x ≤ QStab.T ρ h x := by
  have hdiff : QStab.T ρ (fun y => h y + (-1 : ℝ) * f y) x = QStab.T ρ h x - QStab.T ρ f x := by
    rw [QStab.T_add, QStab.T_smul]; ring
  have hnn : 0 ≤ QStab.T ρ (fun y => h y + (-1 : ℝ) * f y) x :=
    T_nonneg_of hρ (fun y => by linarith [hfh y]) x
  linarith

private lemma F9_neg (t : ℝ) : YuQ9.Spec.F9 (-t) = YuQ9.Spec.F9 t := by
  unfold YuQ9.Spec.F9; ring

/-! ## 2. Monotone Fiber Decomposition and Exact Reduction to `H9` -/

/-- Upper-fiber indicator `1{g(x^{i₀→+1}) = -1}` (independent of coordinate `i₀`). -/
private noncomputable def Aplus {N : ℕ} (i₀ : Fin N) (g : (Fin N → Bool) → ℝ)
    (x : Fin N → Bool) : ℝ :=
  if g (Function.update x i₀ true) = -1 then 1 else 0

/-- Lower-fiber indicator `1{g(x^{i₀→-1}) = +1}` (independent of coordinate `i₀`). -/
private noncomputable def Aminus {N : ℕ} (i₀ : Fin N) (g : (Fin N → Bool) → ℝ)
    (x : Fin N → Bool) : ℝ :=
  if g (Function.update x i₀ false) = 1 then 1 else 0

private lemma Aplus_indep {N : ℕ} (i₀ : Fin N) (g : (Fin N → Bool) → ℝ) (x : Fin N → Bool)
    (b : Bool) : Aplus i₀ g (Function.update x i₀ b) = Aplus i₀ g x := by
  simp [Aplus]

private lemma Aminus_indep {N : ℕ} (i₀ : Fin N) (g : (Fin N → Bool) → ℝ) (x : Fin N → Bool)
    (b : Bool) : Aminus i₀ g (Function.update x i₀ b) = Aminus i₀ g x := by
  simp [Aminus]

private lemma Aplus_bool {N : ℕ} (i₀ : Fin N) (g : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    Aplus i₀ g x = 0 ∨ Aplus i₀ g x = 1 := by
  unfold Aplus; split_ifs <;> simp

private lemma Aminus_bool {N : ℕ} (i₀ : Fin N) (g : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    Aminus i₀ g x = 0 ∨ Aminus i₀ g x = 1 := by
  unfold Aminus; split_ifs <;> simp

/-- Bundle of pointwise and expectation identities for the monotone fiber decomposition along `i₀`. -/
private lemma monotone_fiber_decomp {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (i₀ : Fin N) :
    let Ap := Aplus i₀ g
    let Am := Aminus i₀ g
    let δ : ℝ := (1 - QStab.fc g {i₀}) / 2
    (∀ x, Ap x * Am x = 0) ∧
    (∀ x, Ap x + Am x ≤ 1) ∧
    (∀ x, g x = (Am x - Ap x) + QStab.sgn (x i₀) * (1 - (Ap x + Am x))) ∧
    QStab.E Ap = δ ∧
    QStab.E Am = δ := by
  intro Ap Am δ
  have hle_pt : ∀ x, g (Function.update x i₀ false) ≤ g (Function.update x i₀ true) := fun x =>
    hmono _ _ fun j => by
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]
  have hdisj : ∀ x, Ap x * Am x = 0 := by
    intro x
    have hl := hle_pt x
    unfold Ap Am Aplus Aminus
    split_ifs with h1 h2
    · linarith
    all_goals norm_num
  have hsum_le : ∀ x, Ap x + Am x ≤ 1 := by
    intro x
    have hl := hle_pt x
    unfold Ap Am Aplus Aminus
    split_ifs with h1 h2
    · linarith
    all_goals norm_num
  have hg_eq : ∀ x, g x = (Am x - Ap x) + QStab.sgn (x i₀) * (1 - (Ap x + Am x)) := by
    intro x
    have hl := hle_pt x
    have htB := hB (Function.update x i₀ true)
    have hfB := hB (Function.update x i₀ false)
    have hxt : x i₀ = true → g (Function.update x i₀ true) = g x := fun h => by
      rw [← h, Function.update_eq_self]
    have hxf : x i₀ = false → g (Function.update x i₀ false) = g x := fun h => by
      rw [← h, Function.update_eq_self]
    cases hx : x i₀
    · rw [← hxf hx]
      rcases htB with ht | ht <;> rcases hfB with hf | hf <;>
        simp only [Ap, Am, Aplus, Aminus, QStab.sgn, ht, hf] at hl ⊢ <;>
        first | linarith | norm_num
    · rw [← hxt hx]
      rcases htB with ht | ht <;> rcases hfB with hf | hf <;>
        simp only [Ap, Am, Aplus, Aminus, QStab.sgn, ht, hf] at hl ⊢ <;>
        first | linarith | norm_num
  have hsecS : ∀ x, QStab.secS i₀ g x = Am x - Ap x := by
    intro x
    have hl := hle_pt x
    rcases hB (Function.update x i₀ true) with ht | ht <;>
      rcases hB (Function.update x i₀ false) with hf | hf <;>
      simp only [QStab.secS, Ap, Am, Aplus, Aminus, ht, hf] at hl ⊢ <;>
      first | linarith | norm_num
  have hsecD : ∀ x, QStab.secD i₀ g x = 1 - (Ap x + Am x) := by
    intro x
    have hl := hle_pt x
    rcases hB (Function.update x i₀ true) with ht | ht <;>
      rcases hB (Function.update x i₀ false) with hf | hf <;>
      simp only [QStab.secD, Ap, Am, Aplus, Aminus, ht, hf] at hl ⊢ <;>
      first | linarith | norm_num
  have hEg0 : QStab.E g = 0 := (YuQ9.Bridge.isBalanced_iff_qstab g).mp hbal
  have hEsecS : QStab.E (QStab.secS i₀ g) = 0 := by
    rw [← hEg0, E_eq_avg_update i₀ g]
    rfl
  have hEsecD : QStab.E (QStab.secD i₀ g) = QStab.fc g {i₀} :=
    (fc_singleton_eq_E_secD g i₀).symm
  have hEdiff : QStab.E Am - QStab.E Ap = 0 := by
    have h1 : (fun x => Am x + (-1 : ℝ) * Ap x) = QStab.secS i₀ g :=
      funext fun x => by rw [hsecS]; ring
    have h2 : QStab.E (QStab.secS i₀ g) = QStab.E Am - QStab.E Ap := by
      rw [← h1, QStab.E_add, QStab.E_smul]; ring
    linarith
  have hEsum : QStab.E Ap + QStab.E Am = 1 - QStab.fc g {i₀} := by
    have h1 : (fun x => (1 : ℝ) + (-1 : ℝ) * (Ap x + Am x)) = QStab.secD i₀ g :=
      funext fun x => by rw [hsecD]; ring
    have h2 : QStab.E (QStab.secD i₀ g) = 1 - (QStab.E Ap + QStab.E Am) := by
      rw [← h1, QStab.E_add, QStab.E_const, QStab.E_smul, QStab.E_add]; ring
    linarith
  refine ⟨hdisj, hsum_le, hg_eq, by simp only [δ]; linarith, by simp only [δ]; linarith⟩

/-- Exact reduction of `E[F₉(T_ρ g)] - F₉(ρ)` to `E[H₉(ρ, p_+, p_-)]`, plus simplex & moment bounds. -/
private lemma fiber_H9_reduction {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (i₀ : Fin N) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let pp := QStab.T ρ (Aplus i₀ g)
    let pm := QStab.T ρ (Aminus i₀ g)
    let δ : ℝ := (1 - QStab.fc g {i₀}) / 2
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) - YuQ9.Spec.F9 ρ =
      QStab.E (fun x => H9 ρ (pp x) (pm x)) ∧
    (∀ x, 0 ≤ pp x ∧ 0 ≤ pm x ∧ pp x + pm x ≤ 1) ∧
    QStab.E (fun x => pp x + pm x) = 2 * δ ∧
    QStab.E (fun x => pp x ^ 2 + pm x ^ 2) ≤ 2 * δ ^ ((2 : ℝ) / (1 + ρ ^ 2)) ∧
    QStab.E (fun x => pp x ^ 4 + pm x ^ 4) ≤ 2 * δ ^ ((4 : ℝ) / (1 + 3 * ρ ^ 2)) ∧
    QStab.E (fun x => (pp x - pm x) ^ 2) ≤ 2 * ρ ^ 2 * δ := by
  intro pp pm δ
  obtain ⟨hdisj, hsum_le, hg_eq, hEAp, hEAm⟩ := monotone_fiber_decomp hbal hB hmono i₀
  have hρ_abs : |ρ| ≤ 1 := by rw [abs_of_pos hρ0]; exact hρ1
  -- Express `T_ρ g` in terms of `pp` and `pm`.
  have hTg : ∀ x, QStab.T ρ g x =
      (pm x - pp x) + ρ * QStab.sgn (x i₀) * (1 - (pp x + pm x)) := by
    intro x
    let c : (Fin N → Bool) → ℝ := fun y => Aminus i₀ g y + (-1 : ℝ) * Aplus i₀ g y
    let d : (Fin N → Bool) → ℝ := fun y => (1 : ℝ) + (-1 : ℝ) * (Aplus i₀ g y + Aminus i₀ g y)
    have hd_ind : ∀ y b, d (Function.update y i₀ b) = d y := fun y b => by
      simp only [d, Aplus_indep, Aminus_indep]
    have hg_fun : g = fun y => c y + QStab.sgn (y i₀) * d y := funext fun y => by
      simp only [c, d]; linarith [hg_eq y]
    rw [hg_fun, QStab.T_add, T_sgn_mul_indep i₀ ρ hd_ind]
    have hTc : QStab.T ρ c x = pm x - pp x := by
      simp only [c, pp, pm, QStab.T_add, QStab.T_smul]; ring
    have hTd : QStab.T ρ d x = 1 - (pp x + pm x) := by
      simp only [d, pp, pm, QStab.T_add, QStab.T_const, QStab.T_smul]; ring
    rw [hTc, hTd]
  have hpp_ind : ∀ x b, pp (Function.update x i₀ b) = pp x :=
    T_indep_coord i₀ ρ (Aplus_indep i₀ g)
  have hpm_ind : ∀ x b, pm (Function.update x i₀ b) = pm x :=
    T_indep_coord i₀ ρ (Aminus_indep i₀ g)
  -- Exact identity `E[F9(T_ρ g)] - F9 ρ = E[H9 ρ pp pm]`.
  have hH9 : YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) - YuQ9.Spec.F9 ρ =
      QStab.E (fun x => H9 ρ (pp x) (pm x)) := by
    rw [YuQ9.Bridge.expect_eq_qstab]
    simp_rw [YuQ9.Bridge.noiseOp_eq_qstab]
    rw [E_eq_avg_update i₀ (fun x => YuQ9.Spec.F9 (QStab.T ρ g x))]
    have hsub : QStab.E (fun x =>
        (YuQ9.Spec.F9 (QStab.T ρ g (Function.update x i₀ true)) +
         YuQ9.Spec.F9 (QStab.T ρ g (Function.update x i₀ false))) / 2) - YuQ9.Spec.F9 ρ =
        QStab.E (fun x =>
          (YuQ9.Spec.F9 (QStab.T ρ g (Function.update x i₀ true)) +
           YuQ9.Spec.F9 (QStab.T ρ g (Function.update x i₀ false))) / 2 +
          (-1 : ℝ) * YuQ9.Spec.F9 ρ) := by
      rw [QStab.E_add, QStab.E_smul, QStab.E_const]; ring
    rw [hsub]
    congr 1; funext x
    rw [hTg (Function.update x i₀ true), hTg (Function.update x i₀ false)]
    simp only [hpp_ind, hpm_ind, Function.update_self, QStab.sgn, ↓reduceIte, Bool.false_eq_true]
    have h1 : (pm x - pp x) + ρ * 1 * (1 - (pp x + pm x)) =
        ρ * (1 - (pp x + pm x)) - (pp x - pm x) := by ring
    have h2 : (pm x - pp x) + ρ * (-1) * (1 - (pp x + pm x)) =
        -(ρ * (1 - (pp x + pm x)) + (pp x - pm x)) := by ring
    rw [h1, h2, F9_neg]
    unfold H9; ring
  -- Simplex membership `0 ≤ pp x`, `0 ≤ pm x`, `pp x + pm x ≤ 1`.
  have hsimp : ∀ x, 0 ≤ pp x ∧ 0 ≤ pm x ∧ pp x + pm x ≤ 1 := by
    intro x
    have hpp0 : 0 ≤ pp x := T_nonneg_of hρ_abs (fun y => by
      rcases Aplus_bool i₀ g y with h | h <;> linarith) x
    have hpm0 : 0 ≤ pm x := T_nonneg_of hρ_abs (fun y => by
      rcases Aminus_bool i₀ g y with h | h <;> linarith) x
    have hsum1 : pp x + pm x ≤ 1 := by
      calc pp x + pm x = QStab.T ρ (fun y => Aplus i₀ g y + Aminus i₀ g y) x :=
            (QStab.T_add ρ _ _ x).symm
        _ ≤ QStab.T ρ (fun _ => (1 : ℝ)) x := T_mono hρ_abs hsum_le x
        _ = 1 := QStab.T_const ρ 1 x
    exact ⟨hpp0, hpm0, hsum1⟩
  -- Moment 1: `E[pp + pm] = 2 * δ`.
  have hM1 : QStab.E (fun x => pp x + pm x) = 2 * δ := by
    rw [QStab.E_add, QStab.E_T, QStab.E_T, hEAp, hEAm]; ring
  -- Moment 2: `E[pp^2 + pm^2] ≤ 2 * δ ^ (2 / (1 + ρ^2))`.
  have hM2 : QStab.E (fun x => pp x ^ 2 + pm x ^ 2) ≤ 2 * δ ^ ((2 : ℝ) / (1 + ρ ^ 2)) := by
    rw [QStab.E_add]
    have h1 := bonami_beckner_indicator (Aplus_bool i₀ g) (k := 2) (by norm_num) hρ0 hρ1
    have h2 := bonami_beckner_indicator (Aminus_bool i₀ g) (k := 2) (by norm_num) hρ0 hρ1
    rw [hEAp] at h1; rw [hEAm] at h2
    have hexp : ((2 : ℕ) : ℝ) / (1 + (((2 : ℕ) : ℝ) - 1) * ρ ^ 2) = (2 : ℝ) / (1 + ρ ^ 2) := by
      norm_num
    rw [hexp] at h1 h2
    linarith
  -- Moment 4: `E[pp^4 + pm^4] ≤ 2 * δ ^ (4 / (1 + 3 * ρ^2))`.
  have hM4 : QStab.E (fun x => pp x ^ 4 + pm x ^ 4) ≤ 2 * δ ^ ((4 : ℝ) / (1 + 3 * ρ ^ 2)) := by
    rw [QStab.E_add]
    have h1 := bonami_beckner_indicator (Aplus_bool i₀ g) (k := 4) (by norm_num) hρ0 hρ1
    have h2 := bonami_beckner_indicator (Aminus_bool i₀ g) (k := 4) (by norm_num) hρ0 hρ1
    rw [hEAp] at h1; rw [hEAm] at h2
    have hexp : ((4 : ℕ) : ℝ) / (1 + (((4 : ℕ) : ℝ) - 1) * ρ ^ 2) = (4 : ℝ) / (1 + 3 * ρ ^ 2) := by
      norm_num
    rw [hexp] at h1 h2
    linarith
  -- Parseval moment: `E[(pp - pm)^2] ≤ 2 * ρ^2 * δ`.
  have hMdiff : QStab.E (fun x => (pp x - pm x) ^ 2) ≤ 2 * ρ ^ 2 * δ := by
    let h : (Fin N → Bool) → ℝ := fun y => Aplus i₀ g y + (-1 : ℝ) * Aminus i₀ g y
    have hTh : ∀ x, pp x - pm x = QStab.T ρ h x := fun x => by
      simp only [h, pp, pm, QStab.T_add, QStab.T_smul]; ring
    have hE_sq : QStab.E (fun x => (pp x - pm x) ^ 2) =
        ∑ S : Finset (Fin N), (ρ ^ S.card * QStab.fc h S) ^ 2 := by
      have h1 : (fun x => (pp x - pm x) ^ 2) = fun x => QStab.T ρ h x * QStab.T ρ h x :=
        funext fun x => by rw [hTh, sq]
      rw [h1, QStab.plancherel]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [QStab.fc_T, sq]
    have hfc0 : QStab.fc h ∅ = 0 := by
      rw [QStab.fc_empty]
      simp only [h, QStab.E_add, QStab.E_smul, hEAp, hEAm]; ring
    have hterm : ∀ S : Finset (Fin N),
        (ρ ^ S.card * QStab.fc h S) ^ 2 ≤ ρ ^ 2 * QStab.fc h S ^ 2 := by
      intro S
      by_cases hS : S = ∅
      · subst hS; rw [hfc0]; norm_num
      · have hcard : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        have hpow : ρ ^ (2 * S.card) ≤ ρ ^ 2 :=
          pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
        have hrew : (ρ ^ S.card * QStab.fc h S) ^ 2 = ρ ^ (2 * S.card) * QStab.fc h S ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm S.card 2]
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have hEh2 : ∑ S : Finset (Fin N), QStab.fc h S ^ 2 = 2 * δ := by
      have hpl := QStab.plancherel h h
      have hpt : (fun x => h x * h x) = fun x => Aplus i₀ g x + Aminus i₀ g x := by
        funext x
        have hAp2 : Aplus i₀ g x * Aplus i₀ g x = Aplus i₀ g x := by
          rcases Aplus_bool i₀ g x with h1 | h1 <;> rw [h1] <;> norm_num
        have hAm2 : Aminus i₀ g x * Aminus i₀ g x = Aminus i₀ g x := by
          rcases Aminus_bool i₀ g x with h1 | h1 <;> rw [h1] <;> norm_num
        have hd0 := hdisj x
        simp only [h]
        nlinarith [hAp2, hAm2, hd0]
      have hsq : ∀ S : Finset (Fin N), QStab.fc h S ^ 2 = QStab.fc h S * QStab.fc h S :=
        fun S => sq _
      simp_rw [hsq]
      rw [← hpl, hpt, QStab.E_add, hEAp, hEAm]; ring
    calc QStab.E (fun x => (pp x - pm x) ^ 2)
        = ∑ S : Finset (Fin N), (ρ ^ S.card * QStab.fc h S) ^ 2 := hE_sq
      _ ≤ ∑ S : Finset (Fin N), ρ ^ 2 * QStab.fc h S ^ 2 :=
          Finset.sum_le_sum fun S _ => hterm S
      _ = ρ ^ 2 * ∑ S : Finset (Fin N), QStab.fc h S ^ 2 := (Finset.mul_sum ..).symm
      _ = 2 * ρ ^ 2 * δ := by rw [hEh2]; ring
  exact ⟨hH9, hsimp, hM1, hM2, hM4, hMdiff⟩

/-! ## 3. Analytic Tail `ρ ∈ [15/16, 1)` -/

/-- Convexity of `x ↦ (1/32)^x` on `[0, 1/16]`:
`1 - (1/32)^x ≥ 16 * (1 - (1/32)^(1/16)) * x` for `x ∈ [0, 1/16]`. -/
private lemma one_sub_rpow_ge_linear {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 16) :
    16 * (1 - (1 / 32 : ℝ) ^ ((1 : ℝ) / 16)) * x ≤ 1 - (1 / 32 : ℝ) ^ x := by
  have h32 : (0 : ℝ) < 1 / 32 := by norm_num
  set a : ℝ := 1 - 16 * x
  set b : ℝ := 16 * x
  have ha : 0 ≤ a := by simp only [a]; linarith
  have hb : 0 ≤ b := by simp only [b]; linarith
  have hab : a + b = 1 := by simp only [a, b]; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (Real.log (1 / 32 : ℝ) * ((1 : ℝ) / 16))) ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hlhs : b * (Real.log (1 / 32 : ℝ) * ((1 : ℝ) / 16)) = Real.log (1 / 32 : ℝ) * x := by
    simp only [b]; ring
  rw [hlhs, ← Real.rpow_def_of_pos h32, ← Real.rpow_def_of_pos h32] at hconv
  simp only [a, b] at hconv
  linarith

/-- Analytic high-`ρ` tail of Claim 3: `ρ ∈ [15/16, 1)` and `0 < δ ≤ 1/32`. -/
private lemma claim3_tail {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    {i₀ : Fin N} (hδ_pos : 0 < (1 - QStab.fc g {i₀}) / 2)
    (hδ_le : (1 - QStab.fc g {i₀}) / 2 ≤ 1 / 32)
    {ρ : ℝ} (hρ_lo : 15 / 16 ≤ ρ) (hρ_hi : ρ < 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  set δ : ℝ := (1 - QStab.fc g {i₀}) / 2
  obtain ⟨hH9, hsimp, hM1, hM2, _, _⟩ :=
    fiber_H9_reduction hbal hB hmono i₀ (by linarith) hρ_hi.le
  have hδ_eq : (1 - QStab.fc g {i₀}) / 2 = δ := rfl
  rw [hδ_eq] at hM1 hM2
  set pp := QStab.T ρ (Aplus i₀ g)
  set pm := QStab.T ρ (Aminus i₀ g)
  -- Pointwise polynomial bound from `tailPolyBox`.
  have hpt : ∀ x, H9 ρ (pp x) (pm x) ≤
      (-450 : ℝ) * (pp x + pm x) + 450 * (pp x ^ 2 + pm x ^ 2) +
      1152 * (1 - ρ) * (pp x + pm x) := by
    intro x
    obtain ⟨hpp0, hpm0, hsum1⟩ := hsimp x
    have h := checkNDPoly_simplex_bound checkTailPoly_ok (by decide) (by decide)
      (r := ρ) (p := pp x) (q := pm x)
      (by norm_num [tailPolyBox]; linarith) (by norm_num [tailPolyBox]; linarith)
      hpp0 hpm0 hsum1
    norm_num [tailPolyBox] at h
    linarith
  -- Take expectation.
  have hE_le : QStab.E (fun x => H9 ρ (pp x) (pm x)) ≤
      (-450 : ℝ) * (2 * δ) + 450 * (2 * δ ^ ((2 : ℝ) / (1 + ρ ^ 2))) +
      1152 * (1 - ρ) * (2 * δ) := by
    have h1 := QStab.E_mono hpt
    have h2 : QStab.E (fun x =>
        (-450 : ℝ) * (pp x + pm x) + 450 * (pp x ^ 2 + pm x ^ 2) +
        1152 * (1 - ρ) * (pp x + pm x)) =
        (-450 : ℝ) * QStab.E (fun x => pp x + pm x) +
        450 * QStab.E (fun x => pp x ^ 2 + pm x ^ 2) +
        1152 * (1 - ρ) * QStab.E (fun x => pp x + pm x) := by
      rw [QStab.E_add, QStab.E_add, QStab.E_smul, QStab.E_smul, QStab.E_smul]
    rw [h2, hM1] at h1
    linarith
  -- Factor `δ ^ (2 / (1 + ρ^2)) = δ * δ ^ ((1 - ρ^2) / (1 + ρ^2))`.
  have h1r2_pos : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
  have hpow_fac : δ ^ ((2 : ℝ) / (1 + ρ ^ 2)) = δ * δ ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)) := by
    have hexp : (2 : ℝ) / (1 + ρ ^ 2) = 1 + (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
      field_simp [h1r2_pos.ne']; ring
    rw [hexp, Real.rpow_add hδ_pos, Real.rpow_one]
  -- Bound `δ ^ ((1 - ρ^2) / (1 + ρ^2)) ≤ (1/32) ^ (1 - ρ)`.
  have hexp_ge : 1 - ρ ≤ (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
    rw [le_div_iff₀ h1r2_pos]
    nlinarith [sq_nonneg (1 - ρ)]
  have hexp_nn : 0 ≤ (1 - ρ ^ 2) / (1 + ρ ^ 2) := by linarith
  have hδ_pow_le : δ ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)) ≤ (1 / 32 : ℝ) ^ (1 - ρ) := by
    calc δ ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2))
        ≤ (1 / 32 : ℝ) ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)) :=
          Real.rpow_le_rpow hδ_pos.le hδ_le hexp_nn
      _ ≤ (1 / 32 : ℝ) ^ (1 - ρ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge
  have hlin := one_sub_rpow_ge_linear (x := 1 - ρ) (by linarith) (by linarith)
  have hE_final : QStab.E (fun x => H9 ρ (pp x) (pm x)) ≤
      ((-450 : ℝ) * (16 * (1 - (1 / 32 : ℝ) ^ ((1 : ℝ) / 16))) + 1152) *
      ((1 - ρ) * (2 * δ)) := by
    rw [hpow_fac] at hE_le
    have hstep : 450 * (2 * (δ * δ ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)))) ≤
        450 * (2 * (δ * (1 / 32 : ℝ) ^ (1 - ρ))) := by
      have : 0 ≤ 450 * (2 * δ) := by positivity
      nlinarith
    have hstep2 : 450 * (2 * δ) * (16 * (1 - (1 / 32 : ℝ) ^ ((1 : ℝ) / 16)) * (1 - ρ)) ≤
        450 * (2 * δ) * (1 - (1 / 32 : ℝ) ^ (1 - ρ)) := by
      have : 0 ≤ 450 * (2 * δ) := by positivity
      exact mul_le_mul_of_nonneg_left hlin this
    nlinarith
  have hneg := claim3_tail_exp_neg
  have hpos_fac : 0 < (1 - ρ) * (2 * δ) := by
    have h1mr : 0 < 1 - ρ := by linarith
    positivity
  have hlt : QStab.E (fun x => H9 ρ (pp x) (pm x)) < 0 :=
    lt_of_le_of_lt hE_final (mul_neg_of_neg_of_pos hneg hpos_fac)
  linarith

/-! ## 4. The 16 Interior Boxes Covering `[3/20, 15/16]` -/

/-- Decidable structural invariants of all 16 interior boxes `ndBoxes k`. -/
private lemma ndBoxes_props :
    ∀ k : Fin 16,
      (ndBoxes k).rlNum < (ndBoxes k).rhNum ∧
      0 < (ndBoxes k).rDen ∧
      (ndBoxes k).rhNum < (ndBoxes k).rDen ∧
      0 < (ndBoxes k).rlNum ∧
      0 ≤ (ndBoxes k).c1 ∧
      0 ≤ (ndBoxes k).c3 ∧
      0 ≤ (ndBoxes k).c6 ∧
      (ndBoxes k).cR = 0 := by
  decide

/-- Single interior box `k : Fin 16` of Claim 3. -/
private lemma claim3_box (k : Fin 16) {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    {i₀ : Fin N} (hδ_pos : 0 < (1 - QStab.fc g {i₀}) / 2)
    (hδ_le : (1 - QStab.fc g {i₀}) / 2 ≤ 1 / 32)
    {ρ : ℝ}
    (hρ_lo : ((ndBoxes k).rlNum : ℝ) / ((ndBoxes k).rDen : ℝ) ≤ ρ)
    (hρ_hi : ρ ≤ ((ndBoxes k).rhNum : ℝ) / ((ndBoxes k).rDen : ℝ)) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  set bx := ndBoxes k
  obtain ⟨hrlh, hden, hrh_lt, hrl_pos, hc1_nn, hc3_nn, hc6_nn, hcR0⟩ := ndBoxes_props k
  set rh : ℝ := (bx.rhNum : ℝ) / (bx.rDen : ℝ)
  set δ : ℝ := (1 - QStab.fc g {i₀}) / 2
  have hden_pos : (0 : ℝ) < (bx.rDen : ℝ) := Nat.cast_pos.mpr hden
  have hrl_posR : (0 : ℝ) < (bx.rlNum : ℝ) / (bx.rDen : ℝ) :=
    div_pos (Nat.cast_pos.mpr hrl_pos) hden_pos
  have hrh_lt1 : rh < 1 := (div_lt_one hden_pos).mpr (Nat.cast_lt.mpr hrh_lt)
  have hρ0 : 0 < ρ := lt_of_lt_of_le hrl_posR hρ_lo
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ_hi hrh_lt1
  obtain ⟨hH9, hsimp, hM1, hM2, hM4, hMdiff⟩ :=
    fiber_H9_reduction hbal hB hmono i₀ hρ0 hρ1.le
  have hδ_eq : (1 - QStab.fc g {i₀}) / 2 = δ := rfl
  rw [hδ_eq] at hM1 hM2 hM4 hMdiff
  set pp := QStab.T ρ (Aplus i₀ g)
  set pm := QStab.T ρ (Aminus i₀ g)
  set c0 : ℝ := (bx.c0 : ℝ) / 1000
  set c1 : ℝ := (bx.c1 : ℝ) / 1000
  set c3 : ℝ := (bx.c3 : ℝ) / 1000
  set c6 : ℝ := (bx.c6 : ℝ) / 1000
  have hc1R : 0 ≤ c1 := div_nonneg (by exact_mod_cast hc1_nn) (by norm_num)
  have hc3R : 0 ≤ c3 := div_nonneg (by exact_mod_cast hc3_nn) (by norm_num)
  have hc6R : 0 ≤ c6 := div_nonneg (by exact_mod_cast hc6_nn) (by norm_num)
  -- Pointwise polynomial bound from `checkInteriorPoly_ok k`.
  have hpt : ∀ x, H9 ρ (pp x) (pm x) ≤
      c0 * (pp x + pm x) + c1 * (pp x ^ 2 + pm x ^ 2) +
      c3 * (pp x ^ 4 + pm x ^ 4) + c6 * (pp x - pm x) ^ 2 := by
    intro x
    obtain ⟨hpp0, hpm0, hsum1⟩ := hsimp x
    have h := checkNDPoly_simplex_bound (checkInteriorPoly_ok k) hrlh hden
      (r := ρ) (p := pp x) (q := pm x) hρ_lo hρ_hi hpp0 hpm0 hsum1
    change H9 ρ (pp x) (pm x) ≤
      c0 * (pp x + pm x) + c1 * (pp x ^ 2 + pm x ^ 2) +
      c3 * (pp x ^ 4 + pm x ^ 4) + c6 * (pp x - pm x) ^ 2 +
      ((bx.cR : ℝ) / 1000) * (1 - ρ) * (pp x + pm x) at h
    rw [hcR0] at h
    norm_num at h
    exact h
  -- Take expectation.
  have hE_le : QStab.E (fun x => H9 ρ (pp x) (pm x)) ≤
      c0 * (2 * δ) +
      c1 * (2 * δ ^ ((2 : ℝ) / (1 + ρ ^ 2))) +
      c3 * (2 * δ ^ ((4 : ℝ) / (1 + 3 * ρ ^ 2))) +
      c6 * (2 * ρ ^ 2 * δ) := by
    have h1 := QStab.E_mono hpt
    have h2 : QStab.E (fun x =>
        c0 * (pp x + pm x) + c1 * (pp x ^ 2 + pm x ^ 2) +
        c3 * (pp x ^ 4 + pm x ^ 4) + c6 * (pp x - pm x) ^ 2) =
        c0 * QStab.E (fun x => pp x + pm x) +
        c1 * QStab.E (fun x => pp x ^ 2 + pm x ^ 2) +
        c3 * QStab.E (fun x => pp x ^ 4 + pm x ^ 4) +
        c6 * QStab.E (fun x => (pp x - pm x) ^ 2) := by
      rw [QStab.E_add, QStab.E_add, QStab.E_add,
          QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul]
    rw [h2, hM1] at h1
    have ht1 := mul_le_mul_of_nonneg_left hM2 hc1R
    have ht3 := mul_le_mul_of_nonneg_left hM4 hc3R
    have ht6 := mul_le_mul_of_nonneg_left hMdiff hc6R
    linarith
  -- Monotonicity of exponents in `ρ ≤ rh < 1` and base in `0 < δ ≤ 1/32`.
  have h1r2_pos : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
  have h1rh2_pos : (0 : ℝ) < 1 + rh ^ 2 := by positivity
  have h13r2_pos : (0 : ℝ) < 1 + 3 * ρ ^ 2 := by positivity
  have h13rh2_pos : (0 : ℝ) < 1 + 3 * rh ^ 2 := by positivity
  have hsq_le : ρ ^ 2 ≤ rh ^ 2 := pow_le_pow_left₀ hρ0.le hρ_hi 2
  have he1_le : (1 - rh ^ 2) / (1 + rh ^ 2) ≤ (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
    rw [div_le_div_iff₀ h1rh2_pos h1r2_pos]; nlinarith
  have he3_le : 3 * (1 - rh ^ 2) / (1 + 3 * rh ^ 2) ≤ 3 * (1 - ρ ^ 2) / (1 + 3 * ρ ^ 2) := by
    rw [div_le_div_iff₀ h13rh2_pos h13r2_pos]; nlinarith
  have he1_nn : 0 ≤ (1 - ρ ^ 2) / (1 + ρ ^ 2) :=
    div_nonneg (by nlinarith) h1r2_pos.le
  have he3_nn : 0 ≤ 3 * (1 - ρ ^ 2) / (1 + 3 * ρ ^ 2) :=
    div_nonneg (by nlinarith) h13r2_pos.le
  have hpow1_fac : δ ^ ((2 : ℝ) / (1 + ρ ^ 2)) = δ * δ ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)) := by
    have hexp : (2 : ℝ) / (1 + ρ ^ 2) = 1 + (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
      field_simp [h1r2_pos.ne']; ring
    rw [hexp, Real.rpow_add hδ_pos, Real.rpow_one]
  have hpow3_fac : δ ^ ((4 : ℝ) / (1 + 3 * ρ ^ 2)) =
      δ * δ ^ (3 * (1 - ρ ^ 2) / (1 + 3 * ρ ^ 2)) := by
    have hexp : (4 : ℝ) / (1 + 3 * ρ ^ 2) = 1 + 3 * (1 - ρ ^ 2) / (1 + 3 * ρ ^ 2) := by
      field_simp [h13r2_pos.ne']; ring
    rw [hexp, Real.rpow_add hδ_pos, Real.rpow_one]
  have hp1_le : δ ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)) ≤ (1 / 32 : ℝ) ^ ((1 - rh ^ 2) / (1 + rh ^ 2)) :=
    (Real.rpow_le_rpow hδ_pos.le hδ_le he1_nn).trans
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he1_le)
  have hp3_le : δ ^ (3 * (1 - ρ ^ 2) / (1 + 3 * ρ ^ 2)) ≤
      (1 / 32 : ℝ) ^ (3 * (1 - rh ^ 2) / (1 + 3 * rh ^ 2)) :=
    (Real.rpow_le_rpow hδ_pos.le hδ_le he3_nn).trans
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he3_le)
  -- Combine with `claim3_interior_exp_neg k`.
  have hE_final : QStab.E (fun x => H9 ρ (pp x) (pm x)) ≤
      (c0 + c1 * (1 / 32 : ℝ) ^ ((1 - rh ^ 2) / (1 + rh ^ 2)) +
        c3 * (1 / 32 : ℝ) ^ (3 * (1 - rh ^ 2) / (1 + 3 * rh ^ 2)) +
        c6 * rh ^ 2) * (2 * δ) := by
    rw [hpow1_fac, hpow3_fac] at hE_le
    have h2δ_nn : 0 ≤ 2 * δ := by positivity
    have h1 := mul_le_mul_of_nonneg_left hp1_le (mul_nonneg hc1R h2δ_nn)
    have h3 := mul_le_mul_of_nonneg_left hp3_le (mul_nonneg hc3R h2δ_nn)
    have h6 := mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hc6R h2δ_nn)
    linarith
  have hneg : c0 + c1 * (1 / 32 : ℝ) ^ ((1 - rh ^ 2) / (1 + rh ^ 2)) +
      c3 * (1 / 32 : ℝ) ^ (3 * (1 - rh ^ 2) / (1 + 3 * rh ^ 2)) +
      c6 * rh ^ 2 < 0 := claim3_interior_exp_neg k
  have hlt : QStab.E (fun x => H9 ρ (pp x) (pm x)) < 0 :=
    lt_of_le_of_lt hE_final (mul_neg_of_neg_of_pos hneg (by positivity))
  linarith

/-- Interior band of Claim 3: all 16 contiguous boxes covering `ρ ∈ [3/20, 15/16]`. -/
private lemma claim3_interior {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    {i₀ : Fin N} (hδ_pos : 0 < (1 - QStab.fc g {i₀}) / 2)
    (hδ_le : (1 - QStab.fc g {i₀}) / 2 ≤ 1 / 32)
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ ≤ 15 / 16) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  by_cases h0 : ρ ≤ 447 / 2560
  · exact claim3_box ⟨0, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h1 : ρ ≤ 510 / 2560
  · exact claim3_box ⟨1, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h2 : ρ ≤ 318 / 1280
  · exact claim3_box ⟨2, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h3 : ρ ≤ 222 / 640
  · exact claim3_box ⟨3, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h4 : ρ ≤ 285 / 640
  · exact claim3_box ⟨4, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h5 : ρ ≤ 348 / 640
  · exact claim3_box ⟨5, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h6 : ρ ≤ 759 / 1280
  · exact claim3_box ⟨6, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h7 : ρ ≤ 822 / 1280
  · exact claim3_box ⟨7, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h8 : ρ ≤ 885 / 1280
  · exact claim3_box ⟨8, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h9 : ρ ≤ 948 / 1280
  · exact claim3_box ⟨9, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h10 : ρ ≤ 1011 / 1280
  · exact claim3_box ⟨10, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h11 : ρ ≤ 1074 / 1280
  · exact claim3_box ⟨11, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h12 : ρ ≤ 2211 / 2560
  · exact claim3_box ⟨12, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h13 : ρ ≤ 2274 / 2560
  · exact claim3_box ⟨13, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  by_cases h14 : ρ ≤ 2337 / 2560
  · exact claim3_box ⟨14, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)
  exact claim3_box ⟨15, by decide⟩ hbal hB hmono hδ_pos hδ_le (by norm_num [ndBoxes]; linarith) (by norm_num [ndBoxes]; linarith)

/-! ## 5. Unconditional Headline Theorems (Proposition 2.3) -/

/-- For a Boolean non-dictator `g`, every level-1 Fourier coefficient satisfies `ĝ({i₀}) < 1`. -/
private lemma fc_singleton_lt_one_of_not_dictator {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : YuQ9.Spec.IsBoolean g) (hnotdict : ¬ YuQ9.Spec.IsDictator g) (i₀ : Fin N) :
    QStab.fc g {i₀} < 1 := by
  have hle : QStab.fc g {i₀} ≤ 1 := by
    unfold QStab.fc
    calc QStab.E (fun x => g x * QStab.chi {i₀} x)
        ≤ QStab.E (fun _ => (1 : ℝ)) := QStab.E_mono fun x => by
          rw [QStab.chi_singleton]
          rcases hB x with h1 | h1 <;> rcases QStab.sgn_eq_or (x i₀) with h2 | h2 <;>
            rw [h1, h2] <;> norm_num
      _ = 1 := QStab.E_const 1
  rcases hle.eq_or_lt with heq | hlt
  · exfalso
    apply hnotdict
    rw [YuQ9.Bridge.isDictator_iff_qstab]
    exact ⟨i₀, Or.inl (QStab.eq_sgn_of_fc_singleton_eq_one hB heq)⟩
  · exact hlt

/-- **Proposition 2.3 (Claim 3, Unconditional Strict Near-Dictator Stability, `β ≥ 15/16`)**:
For every balanced monotone Boolean non-dictator `g : (Fin N → Bool) → ℝ` with
`15/16 ≤ ĝ({i₀})` and every `ρ ∈ [3/20, 1)`, `E[F₉(T_ρ g)] < F₉(ρ)`. -/
theorem claim3_near_dictator_strict {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnotdict : ¬ YuQ9.Spec.IsDictator g)
    {i₀ : Fin N} (hβ : 15 / 16 ≤ QStab.fc g {i₀})
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ < 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  have hlt1 := fc_singleton_lt_one_of_not_dictator hB hnotdict i₀
  have hδ_pos : 0 < (1 - QStab.fc g {i₀}) / 2 := by linarith
  have hδ_le : (1 - QStab.fc g {i₀}) / 2 ≤ 1 / 32 := by linarith
  rcases le_or_gt ρ (15 / 16) with hle | hgt
  · exact claim3_interior hbal hB hmono hδ_pos hδ_le hρ_lo hle
  · exact claim3_tail hbal hB hmono hδ_pos hδ_le hgt.le hρ_hi

/-- **Proposition 2.3 (Claim 3, Unconditional Strict, from `distToSignedDictator ≤ 1/32`)**. -/
theorem claim3_near_dictator_of_dist_le {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnotdict : ¬ YuQ9.Spec.IsDictator g)
    {i₀ : Fin N} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : distToSignedDictator g i₀ σ ≤ 1 / 32)
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ < 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  rw [distToSignedDictator_eq hB i₀ hσ] at hd
  have hnn := fc_singleton_nonneg_of_isMonotone hmono i₀
  have hβ : 15 / 16 ≤ QStab.fc g {i₀} := by
    rcases hσ with rfl | rfl <;> linarith
  exact claim3_near_dictator_strict hbal hB hmono hnotdict hβ hρ_lo hρ_hi

/-- **Proposition 2.3 (Claim 3, Unconditional Strict, from `¬ DistToDictatorsGe g (1/32)`)**. -/
theorem claim3_near_dictator_of_not_distGe {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnotdict : ¬ YuQ9.Spec.IsDictator g)
    (hnear : ¬ DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ < 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  rw [distToDictatorsGe_iff_fc_le hB hmono] at hnear
  push Not at hnear
  obtain ⟨i₀, hi₀⟩ := hnear
  exact claim3_near_dictator_strict hbal hB hmono hnotdict hi₀.le hρ_lo hρ_hi

/-- **Proposition 2.3 (Claim 3, Unconditional Non-Strict on `[3/20, 1]`, allowing dictators & `ρ = 1`)**. -/
theorem claim3_near_dictator {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    {i₀ : Fin N} (hβ : 15 / 16 ≤ QStab.fc g {i₀})
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ ≤ 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ := by
  by_cases hdict : YuQ9.Spec.IsDictator g
  · rw [YuQ9.Bridge.expect_noiseOp_dictator F9_neg hdict, abs_of_nonneg (by linarith)]
  · rcases hρ_hi.eq_or_lt with rfl | hlt
    · rw [YuQ9.Bridge.expect_eq_qstab]
      have hpt : (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp 1 g x)) = fun _ => YuQ9.Spec.F9 1 := by
        funext x
        rw [YuQ9.Bridge.noiseOp_eq_qstab, QStab.T_one]
        rcases hB x with h | h
        · rw [h]
        · rw [h]; norm_num [YuQ9.Spec.F9]
      rw [hpt, QStab.E_const]
    · exact (claim3_near_dictator_strict hbal hB hmono hdict hβ hρ_lo hlt).le

/-- **Proposition 2.3 (Claim 3, Unconditional Non-Strict on `[3/20, 1]`, from `¬ DistToDictatorsGe g (1/32)`)**. -/
theorem claim3_near_dictator_of_not_distGe_Icc {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnear : ¬ DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ ≤ 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ := by
  rw [distToDictatorsGe_iff_fc_le hB hmono] at hnear
  push Not at hnear
  obtain ⟨i₀, hi₀⟩ := hnear
  exact claim3_near_dictator hbal hB hmono hi₀.le hρ_lo hρ_hi

end YuQ9.Exterior


