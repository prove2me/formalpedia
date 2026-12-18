-- Prove2me | Definitions.hex_7b.hex_c5.Def_YuQ9_Base97_BernsteinUr
-- name    : YuQ9_Base97_BernsteinUr
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T11:29:06.379462+00:00
-- url     : https://prove2.me/theorems/7bc59bcc-e3cb-56ad-9cfa-701d12bff367
-- title:
--   YuQ9.Base97.BernsteinUr: clean re-lift of the upstream module, minimal header
-- statement:
--   Clean re-lift of the upstream module. The raw E-chain card for this module has a cumulative import closure that redeclares names the clean cards also declare, so it cannot sit in a closure next to them. This card carries the same declarations with a minimal header, so it can. The duplicate declaration is deliberate: the platform holds both, and no card imports both.

import Mathlib
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_03.hex_27.Def_YuQ9_Base97_Rows
import Definitions.hex_6d.hex_84.Def_YuQ9_Exterior_Claim1
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.BoxIntegral.UnitPartition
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
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Zorn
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
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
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
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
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
import Mathlib.Topology.Order.WithTop

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Section 3.3: Degree-10 Bernstein `U_{r_0} - U_r` Correction & Unconditional `PeanoSteinKhintchine`

Formalizes Section 3.3 of `refs/yu_q9_end_to_end_proof.tex` (matching `exact_coupled.py`,
`exact_full.py`, and `exact_advanced.py`):

1. **Unconditional `PeanoSteinKhintchine` bridge** (`peanoSteinKhintchine_proved`):
   discharges `YuQ9.Exterior.PeanoSteinKhintchine` directly from `YuQ9.Base97.Stein.khintchine_stein_part2`.
2. **Objective monotonicity in `r` at `q = 9`** (`sectionObjF9_mono_r`, `E_F9_section_le_anchor`):
   for `0 ≤ r ≤ r₀`, `(F_9(a + r b) + F_9(a - r b)) / 2 ≤ (F_9(a + r₀ b) + F_9(a - r₀ b)) / 2`.
3. **Univariate degree-`d` Bernstein basis & moment-enclosure upper bound on `[r_lo, r_hi]`**:
   - Exact binomial shift `affineShiftPoly` and Bernstein transform `bernCoeff` (plus pure-`ℚ`
     `bernCoeffQ` and cast lemma), matching `exact_coupled.unib`.
   - `evalPoly_eq_sum_bernCoeff`, `evalPoly_le_of_bernCoeff_le`, and the master moment-interval
     Bernstein theorem `evalPoly_moment_linear_le_bern` (specialized at degree `10` for `U_{r₀} - U_r`).
4. **Twelve Source Moments (`SourceMoment`)** and exact `U_{r_0} - U_r` symbolic expansions for
   every `r`-dependent Base97 equality (`h₃, h₄`) and active row (Rows `7–16`, `26–37`, `50–53`,
   `58–66`, where Rows `58–66` carry `k₅ = r⁷(1 - r³)` of degree `10`), together with the
   master degree-10 Bernstein upper-anchor transfer theorem `anchor_expectation_bernstein10`.
-/

namespace YuQ9.Base97.BernsteinUr

open Finset QStab YuQ9.HC YuQ9.Base97 YuQ9.Base97.Rows YuQ9.Base97.Stein

/-! ## Part 1: Unconditional Bridge for `YuQ9.Exterior.PeanoSteinKhintchine` -/

/-- Unconditional proof of `YuQ9.Exterior.PeanoSteinKhintchine` (Lemma 3.2(2))
via `YuQ9.Base97.Stein.khintchine_stein_part2`. -/
theorem peanoSteinKhintchine_proved : YuQ9.Exterior.PeanoSteinKhintchine := by
  intro N u δ hnorm hu hδ1
  have hδ0 : 0 < δ := by
    by_contra hle
    push Not at hle
    have hu0 : ∀ i : Fin N, u i = 0 := fun i => by
      have hab : |u i| ≤ 0 := le_trans (hu i) hle
      exact abs_nonpos_iff.mp hab
    have hsum0 : (∑ i : Fin N, u i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hu0 i]; ring
    linarith
  have hpow : QStab.pow_sum u 2 = 1 := hnorm
  simpa [YuQ9.Base97.Stein.a0] using
    YuQ9.Base97.Stein.khintchine_stein_part2 (u := u) (δ := δ) hpow hδ0 hδ1 hu

/-! ## Part 2: Monotonicity of the `q = 9` Section Objective in `r` -/

/-- The reflected section `q = 9` objective `(F_9(a + r b) + F_9(a - r b)) / 2`. -/
noncomputable def sectionObjF9 (a b r : ℝ) : ℝ :=
  (YuQ9.Spec.F9 (a + r * b) + YuQ9.Spec.F9 (a - r * b)) / 2

/-- Exact even-power expansion of `sectionObjF9` in `a²` and `(r b)²` with nonnegative coefficients. -/
lemma sectionObjF9_expand (a b r : ℝ) :
    sectionObjF9 a b r =
      36 * (a ^ 2 + (r * b) ^ 2) +
      126 * (a ^ 4 + 6 * a ^ 2 * (r * b) ^ 2 + (r * b) ^ 4) +
      84 * (a ^ 6 + 15 * a ^ 4 * (r * b) ^ 2 + 15 * a ^ 2 * (r * b) ^ 4 + (r * b) ^ 6) +
      9 * (a ^ 8 + 28 * a ^ 6 * (r * b) ^ 2 + 70 * a ^ 4 * (r * b) ^ 4 +
           28 * a ^ 2 * (r * b) ^ 6 + (r * b) ^ 8) := by
  unfold sectionObjF9 YuQ9.Spec.F9
  ring

/-- Pointwise monotonicity of the `q = 9` section objective in `r`:
for `0 ≤ r ≤ r₀` and arbitrary `a, b ∈ ℝ`, `sectionObjF9 a b r ≤ sectionObjF9 a b r₀`. -/
theorem sectionObjF9_mono_r {a b r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) :
    sectionObjF9 a b r ≤ sectionObjF9 a b r₀ := by
  rw [sectionObjF9_expand, sectionObjF9_expand]
  have hs : (r * b) ^ 2 ≤ (r₀ * b) ^ 2 := by
    have hr2 : r ^ 2 ≤ r₀ ^ 2 := by nlinarith
    have h1 : (r * b) ^ 2 = r ^ 2 * b ^ 2 := by ring
    have h2 : (r₀ * b) ^ 2 = r₀ ^ 2 * b ^ 2 := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hr2 (sq_nonneg b)
  have hs0 : 0 ≤ (r * b) ^ 2 := sq_nonneg _
  have hs2 : ((r * b) ^ 2) ^ 2 ≤ ((r₀ * b) ^ 2) ^ 2 := pow_le_pow_left₀ hs0 hs 2
  have hs3 : ((r * b) ^ 2) ^ 3 ≤ ((r₀ * b) ^ 2) ^ 3 := pow_le_pow_left₀ hs0 hs 3
  have hs4 : ((r * b) ^ 2) ^ 4 ≤ ((r₀ * b) ^ 2) ^ 4 := pow_le_pow_left₀ hs0 hs 4
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have ha4 : 0 ≤ a ^ 4 := by positivity
  have ha6 : 0 ≤ a ^ 6 := by positivity
  have h4 : (r * b) ^ 4 ≤ (r₀ * b) ^ 4 := by convert hs2 using 1 <;> ring
  have h6 : (r * b) ^ 6 ≤ (r₀ * b) ^ 6 := by convert hs3 using 1 <;> ring
  have h8 : (r * b) ^ 8 ≤ (r₀ * b) ^ 8 := by convert hs4 using 1 <;> ring
  have hm2 : a ^ 2 * (r * b) ^ 2 ≤ a ^ 2 * (r₀ * b) ^ 2 := mul_le_mul_of_nonneg_left hs ha2
  have hm42 : a ^ 4 * (r * b) ^ 2 ≤ a ^ 4 * (r₀ * b) ^ 2 := mul_le_mul_of_nonneg_left hs ha4
  have hm24 : a ^ 2 * (r * b) ^ 4 ≤ a ^ 2 * (r₀ * b) ^ 4 := mul_le_mul_of_nonneg_left h4 ha2
  have hm62 : a ^ 6 * (r * b) ^ 2 ≤ a ^ 6 * (r₀ * b) ^ 2 := mul_le_mul_of_nonneg_left hs ha6
  have hm44 : a ^ 4 * (r * b) ^ 4 ≤ a ^ 4 * (r₀ * b) ^ 4 := mul_le_mul_of_nonneg_left h4 ha4
  have hm26 : a ^ 2 * (r * b) ^ 6 ≤ a ^ 2 * (r₀ * b) ^ 6 := mul_le_mul_of_nonneg_left h6 ha2
  linarith

/-- Expectation monotonicity of the `q = 9` section objective to the upper anchor `r₀ ≥ r ≥ 0`. -/
theorem E_F9_section_le_anchor {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι)
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) :
    E (fun z => sectionObjF9 (S.a r z) (S.b r z) r) ≤
      E (fun z => sectionObjF9 (S.a r z) (S.b r z) r₀) :=
  E_mono fun _ => sectionObjF9_mono_r hr0 hrr₀

/-! ## Part 3: Univariate Degree-`d` Bernstein Representation & Moment-Enclosure Bound -/

/-- Evaluate a real polynomial of degree `≤ d` given by coefficients `c : Fin (d + 1) → ℝ`. -/
def evalPoly {d : ℕ} (c : Fin (d + 1) → ℝ) (r : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), c k * r ^ (k : ℕ)

/-- Affine power-basis shift of `c` from `[r_lo, r_hi]` to `[0, 1]`:
`evalPoly (affineShiftPoly d r_lo r_hi c) t = evalPoly c (r_lo + (r_hi - r_lo) * t)`. -/
def affineShiftPoly (d : ℕ) (r_lo r_hi : ℝ) (c : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ :=
  ∑ k : Fin (d + 1),
    if (j : ℕ) ≤ (k : ℕ) then
      c k * (Nat.choose (k : ℕ) (j : ℕ) : ℝ) * r_lo ^ ((k : ℕ) - (j : ℕ)) * (r_hi - r_lo) ^ (j : ℕ)
    else 0

/-- Degree-`d` Bernstein basis polynomial `B_{d,i}(t) = C(d, i) t^i (1 - t)^{d - i}`. -/
def bernBasis (d : ℕ) (i : Fin (d + 1)) (t : ℝ) : ℝ :=
  (Nat.choose d (i : ℕ) : ℝ) * t ^ (i : ℕ) * (1 - t) ^ (d - (i : ℕ))

/-- Univariate degree-`d` Bernstein coefficients on `[r_lo, r_hi]`, matching `exact_coupled.unib`. -/
noncomputable def bernCoeff (d : ℕ) (r_lo r_hi : ℝ) (c : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  ∑ j : Fin (d + 1),
    if (j : ℕ) ≤ (i : ℕ) then
      affineShiftPoly d r_lo r_hi c j *
        ((Nat.choose (i : ℕ) (j : ℕ) : ℝ) / (Nat.choose d (j : ℕ) : ℝ))
    else 0

/-- Pure-rational degree-`d` affine shift (computable for `decide +kernel`). -/
def affineShiftPolyQ (d : ℕ) (r_lo r_hi : ℚ) (c : Fin (d + 1) → ℚ) (j : Fin (d + 1)) : ℚ :=
  ∑ k : Fin (d + 1),
    if (j : ℕ) ≤ (k : ℕ) then
      c k * (Nat.choose (k : ℕ) (j : ℕ) : ℚ) * r_lo ^ ((k : ℕ) - (j : ℕ)) * (r_hi - r_lo) ^ (j : ℕ)
    else 0

/-- Pure-rational degree-`d` Bernstein coefficients on `[r_lo, r_hi]`, matching `exact_coupled.unib`
over `ℚ` exactly. -/
def bernCoeffQ (d : ℕ) (r_lo r_hi : ℚ) (c : Fin (d + 1) → ℚ) (i : Fin (d + 1)) : ℚ :=
  ∑ j : Fin (d + 1),
    if (j : ℕ) ≤ (i : ℕ) then
      affineShiftPolyQ d r_lo r_hi c j *
        ((Nat.choose (i : ℕ) (j : ℕ) : ℚ) / (Nat.choose d (j : ℕ) : ℚ))
    else 0

lemma affineShiftPolyQ_cast (d : ℕ) (r_lo r_hi : ℚ) (c : Fin (d + 1) → ℚ) (j : Fin (d + 1)) :
    (affineShiftPolyQ d r_lo r_hi c j : ℝ) =
      affineShiftPoly d (r_lo : ℝ) (r_hi : ℝ) (fun k => (c k : ℝ)) j := by
  unfold affineShiftPolyQ affineShiftPoly
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> push_cast <;> rfl

lemma bernCoeffQ_cast (d : ℕ) (r_lo r_hi : ℚ) (c : Fin (d + 1) → ℚ) (i : Fin (d + 1)) :
    (bernCoeffQ d r_lo r_hi c i : ℝ) =
      bernCoeff d (r_lo : ℝ) (r_hi : ℝ) (fun k => (c k : ℝ)) i := by
  unfold bernCoeffQ bernCoeff
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [← affineShiftPolyQ_cast]; push_cast; rfl
  · simp

lemma evalPoly_affineShift (d : ℕ) (r_lo r_hi : ℝ) (c : Fin (d + 1) → ℝ) (t : ℝ) :
    evalPoly c (r_lo + (r_hi - r_lo) * t) = evalPoly (affineShiftPoly d r_lo r_hi c) t := by
  unfold evalPoly affineShiftPoly
  have hbinom : ∀ k : Fin (d + 1),
      c k * (r_lo + (r_hi - r_lo) * t) ^ (k : ℕ) =
        ∑ j : Fin (d + 1),
          (if (j : ℕ) ≤ (k : ℕ) then
            c k * (Nat.choose (k : ℕ) (j : ℕ) : ℝ) *
              r_lo ^ ((k : ℕ) - (j : ℕ)) * (r_hi - r_lo) ^ (j : ℕ)
          else 0) * t ^ (j : ℕ) := by
    intro k
    rw [add_comm r_lo ((r_hi - r_lo) * t), add_pow, Finset.mul_sum]
    have hsub : Finset.range ((k : ℕ) + 1) =
        (Finset.univ : Finset (Fin (d + 1))).image (fun j : Fin (d + 1) => (j : ℕ)) ∩
          Finset.range ((k : ℕ) + 1) := by
      ext m
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range,
        iff_and_self]
      intro hm
      exact ⟨⟨m, by omega⟩, rfl⟩
    have hsum_fin : ∑ j : Fin (d + 1),
          (if (j : ℕ) ≤ (k : ℕ) then
            c k * (Nat.choose (k : ℕ) (j : ℕ) : ℝ) *
              r_lo ^ ((k : ℕ) - (j : ℕ)) * (r_hi - r_lo) ^ (j : ℕ)
          else 0) * t ^ (j : ℕ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => (j : ℕ) ≤ (k : ℕ)),
          c k * (((r_hi - r_lo) * t) ^ (j : ℕ) * r_lo ^ ((k : ℕ) - (j : ℕ)) *
            (Nat.choose (k : ℕ) (j : ℕ) : ℝ)) := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]; ring
    rw [hsum_fin]
    refine Finset.sum_bij (fun m hm => ⟨m, by have := Finset.mem_range.mp hm; omega⟩) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩
    · intro m₁ _ m₂ _ h
      exact congrArg Fin.val h
    · intro j hj
      exact ⟨(j : ℕ), Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2), Fin.eta j _⟩
    · intro m _; rfl
  simp_rw [hbinom]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

lemma bernBasis_nonneg (d : ℕ) (i : Fin (d + 1)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bernBasis d i t := by
  unfold bernBasis
  have h1t : 0 ≤ 1 - t := by linarith
  positivity

lemma sum_bernBasis_eq_one (d : ℕ) (t : ℝ) :
    ∑ i : Fin (d + 1), bernBasis d i t = 1 := by
  unfold bernBasis
  calc ∑ i : Fin (d + 1), (Nat.choose d (i : ℕ) : ℝ) * t ^ (i : ℕ) * (1 - t) ^ (d - (i : ℕ))
      = ∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) * t ^ i * (1 - t) ^ (d - i) :=
        Fin.sum_univ_eq_sum_range (fun i => (Nat.choose d i : ℝ) * t ^ i * (1 - t) ^ (d - i)) (d + 1)
    _ = ∑ i ∈ Finset.range (d + 1), t ^ i * (1 - t) ^ (d - i) * (Nat.choose d i : ℝ) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = (t + (1 - t)) ^ d := (add_pow t (1 - t) d).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

/-- Exact degree-`d` Bernstein expansion of the monomial `t ^ j` (`j ≤ d`). -/
lemma pow_eq_sum_bernBasis (d : ℕ) (j : Fin (d + 1)) (t : ℝ) :
    t ^ (j : ℕ) =
      ∑ i : Fin (d + 1),
        (if (j : ℕ) ≤ (i : ℕ) then
          (Nat.choose (i : ℕ) (j : ℕ) : ℝ) / (Nat.choose d (j : ℕ) : ℝ)
        else 0) * bernBasis d i t := by
  have hjle : (j : ℕ) ≤ d := Nat.lt_succ_iff.mp j.isLt
  have hcdj_pos : (0 : ℝ) < (Nat.choose d (j : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hjle)
  have h1 : t ^ (j : ℕ) = t ^ (j : ℕ) * (t + (1 - t)) ^ (d - (j : ℕ)) := by
    have : t + (1 - t) = 1 := by ring
    rw [this, one_pow, mul_one]
  rw [h1, add_pow, Finset.mul_sum]
  have hfilt : ∑ i : Fin (d + 1),
        (if (j : ℕ) ≤ (i : ℕ) then
          (Nat.choose (i : ℕ) (j : ℕ) : ℝ) / (Nat.choose d (j : ℕ) : ℝ)
        else 0) * bernBasis d i t =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => (j : ℕ) ≤ (i : ℕ)),
        ((Nat.choose (i : ℕ) (j : ℕ) : ℝ) / (Nat.choose d (j : ℕ) : ℝ)) * bernBasis d i t := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
  rw [hfilt]
  refine Finset.sum_bij (fun m hm => ⟨(j : ℕ) + m, by have := Finset.mem_range.mp hm; omega⟩) ?_ ?_ ?_ ?_
  · intro m _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩
  · intro m₁ _ m₂ _ h
    have h' : (j : ℕ) + m₁ = (j : ℕ) + m₂ := congrArg Fin.val h
    omega
  · intro i hi
    have hji : (j : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
    refine ⟨(i : ℕ) - (j : ℕ), Finset.mem_range.mpr (by omega), ?_⟩
    apply Fin.ext; dsimp; omega
  · intro m hm
    have hmle : m ≤ d - (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hident : Nat.choose d ((j : ℕ) + m) * Nat.choose ((j : ℕ) + m) (j : ℕ) =
        Nat.choose d (j : ℕ) * Nat.choose (d - (j : ℕ)) m := by
      have h1 := Nat.choose_mul (n := d) (k := (j : ℕ) + m) (s := (j : ℕ)) (Nat.le_add_right _ _)
      have h2 : (j : ℕ) + m - (j : ℕ) = m := by omega
      rw [h2] at h1
      exact h1
    have hidentR : (Nat.choose d ((j : ℕ) + m) : ℝ) * (Nat.choose ((j : ℕ) + m) (j : ℕ) : ℝ) =
        (Nat.choose d (j : ℕ) : ℝ) * (Nat.choose (d - (j : ℕ)) m : ℝ) := by
      exact_mod_cast hident
    have hchoose_eq : ((Nat.choose ((j : ℕ) + m) (j : ℕ) : ℝ) / (Nat.choose d (j : ℕ) : ℝ)) *
        (Nat.choose d ((j : ℕ) + m) : ℝ) = (Nat.choose (d - (j : ℕ)) m : ℝ) := by
      field_simp [hcdj_pos.ne']
      linarith
    unfold bernBasis
    dsimp only
    have hsub : d - ((j : ℕ) + m) = d - (j : ℕ) - m := by omega
    rw [hsub, pow_add]
    calc t ^ (j : ℕ) * (t ^ m * (1 - t) ^ (d - (j : ℕ) - m) * (Nat.choose (d - (j : ℕ)) m : ℝ))
        = (Nat.choose (d - (j : ℕ)) m : ℝ) * (t ^ (j : ℕ) * t ^ m * (1 - t) ^ (d - (j : ℕ) - m)) := by ring
      _ = ((Nat.choose ((j : ℕ) + m) (j : ℕ) : ℝ) / (Nat.choose d (j : ℕ) : ℝ)) *
            (Nat.choose d ((j : ℕ) + m) : ℝ) * (t ^ (j : ℕ) * t ^ m * (1 - t) ^ (d - (j : ℕ) - m)) := by
          rw [hchoose_eq]
      _ = _ := by ring

/-- Exact Bernstein expansion of any degree-`≤ d` polynomial on `[r_lo, r_hi]`:
`P(r_lo + (r_hi - r_lo) * t) = ∑ i, bernCoeff d r_lo r_hi c i * bernBasis d i t`. -/
theorem evalPoly_eq_sum_bernCoeff (d : ℕ) (r_lo r_hi : ℝ) (c : Fin (d + 1) → ℝ) (t : ℝ) :
    evalPoly c (r_lo + (r_hi - r_lo) * t) =
      ∑ i : Fin (d + 1), bernCoeff d r_lo r_hi c i * bernBasis d i t := by
  rw [evalPoly_affineShift]
  unfold evalPoly bernCoeff
  have h1 : ∀ j : Fin (d + 1),
      affineShiftPoly d r_lo r_hi c j * t ^ (j : ℕ) =
        ∑ i : Fin (d + 1),
          (if (j : ℕ) ≤ (i : ℕ) then
            affineShiftPoly d r_lo r_hi c j *
              ((Nat.choose (i : ℕ) (j : ℕ) : ℝ) / (Nat.choose d (j : ℕ) : ℝ))
          else 0) * bernBasis d i t := by
    intro j
    rw [pow_eq_sum_bernBasis d j t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]

/-- Any point `r ∈ [r_lo, r_hi]` admits `t ∈ [0, 1]` with `r = r_lo + (r_hi - r_lo) * t`
(including the degenerate singleton `r_lo = r_hi`). -/
lemma exists_unit_param_of_mem_Icc {r_lo r_hi r : ℝ} (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = r_lo + (r_hi - r_lo) * t := by
  by_cases heq : r_lo = r_hi
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    linarith
  · have hpos : 0 < r_hi - r_lo := sub_pos.mpr (lt_of_le_of_ne (le_trans hrlo hrhi) heq)
    refine ⟨(r - r_lo) / (r_hi - r_lo), div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_⟩
    field_simp [hpos.ne']; ring

/-- Basic Bernstein upper bound: if every degree-`d` Bernstein coefficient on `[r_lo, r_hi]`
is `≤ M`, then `evalPoly c r ≤ M` for all `r ∈ [r_lo, r_hi]`. -/
theorem evalPoly_le_of_bernCoeff_le {d : ℕ} {r_lo r_hi r M : ℝ}
    (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi) (c : Fin (d + 1) → ℝ)
    (hbern : ∀ i : Fin (d + 1), bernCoeff d r_lo r_hi c i ≤ M) :
    evalPoly c r ≤ M := by
  obtain ⟨t, ht0, ht1, rfl⟩ := exists_unit_param_of_mem_Icc hrlo hrhi
  rw [evalPoly_eq_sum_bernCoeff]
  calc ∑ i : Fin (d + 1), bernCoeff d r_lo r_hi c i * bernBasis d i t
      ≤ ∑ i : Fin (d + 1), M * bernBasis d i t :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hbern i) (bernBasis_nonneg d i ht0 ht1)
    _ = M * ∑ i : Fin (d + 1), bernBasis d i t := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [sum_bernBasis_eq_one, mul_one]

/-- Interval multiplication upper bound: if `μ ∈ [L, U]`, then `z * μ ≤ max (z * L) (z * U)`. -/
lemma mul_le_max_endpoints {z μ L U : ℝ} (hL : L ≤ μ) (hU : μ ≤ U) :
    z * μ ≤ max (z * L) (z * U) := by
  rcases le_total 0 z with hz | hz
  · exact le_trans (mul_le_mul_of_nonneg_left hU hz) (le_max_right _ _)
  · exact le_trans (mul_le_mul_of_nonpos_left hL hz) (le_max_left _ _)

/-- **Master Section 3.3 Moment-Linearized Bernstein Upper Bound**:
For any degree-`≤ d` baseline polynomial `c₀(r)` and moment-coefficient polynomials `c_m(r)`
(`m : κ`), if each moment satisfies `μ m ∈ [L m, U m]` and every Bernstein slot `i : Fin (d + 1)`
satisfies
`bernCoeff d r_lo r_hi c0 i + ∑ m, max (bernCoeff d r_lo r_hi (cm m) i * L m) (bernCoeff d r_lo r_hi (cm m) i * U m) ≤ M`,
then `evalPoly c0 r + ∑ m, evalPoly (cm m) r * μ m ≤ M` uniformly for all `r ∈ [r_lo, r_hi]`. -/
theorem evalPoly_moment_linear_le_bern {d : ℕ} {κ : Type*} [Fintype κ]
    {r_lo r_hi r M : ℝ} (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi)
    (c0 : Fin (d + 1) → ℝ) (cm : κ → Fin (d + 1) → ℝ)
    (μ L U : κ → ℝ) (hμ : ∀ m, L m ≤ μ m ∧ μ m ≤ U m)
    (hbern : ∀ i : Fin (d + 1),
      bernCoeff d r_lo r_hi c0 i +
        ∑ m : κ, max (bernCoeff d r_lo r_hi (cm m) i * L m)
                     (bernCoeff d r_lo r_hi (cm m) i * U m) ≤ M) :
    evalPoly c0 r + ∑ m : κ, evalPoly (cm m) r * μ m ≤ M := by
  obtain ⟨t, ht0, ht1, rfl⟩ := exists_unit_param_of_mem_Icc hrlo hrhi
  rw [evalPoly_eq_sum_bernCoeff]
  have hsum_m : ∑ m : κ, evalPoly (cm m) (r_lo + (r_hi - r_lo) * t) * μ m =
      ∑ i : Fin (d + 1), (∑ m : κ, bernCoeff d r_lo r_hi (cm m) i * μ m) * bernBasis d i t := by
    calc ∑ m : κ, evalPoly (cm m) (r_lo + (r_hi - r_lo) * t) * μ m
        = ∑ m : κ, (∑ i : Fin (d + 1), bernCoeff d r_lo r_hi (cm m) i * bernBasis d i t) * μ m := by
          refine Finset.sum_congr rfl fun m _ => by rw [evalPoly_eq_sum_bernCoeff]
      _ = ∑ m : κ, ∑ i : Fin (d + 1), (bernCoeff d r_lo r_hi (cm m) i * μ m) * bernBasis d i t := by
          refine Finset.sum_congr rfl fun m _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin (d + 1), ∑ m : κ, (bernCoeff d r_lo r_hi (cm m) i * μ m) * bernBasis d i t :=
          Finset.sum_comm
      _ = ∑ i : Fin (d + 1), (∑ m : κ, bernCoeff d r_lo r_hi (cm m) i * μ m) * bernBasis d i t := by
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  rw [hsum_m, ← Finset.sum_add_distrib]
  have hcombine : ∀ i : Fin (d + 1),
      bernCoeff d r_lo r_hi c0 i * bernBasis d i t +
        (∑ m : κ, bernCoeff d r_lo r_hi (cm m) i * μ m) * bernBasis d i t =
      (bernCoeff d r_lo r_hi c0 i + ∑ m : κ, bernCoeff d r_lo r_hi (cm m) i * μ m) *
        bernBasis d i t := fun i => by ring
  simp_rw [hcombine]
  calc ∑ i : Fin (d + 1),
          (bernCoeff d r_lo r_hi c0 i + ∑ m : κ, bernCoeff d r_lo r_hi (cm m) i * μ m) *
            bernBasis d i t
      ≤ ∑ i : Fin (d + 1), M * bernBasis d i t := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (bernBasis_nonneg d i ht0 ht1)
        have hstep : ∑ m : κ, bernCoeff d r_lo r_hi (cm m) i * μ m ≤
            ∑ m : κ, max (bernCoeff d r_lo r_hi (cm m) i * L m)
                         (bernCoeff d r_lo r_hi (cm m) i * U m) :=
          Finset.sum_le_sum fun m _ => mul_le_max_endpoints (hμ m).1 (hμ m).2
        linarith [hbern i]
    _ = M * ∑ i : Fin (d + 1), bernBasis d i t := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [sum_bernBasis_eq_one, mul_one]

/-- Pure-rational specialization of `evalPoly_moment_linear_le_bern` at degree `d`
(for `decide +kernel` certificates matching `exact_coupled.unib` / `exact_advanced.anchor_expectation`). -/
theorem evalPoly_moment_linear_le_bernQ {d : ℕ} {κ : Type*} [Fintype κ]
    {r_lo r_hi M : ℚ} {r : ℝ} (hrlo : (r_lo : ℝ) ≤ r) (hrhi : r ≤ (r_hi : ℝ))
    (c0 : Fin (d + 1) → ℚ) (cm : κ → Fin (d + 1) → ℚ)
    (μ : κ → ℝ) (L U : κ → ℚ) (hμ : ∀ m, (L m : ℝ) ≤ μ m ∧ μ m ≤ (U m : ℝ))
    (hbernQ : ∀ i : Fin (d + 1),
      bernCoeffQ d r_lo r_hi c0 i +
        ∑ m : κ, max (bernCoeffQ d r_lo r_hi (cm m) i * L m)
                     (bernCoeffQ d r_lo r_hi (cm m) i * U m) ≤ M) :
    evalPoly (fun k => (c0 k : ℝ)) r +
      ∑ m : κ, evalPoly (fun k => (cm m k : ℝ)) r * μ m ≤ (M : ℝ) := by
  refine evalPoly_moment_linear_le_bern hrlo hrhi
    (fun k => (c0 k : ℝ)) (fun m k => (cm m k : ℝ)) μ (fun m => (L m : ℝ)) (fun m => (U m : ℝ))
    hμ ?_
  intro i
  have hcast : ((bernCoeffQ d r_lo r_hi c0 i +
      ∑ m : κ, max (bernCoeffQ d r_lo r_hi (cm m) i * L m)
                   (bernCoeffQ d r_lo r_hi (cm m) i * U m) : ℚ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hbernQ i
  simpa [bernCoeffQ_cast, Rat.cast_max] using hcast

/-! ## Part 4: The Twelve Source & Noise Moments (Section 3.3) -/

/-- The 12 source and noise moments appearing in the symbolic `U_{r_0} - U_r` expansion
(`exact_coupled.py`, `exact_full.py`, `exact_advanced.py`). -/
inductive SourceMoment : Type
  | one | beta | v | b2 | db | ca | y4 | y6 | dy2 | dy4 | cy5 | cy3
  deriving DecidableEq, Repr

instance : Fintype SourceMoment where
  elems := {.one, .beta, .v, .b2, .db, .ca, .y4, .y6, .dy2, .dy4, .cy5, .cy3}
  complete := by intro m; cases m <;> simp

namespace SourceMoment

/-- Expectation value of each of the 12 source/noise moments for a `SectionLaw` at correlation `r`. -/
noncomputable def eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (r : ℝ) : SourceMoment → ℝ
  | .one  => 1
  | .beta => S.β
  | .v    => S.v
  | .b2   => E (fun z => S.b r z ^ 2)
  | .db   => E (fun z => S.d z * S.b r z)
  | .ca   => E (fun z => S.c z * S.a r z)
  | .y4   => E (fun z => S.Y z ^ 4)
  | .y6   => E (fun z => S.Y z ^ 6)
  | .dy2  => E (fun z => S.d z * S.Y z ^ 2)
  | .dy4  => E (fun z => S.d z * S.Y z ^ 4)
  | .cy5  => E (fun z => S.c z * S.Y z ^ 5)
  | .cy3  => E (fun z => S.c z * S.Y z ^ 3)

/-- Exact outward moment lower bounds on `[r_lo, r_hi] × [B_lo, B_hi] × [V_lo, V_hi]`
given outward square-root upper bounds `cap3 ≥ √(3 V_hi³)`, `err3 ≥ √(6 e_t V_hi³)`,
`cap5 ≥ √(45 V_hi⁵)`. -/
def loBound (r_lo B_lo B_hi V_lo V_hi cap3 err3 cap5 : ℝ) : SourceMoment → ℝ
  | .one  => 1
  | .beta => B_lo
  | .v    => V_lo
  | .b2   => B_lo ^ 2
  | .db   => B_lo ^ 2
  | .ca   => r_lo * V_lo
  | .y4   => max (V_lo ^ 2) (3 * V_lo ^ 2 - 2 * B_hi ^ 2 * V_hi)
  | .y6   => max (V_lo ^ 3) (15 * V_lo ^ 3 - 30 * B_hi ^ 2 * V_hi ^ 2)
  | .dy2  => 0
  | .dy4  => 0
  | .cy5  => -cap5
  | .cy3  => max (-cap3) (max (V_lo ^ 2) (3 * V_lo ^ 2 - 2 * B_hi ^ 2 * V_hi) - err3)

/-- Exact outward moment upper bounds on `[r_lo, r_hi] × [B_lo, B_hi] × [V_lo, V_hi]`
given outward square-root upper bounds `cap3 ≥ √(3 V_hi³)`, `err3 ≥ √(6 e_t V_hi³)`,
`d2cap ≥ V_hi min(1, √(3 B_hi))`, `d4cap ≥ V_hi² min(3, √(105 B_hi))`, `cap5 ≥ √(45 V_hi⁵)`. -/
def hiBound (r_hi B_lo B_hi V_hi cap3 err3 d2cap d4cap cap5 : ℝ) : SourceMoment → ℝ
  | .one  => 1
  | .beta => B_hi
  | .v    => V_hi
  | .b2   => B_hi ^ 2 + r_hi ^ 2 * B_hi * (1 - B_hi)
  | .db   => B_hi ^ 2 + r_hi * B_hi * (1 - B_hi)
  | .ca   => let vt := min V_hi (1 - B_lo); r_hi * vt + r_hi ^ 2 * (1 - B_lo - vt)
  | .y4   => 3 * V_hi ^ 2
  | .y6   => 15 * V_hi ^ 3
  | .dy2  => d2cap
  | .dy4  => d4cap
  | .cy5  => cap5
  | .cy3  => min cap3 (3 * V_hi ^ 2 + err3)

/-- All 12 source/noise moments lie in `[loBound, hiBound]` (from `Rows.source_moment_enclosures`). -/
theorem mem_enclosure {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι)
    {r r_lo r_hi B_lo B_hi V_lo V_hi cap3 err3 d2cap d4cap cap5 : ℝ}
    (hr0 : 0 ≤ r_lo) (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi) (hr1 : r_hi ≤ 1)
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi)
    (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hcap3 : Real.sqrt (3 * V_hi ^ 3) ≤ cap3)
    (herr3 : Real.sqrt (6 * max 0 (1 - B_lo - V_lo) * V_hi ^ 3) ≤ err3)
    (hd2cap : V_hi * min 1 (Real.sqrt (3 * B_hi)) ≤ d2cap)
    (hd4cap : V_hi ^ 2 * min 3 (Real.sqrt (105 * B_hi)) ≤ d4cap)
    (hcap5 : Real.sqrt (45 * V_hi ^ 5) ≤ cap5) :
    ∀ m : SourceMoment,
      loBound r_lo B_lo B_hi V_lo V_hi cap3 err3 cap5 m ≤ eval S r m ∧
      eval S r m ≤ hiBound r_hi B_lo B_hi V_hi cap3 err3 d2cap d4cap cap5 m := by
  have henc := source_moment_enclosures S hr0 hrlo hrhi hr1 hB0 hBlo hBhi hV0 hVlo hVhi
  rcases henc with ⟨_, hβ, hv, hb2, hdb, hca, hy4, hy6, hdy2, hdy4, hcy5, hcy3⟩
  intro m
  cases m with
  | one  => exact ⟨le_rfl, le_rfl⟩
  | beta => exact hβ
  | v    => exact hv
  | b2   => exact hb2
  | db   => exact hdb
  | ca   => exact hca
  | y4   => exact hy4
  | y6   => exact hy6
  | dy2  => exact ⟨hdy2.1, le_trans hdy2.2 hd2cap⟩
  | dy4  => exact ⟨hdy4.1, le_trans hdy4.2 hd4cap⟩
  | cy5  =>
    have h := abs_le.mp (le_trans hcy5 hcap5)
    exact ⟨h.1, h.2⟩
  | cy3  =>
    constructor
    · exact max_le (le_trans (by linarith) (le_trans (le_max_left _ _) hcy3.1))
        (le_trans (by linarith) (le_trans (le_max_right _ _) hcy3.1))
    · exact le_min (le_trans hcy3.2 (le_trans (min_le_left _ _) hcap3))
        (le_trans hcy3.2 (le_trans (min_le_right _ _) (by linarith)))

end SourceMoment

/-! ## Part 5: Exact `U_{r_0} - U_r` Identities for Every `r`-Dependent Base97 Row -/

section RowDiffs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι)

/-- Equality `h₃` difference (`r₀` minus `r`): `(r - r₀) E[Y²]`. -/
theorem diff_eq_h3 (r r₀ : ℝ) :
    E (fun z => (S.a r z * S.Y z - r₀ * S.Y z ^ 2) - (S.a r z * S.Y z - r * S.Y z ^ 2)) =
      (r - r₀) * S.v := by
  have h : (fun z => (S.a r z * S.Y z - r₀ * S.Y z ^ 2) - (S.a r z * S.Y z - r * S.Y z ^ 2)) =
      fun z => (r - r₀) * S.Y z ^ 2 := funext fun z => by ring
  rw [h, E_smul, S.E_Y_sq]

/-- Equality `h₄` difference (`r₀` minus `r`):
`((r³ - r₀³) / 3) E[c Y³] + ((r(1 - r²) - r₀(1 - r₀²)) / 3) E[Y⁴]`. -/
theorem diff_eq_h4 (r r₀ : ℝ) :
    E (fun z => ((S.a r z - r₀ ^ 3 * S.c z) * S.Y z ^ 3 - r₀ * (1 - r₀ ^ 2) * S.Y z ^ 4) / 3 -
                ((S.a r z - r ^ 3 * S.c z) * S.Y z ^ 3 - r * (1 - r ^ 2) * S.Y z ^ 4) / 3) =
      ((r ^ 3 - r₀ ^ 3) / 3) * E (fun z => S.c z * S.Y z ^ 3) +
      ((r * (1 - r ^ 2) - r₀ * (1 - r₀ ^ 2)) / 3) * E (fun z => S.Y z ^ 4) := by
  have h : (fun z => ((S.a r z - r₀ ^ 3 * S.c z) * S.Y z ^ 3 - r₀ * (1 - r₀ ^ 2) * S.Y z ^ 4) / 3 -
                ((S.a r z - r ^ 3 * S.c z) * S.Y z ^ 3 - r * (1 - r ^ 2) * S.Y z ^ 4) / 3) =
      fun z => ((r ^ 3 - r₀ ^ 3) / 3) * (S.c z * S.Y z ^ 3) +
        ((r * (1 - r ^ 2) - r₀ * (1 - r₀ ^ 2)) / 3) * S.Y z ^ 4 := funext fun z => by ring
  rw [h, E_add, E_smul, E_smul]

/-- Rows 7–10 (McCormick, sign `σ = ±1`, corner `(B0, V0)`) difference (`r₀` minus `r`). -/
theorem diff_row7_10 (r r₀ σ B0 V0 : ℝ) :
    E (fun z => σ * (-(S.b r z - r₀ ^ 2 * S.d z) * S.Y z ^ 2 +
                      (1 - r₀ ^ 2) * (B0 * S.Y z ^ 2 + V0 * S.d z)) -
                σ * (-(S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2 +
                      (1 - r ^ 2) * (B0 * S.Y z ^ 2 + V0 * S.d z))) =
      (-(σ * (r ^ 2 - r₀ ^ 2))) * E (fun z => S.d z * S.Y z ^ 2) +
      (σ * B0 * (r ^ 2 - r₀ ^ 2)) * S.v +
      (σ * V0 * (r ^ 2 - r₀ ^ 2)) * S.β := by
  have h : (fun z => σ * (-(S.b r z - r₀ ^ 2 * S.d z) * S.Y z ^ 2 +
                      (1 - r₀ ^ 2) * (B0 * S.Y z ^ 2 + V0 * S.d z)) -
                σ * (-(S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2 +
                      (1 - r ^ 2) * (B0 * S.Y z ^ 2 + V0 * S.d z))) =
      fun z => (-(σ * (r ^ 2 - r₀ ^ 2))) * (S.d z * S.Y z ^ 2) +
        (σ * B0 * (r ^ 2 - r₀ ^ 2)) * S.Y z ^ 2 + (σ * V0 * (r ^ 2 - r₀ ^ 2)) * S.d z :=
    funext fun z => by ring
  rw [h, E_add, E_add, E_smul, E_smul, E_smul, S.E_Y_sq]; rfl

/-- Row 11 (`a² - r²(1 - r²) Y² + r⁴ d`) difference (`r₀` minus `r`). -/
theorem diff_row11 (r r₀ : ℝ) :
    E (fun z => (S.a r z ^ 2 - r₀ ^ 2 * (1 - r₀ ^ 2) * S.Y z ^ 2 + r₀ ^ 4 * S.d z) -
                (S.a r z ^ 2 - r ^ 2 * (1 - r ^ 2) * S.Y z ^ 2 + r ^ 4 * S.d z)) =
      (r ^ 2 * (1 - r ^ 2) - r₀ ^ 2 * (1 - r₀ ^ 2)) * S.v - (r ^ 4 - r₀ ^ 4) * S.β := by
  have h : (fun z => (S.a r z ^ 2 - r₀ ^ 2 * (1 - r₀ ^ 2) * S.Y z ^ 2 + r₀ ^ 4 * S.d z) -
                (S.a r z ^ 2 - r ^ 2 * (1 - r ^ 2) * S.Y z ^ 2 + r ^ 4 * S.d z)) =
      fun z => (r ^ 2 * (1 - r ^ 2) - r₀ ^ 2 * (1 - r₀ ^ 2)) * S.Y z ^ 2 -
        (r ^ 4 - r₀ ^ 4) * S.d z := funext fun z => by ring
  rw [h, E_sub, E_smul, E_smul, S.E_Y_sq]; rfl

/-- Row 12 (`a² - r² c a - r²(1 - r) Y²`) difference (`r₀` minus `r`). -/
theorem diff_row12 (r r₀ : ℝ) :
    E (fun z => (S.a r z ^ 2 - r₀ ^ 2 * (S.c z * S.a r z) - r₀ ^ 2 * (1 - r₀) * S.Y z ^ 2) -
                (S.a r z ^ 2 - r ^ 2 * (S.c z * S.a r z) - r ^ 2 * (1 - r) * S.Y z ^ 2)) =
      (r ^ 2 - r₀ ^ 2) * E (fun z => S.c z * S.a r z) +
      (r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀)) * S.v := by
  have h : (fun z => (S.a r z ^ 2 - r₀ ^ 2 * (S.c z * S.a r z) - r₀ ^ 2 * (1 - r₀) * S.Y z ^ 2) -
                (S.a r z ^ 2 - r ^ 2 * (S.c z * S.a r z) - r ^ 2 * (1 - r) * S.Y z ^ 2)) =
      fun z => (r ^ 2 - r₀ ^ 2) * (S.c z * S.a r z) +
        (r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀)) * S.Y z ^ 2 := funext fun z => by ring
  rw [h, E_add, E_smul, E_smul, S.E_Y_sq]

/-- Row 13 (`b² - r d b - (1 - r) C_B(d)`) difference (`r₀` minus `r`). -/
theorem diff_row13 (r r₀ B_lo B_hi : ℝ) :
    E (fun z => (S.b r z ^ 2 - r₀ * (S.d z * S.b r z) - (1 - r₀) * CB B_lo B_hi (S.d z)) -
                (S.b r z ^ 2 - r * (S.d z * S.b r z) - (1 - r) * CB B_lo B_hi (S.d z))) =
      (r - r₀) * E (fun z => S.d z * S.b r z) -
      (B_lo + B_hi) * (r - r₀) * S.β + B_lo * B_hi * (r - r₀) := by
  have h : (fun z => (S.b r z ^ 2 - r₀ * (S.d z * S.b r z) - (1 - r₀) * CB B_lo B_hi (S.d z)) -
                (S.b r z ^ 2 - r * (S.d z * S.b r z) - (1 - r) * CB B_lo B_hi (S.d z))) =
      fun z => (r - r₀) * (S.d z * S.b r z) - ((B_lo + B_hi) * (r - r₀)) * S.d z +
        B_lo * B_hi * (r - r₀) := funext fun z => by unfold CB; ring
  rw [h, E_add, E_sub, E_smul, E_smul, E_const]; rfl

/-- Row 14 (`(1/4)((1 - b)² + a² - r((1 - d)(1 - b) + c a) - (1 - r)(1 - 2 d + C_B(d)))`)
difference (`r₀` minus `r`), using `E[b - d] = 0`. -/
theorem diff_row14 (r r₀ B_lo B_hi : ℝ) :
    (1 / 4 : ℝ) * E (fun z =>
      ((1 - S.b r z) ^ 2 + S.a r z ^ 2 -
        r₀ * ((1 - S.d z) * (1 - S.b r z) + S.c z * S.a r z) -
        (1 - r₀) * (1 - 2 * S.d z + CB B_lo B_hi (S.d z))) -
      ((1 - S.b r z) ^ 2 + S.a r z ^ 2 -
        r * ((1 - S.d z) * (1 - S.b r z) + S.c z * S.a r z) -
        (1 - r) * (1 - 2 * S.d z + CB B_lo B_hi (S.d z)))) =
      ((r - r₀) / 4) * E (fun z => S.d z * S.b r z) +
      ((r - r₀) / 4) * E (fun z => S.c z * S.a r z) -
      ((B_lo + B_hi) * (r - r₀) / 4) * S.β + (B_lo * B_hi * (r - r₀) / 4) := by
  have h : (fun z =>
      ((1 - S.b r z) ^ 2 + S.a r z ^ 2 -
        r₀ * ((1 - S.d z) * (1 - S.b r z) + S.c z * S.a r z) -
        (1 - r₀) * (1 - 2 * S.d z + CB B_lo B_hi (S.d z))) -
      ((1 - S.b r z) ^ 2 + S.a r z ^ 2 -
        r * ((1 - S.d z) * (1 - S.b r z) + S.c z * S.a r z) -
        (1 - r) * (1 - 2 * S.d z + CB B_lo B_hi (S.d z)))) =
      fun z => (r - r₀) * (S.d z * S.b r z) + (r - r₀) * (S.c z * S.a r z) -
        ((B_lo + B_hi) * (r - r₀)) * S.d z + B_lo * B_hi * (r - r₀) -
        (r - r₀) * (S.b r z - S.d z) := funext fun z => by unfold CB; ring
  rw [h, E_sub, E_add, E_sub, E_add, E_smul, E_smul, E_smul, E_const, E_smul, S.eq_h1 r]
  unfold SectionLaw.β; ring

/-- Row 15 (`a² + r² b² - r²(c a + r d b) - r²(1 - r)(C_B(d) + Y²)`) difference (`r₀` minus `r`). -/
theorem diff_row15 (r r₀ B_lo B_hi : ℝ) :
    E (fun z =>
      (S.a r z ^ 2 + r₀ ^ 2 * S.b r z ^ 2 - r₀ ^ 2 * (S.c z * S.a r z + r₀ * (S.d z * S.b r z)) -
        r₀ ^ 2 * (1 - r₀) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2)) -
      (S.a r z ^ 2 + r ^ 2 * S.b r z ^ 2 - r ^ 2 * (S.c z * S.a r z + r * (S.d z * S.b r z)) -
        r ^ 2 * (1 - r) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2))) =
      (-(r ^ 2 - r₀ ^ 2)) * E (fun z => S.b r z ^ 2) +
      (r ^ 2 - r₀ ^ 2) * E (fun z => S.c z * S.a r z) +
      (r ^ 3 - r₀ ^ 3) * E (fun z => S.d z * S.b r z) +
      (r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀)) * S.v +
      ((B_lo + B_hi) * (r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀))) * S.β -
      B_lo * B_hi * (r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀)) := by
  have h : (fun z =>
      (S.a r z ^ 2 + r₀ ^ 2 * S.b r z ^ 2 - r₀ ^ 2 * (S.c z * S.a r z + r₀ * (S.d z * S.b r z)) -
        r₀ ^ 2 * (1 - r₀) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2)) -
      (S.a r z ^ 2 + r ^ 2 * S.b r z ^ 2 - r ^ 2 * (S.c z * S.a r z + r * (S.d z * S.b r z)) -
        r ^ 2 * (1 - r) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2))) =
      fun z => (-(r ^ 2 - r₀ ^ 2)) * S.b r z ^ 2 + (r ^ 2 - r₀ ^ 2) * (S.c z * S.a r z) +
        (r ^ 3 - r₀ ^ 3) * (S.d z * S.b r z) +
        (r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀)) * S.Y z ^ 2 +
        ((B_lo + B_hi) * (r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀))) * S.d z -
        B_lo * B_hi * (r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀)) := funext fun z => by unfold CB; ring
  rw [h, E_sub, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul, E_smul, E_const, S.E_Y_sq]
  rfl

/-- Row 16 (`a² + r² b² - r²(1 - r²)(C_B(d) + Y²)`) difference (`r₀` minus `r`). -/
theorem diff_row16 (r r₀ B_lo B_hi : ℝ) :
    E (fun z =>
      (S.a r z ^ 2 + r₀ ^ 2 * S.b r z ^ 2 -
        r₀ ^ 2 * (1 - r₀ ^ 2) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2)) -
      (S.a r z ^ 2 + r ^ 2 * S.b r z ^ 2 -
        r ^ 2 * (1 - r ^ 2) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2))) =
      (-(r ^ 2 - r₀ ^ 2)) * E (fun z => S.b r z ^ 2) +
      (r ^ 2 * (1 - r ^ 2) - r₀ ^ 2 * (1 - r₀ ^ 2)) * S.v +
      ((B_lo + B_hi) * (r ^ 2 * (1 - r ^ 2) - r₀ ^ 2 * (1 - r₀ ^ 2))) * S.β -
      B_lo * B_hi * (r ^ 2 * (1 - r ^ 2) - r₀ ^ 2 * (1 - r₀ ^ 2)) := by
  have h : (fun z =>
      (S.a r z ^ 2 + r₀ ^ 2 * S.b r z ^ 2 -
        r₀ ^ 2 * (1 - r₀ ^ 2) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2)) -
      (S.a r z ^ 2 + r ^ 2 * S.b r z ^ 2 -
        r ^ 2 * (1 - r ^ 2) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2))) =
      fun z => (-(r ^ 2 - r₀ ^ 2)) * S.b r z ^ 2 +
        (r ^ 2 * (1 - r ^ 2) - r₀ ^ 2 * (1 - r₀ ^ 2)) * S.Y z ^ 2 +
        ((B_lo + B_hi) * (r ^ 2 * (1 - r ^ 2) - r₀ ^ 2 * (1 - r₀ ^ 2))) * S.d z -
        B_lo * B_hi * (r ^ 2 * (1 - r ^ 2) - r₀ ^ 2 * (1 - r₀ ^ 2)) := funext fun z => by
    unfold CB; ring
  rw [h, E_sub, E_add, E_add, E_smul, E_smul, E_smul, E_const, S.E_Y_sq]; rfl

/-- Rows 26–33 (coupled `(d, Y²)` spectral rows) difference (`r₀` minus `r`, degree 4 in `r`). -/
theorem diff_row26_33 (r r₀ B_lo B_hi V_lo V_hi z0 B0 V0 : ℝ) :
    let Vm := (V_lo + V_hi) / 2
    let rowAt : ℝ → (ι → Bool) → ℝ := fun t x =>
      S.b r x ^ 2 - t * (S.d x * S.b r x) - (1 - t) * CB B_lo B_hi (S.d x) -
      t ^ 3 * (1 - t) * (2 * z0 * (S.d x * S.Y x ^ 2 - B0 * S.Y x ^ 2 - V0 * S.d x + B0 * V0) +
        z0 ^ 2 * (S.Y x ^ 4 - 2 * Vm * S.Y x ^ 2 + Vm ^ 2))
    let δ2 := r ^ 3 * (1 - r) - r₀ ^ 3 * (1 - r₀)
    E (fun x => rowAt r₀ x - rowAt r x) =
      (r - r₀) * E (fun x => S.d x * S.b r x) +
      (2 * z0 * δ2) * E (fun x => S.d x * S.Y x ^ 2) +
      (z0 ^ 2 * δ2) * E (fun x => S.Y x ^ 4) -
      ((2 * z0 * B0 + 2 * z0 ^ 2 * Vm) * δ2) * S.v +
      (-(B_lo + B_hi) * (r - r₀) - 2 * z0 * V0 * δ2) * S.β +
      (B_lo * B_hi * (r - r₀) + (2 * z0 * B0 * V0 + z0 ^ 2 * Vm ^ 2) * δ2) := by
  intro Vm rowAt δ2
  have h : (fun x => rowAt r₀ x - rowAt r x) =
      fun x => (r - r₀) * (S.d x * S.b r x) + (2 * z0 * δ2) * (S.d x * S.Y x ^ 2) +
        (z0 ^ 2 * δ2) * S.Y x ^ 4 - ((2 * z0 * B0 + 2 * z0 ^ 2 * Vm) * δ2) * S.Y x ^ 2 +
        (-(B_lo + B_hi) * (r - r₀) - 2 * z0 * V0 * δ2) * S.d x +
        (B_lo * B_hi * (r - r₀) + (2 * z0 * B0 * V0 + z0 ^ 2 * Vm ^ 2) * δ2) := by
    funext x; dsimp only [rowAt, δ2]; unfold CB; ring
  rw [h, E_add, E_add, E_sub, E_add, E_add, E_smul, E_smul, E_smul, E_smul, E_smul, E_const, S.E_Y_sq]
  rfl

/-- Rows 34–37 (coupled `(c, Y³)` spectral rows) difference (`r₀` minus `r`, degree 6 in `r`). -/
theorem diff_row34_37 (r r₀ V_lo V_hi z0 : ℝ) :
    let ss := secSlope V_lo V_hi 3
    let ii := secInt V_lo V_hi 3
    let V3up : (ι → Bool) → ℝ := fun x =>
      (3 / 4 : ℝ) * (S.Y x ^ 6 - 3 * V_lo * S.Y x ^ 4 + 2 * ss * S.Y x ^ 2 + 2 * ii)
    let rowAt : ℝ → (ι → Bool) → ℝ := fun t x =>
      S.a r x ^ 2 - t ^ 2 * (S.c x * S.a r x) - t ^ 2 * (1 - t) * S.Y x ^ 2 -
      t ^ 5 * (1 - t) * (2 * z0 * (S.c x * S.Y x ^ 3 - S.Y x ^ 4) + z0 ^ 2 * V3up x)
    let δ3 := r ^ 5 * (1 - r) - r₀ ^ 5 * (1 - r₀)
    E (fun x => rowAt r₀ x - rowAt r x) =
      (r ^ 2 - r₀ ^ 2) * E (fun x => S.c x * S.a r x) +
      ((r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀)) + (3 / 2 : ℝ) * z0 ^ 2 * ss * δ3) * S.v +
      (2 * z0 * δ3) * E (fun x => S.c x * S.Y x ^ 3) -
      ((2 * z0 + (9 / 4 : ℝ) * z0 ^ 2 * V_lo) * δ3) * E (fun x => S.Y x ^ 4) +
      ((3 / 4 : ℝ) * z0 ^ 2 * δ3) * E (fun x => S.Y x ^ 6) +
      (3 / 2 : ℝ) * z0 ^ 2 * ii * δ3 := by
  intro ss ii V3up rowAt δ3
  have h : (fun x => rowAt r₀ x - rowAt r x) =
      fun x => (r ^ 2 - r₀ ^ 2) * (S.c x * S.a r x) +
        ((r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀)) + (3 / 2 : ℝ) * z0 ^ 2 * ss * δ3) * S.Y x ^ 2 +
        (2 * z0 * δ3) * (S.c x * S.Y x ^ 3) -
        ((2 * z0 + (9 / 4 : ℝ) * z0 ^ 2 * V_lo) * δ3) * S.Y x ^ 4 +
        ((3 / 4 : ℝ) * z0 ^ 2 * δ3) * S.Y x ^ 6 +
        (3 / 2 : ℝ) * z0 ^ 2 * ii * δ3 := by
    funext x; dsimp only [rowAt, V3up, δ3]; ring
  rw [h, E_add, E_add, E_sub, E_add, E_add, E_smul, E_smul, E_smul, E_smul, E_smul, E_const, S.E_Y_sq]

/-- Rows 50–51 (degree-5 conditional regression `q_a`) difference (`r₀` minus `r`, degree 5 in `r`). -/
theorem diff_row50_51 (r r₀ V_lo V_hi : ℝ) :
    let Vm := (V_lo + V_hi) / 2
    let qaAt : ℝ → (ι → Bool) → ℝ := fun t x =>
      (S.a r x - t ^ 5 * S.c x) * S.Y x ^ 5 -
      10 * (t ^ 3 * (1 - t ^ 2)) * Vm * S.c x * S.Y x ^ 3 +
      (5 / 2 : ℝ) * (t ^ 3 * (1 - t ^ 2)) * Vm * S.Y x ^ 4 -
      (1 / 2 : ℝ) * t * (1 - t ^ 2) * (2 - 3 * t ^ 2) * S.Y x ^ 6
    let dk := r ^ 3 * (1 - r ^ 2) - r₀ ^ 3 * (1 - r₀ ^ 2)
    let dq6 := r * (1 - r ^ 2) * (2 - 3 * r ^ 2) - r₀ * (1 - r₀ ^ 2) * (2 - 3 * r₀ ^ 2)
    (1 / 15 : ℝ) * E (fun x =>
      (qaAt r₀ x - 15 * (r₀ ^ 3 * (1 - r₀ ^ 2)) * secSlope V_lo V_hi 3 * S.Y x ^ 2) -
      (qaAt r x - 15 * (r ^ 3 * (1 - r ^ 2)) * secSlope V_lo V_hi 3 * S.Y x ^ 2)) =
      ((r ^ 5 - r₀ ^ 5) / 15) * E (fun x => S.c x * S.Y x ^ 5) +
      ((2 / 3 : ℝ) * Vm * dk) * E (fun x => S.c x * S.Y x ^ 3) -
      ((1 / 6 : ℝ) * Vm * dk) * E (fun x => S.Y x ^ 4) +
      (dq6 / 30) * E (fun x => S.Y x ^ 6) +
      (secSlope V_lo V_hi 3 * dk) * S.v ∧
    (1 / 15 : ℝ) * E (fun x =>
      (-qaAt r₀ x + 45 * (r₀ ^ 3 * (1 - r₀ ^ 2)) * Vm ^ 2 * S.Y x ^ 2) -
      (-qaAt r x + 45 * (r ^ 3 * (1 - r ^ 2)) * Vm ^ 2 * S.Y x ^ 2)) =
      (-((r ^ 5 - r₀ ^ 5) / 15)) * E (fun x => S.c x * S.Y x ^ 5) -
      ((2 / 3 : ℝ) * Vm * dk) * E (fun x => S.c x * S.Y x ^ 3) +
      ((1 / 6 : ℝ) * Vm * dk) * E (fun x => S.Y x ^ 4) -
      (dq6 / 30) * E (fun x => S.Y x ^ 6) -
      (3 * Vm ^ 2 * dk) * S.v := by
  intro Vm qaAt dk dq6
  constructor
  · have h : (fun x =>
        (qaAt r₀ x - 15 * (r₀ ^ 3 * (1 - r₀ ^ 2)) * secSlope V_lo V_hi 3 * S.Y x ^ 2) -
        (qaAt r x - 15 * (r ^ 3 * (1 - r ^ 2)) * secSlope V_lo V_hi 3 * S.Y x ^ 2)) =
        fun x => (r ^ 5 - r₀ ^ 5) * (S.c x * S.Y x ^ 5) +
          (10 * Vm * dk) * (S.c x * S.Y x ^ 3) -
          ((5 / 2 : ℝ) * Vm * dk) * S.Y x ^ 4 +
          ((1 / 2 : ℝ) * dq6) * S.Y x ^ 6 +
          (15 * secSlope V_lo V_hi 3 * dk) * S.Y x ^ 2 := by
      funext x; dsimp only [qaAt, dk, dq6]; ring
    rw [h, E_add, E_add, E_sub, E_add, E_smul, E_smul, E_smul, E_smul, E_smul, S.E_Y_sq]; ring
  · have h : (fun x =>
        (-qaAt r₀ x + 45 * (r₀ ^ 3 * (1 - r₀ ^ 2)) * Vm ^ 2 * S.Y x ^ 2) -
        (-qaAt r x + 45 * (r ^ 3 * (1 - r ^ 2)) * Vm ^ 2 * S.Y x ^ 2)) =
        fun x => (-(r ^ 5 - r₀ ^ 5)) * (S.c x * S.Y x ^ 5) -
          (10 * Vm * dk) * (S.c x * S.Y x ^ 3) +
          ((5 / 2 : ℝ) * Vm * dk) * S.Y x ^ 4 -
          ((1 / 2 : ℝ) * dq6) * S.Y x ^ 6 -
          (45 * Vm ^ 2 * dk) * S.Y x ^ 2 := by
      funext x; dsimp only [qaAt, dk, dq6]; ring
    rw [h, E_sub, E_sub, E_add, E_sub, E_smul, E_smul, E_smul, E_smul, E_smul, S.E_Y_sq]; ring

/-- Rows 52–53 (degree-4 conditional regression `q_b`) difference (`r₀` minus `r`, degree 4 in `r`). -/
theorem diff_row52_53 (r r₀ B_lo B_hi V_lo V_hi : ℝ) :
    let Bm := (B_lo + B_hi) / 2
    let Vm := (V_lo + V_hi) / 2
    let qbAt : ℝ → (ι → Bool) → ℝ := fun t x =>
      (S.b r x - t ^ 4 * S.d x) * S.Y x ^ 4 -
      6 * (t ^ 2 * (1 - t ^ 2)) * Vm * S.d x * S.Y x ^ 2 -
      Bm * ((1 - t ^ 2) * (1 - 3 * t ^ 2)) * S.Y x ^ 4
    let dk2 := r ^ 2 * (1 - r ^ 2) - r₀ ^ 2 * (1 - r₀ ^ 2)
    let dhs := (1 - r ^ 2) * (1 - 3 * r ^ 2) - (1 - r₀ ^ 2) * (1 - 3 * r₀ ^ 2)
    (1 / 3 : ℝ) * E (fun x =>
      (qbAt r₀ x - 6 * (r₀ ^ 2 * (1 - r₀ ^ 2)) * B_hi * secSlope V_lo V_hi 2 * S.Y x ^ 2) -
      (qbAt r x - 6 * (r ^ 2 * (1 - r ^ 2)) * B_hi * secSlope V_lo V_hi 2 * S.Y x ^ 2)) =
      ((r ^ 4 - r₀ ^ 4) / 3) * E (fun x => S.d x * S.Y x ^ 4) +
      (2 * Vm * dk2) * E (fun x => S.d x * S.Y x ^ 2) +
      (Bm * dhs / 3) * E (fun x => S.Y x ^ 4) +
      (2 * B_hi * secSlope V_lo V_hi 2 * dk2) * S.v ∧
    (1 / 3 : ℝ) * E (fun x =>
      (-qbAt r₀ x + 12 * (r₀ ^ 2 * (1 - r₀ ^ 2)) * B_lo * Vm * S.Y x ^ 2) -
      (-qbAt r x + 12 * (r ^ 2 * (1 - r ^ 2)) * B_lo * Vm * S.Y x ^ 2)) =
      (-((r ^ 4 - r₀ ^ 4) / 3)) * E (fun x => S.d x * S.Y x ^ 4) -
      (2 * Vm * dk2) * E (fun x => S.d x * S.Y x ^ 2) -
      (Bm * dhs / 3) * E (fun x => S.Y x ^ 4) -
      (4 * B_lo * Vm * dk2) * S.v := by
  intro Bm Vm qbAt dk2 dhs
  constructor
  · have h : (fun x =>
        (qbAt r₀ x - 6 * (r₀ ^ 2 * (1 - r₀ ^ 2)) * B_hi * secSlope V_lo V_hi 2 * S.Y x ^ 2) -
        (qbAt r x - 6 * (r ^ 2 * (1 - r ^ 2)) * B_hi * secSlope V_lo V_hi 2 * S.Y x ^ 2)) =
        fun x => (r ^ 4 - r₀ ^ 4) * (S.d x * S.Y x ^ 4) +
          (6 * Vm * dk2) * (S.d x * S.Y x ^ 2) +
          (Bm * dhs) * S.Y x ^ 4 +
          (6 * B_hi * secSlope V_lo V_hi 2 * dk2) * S.Y x ^ 2 := by
      funext x; dsimp only [qbAt, dk2, dhs]; ring
    rw [h, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul, S.E_Y_sq]; ring
  · have h : (fun x =>
        (-qbAt r₀ x + 12 * (r₀ ^ 2 * (1 - r₀ ^ 2)) * B_lo * Vm * S.Y x ^ 2) -
        (-qbAt r x + 12 * (r ^ 2 * (1 - r ^ 2)) * B_lo * Vm * S.Y x ^ 2)) =
        fun x => (-(r ^ 4 - r₀ ^ 4)) * (S.d x * S.Y x ^ 4) -
          (6 * Vm * dk2) * (S.d x * S.Y x ^ 2) -
          (Bm * dhs) * S.Y x ^ 4 -
          (12 * B_lo * Vm * dk2) * S.Y x ^ 2 := by
      funext x; dsimp only [qbAt, dk2, dhs]; ring
    rw [h, E_sub, E_sub, E_sub, E_smul, E_smul, E_smul, E_smul, S.E_Y_sq]; ring

/-- Rows 58–66 (combined degree-3 / degree-5 chaos calibrations) difference (`r₀` minus `r`),
carrying the degree-10 factor `k₅(r) = r⁷(1 - r³)` (`exact_advanced.py`). -/
theorem diff_row58_66 (r r₀ B_hi V_lo V_hi cap3 z3 z5 : ℝ) :
    let Vm := (V_lo + V_hi) / 2
    let dv := (V_hi - V_lo) / 2
    let ea := 20 * B_hi ^ 2 * cap3 + dv * (10 * cap3 + (15 / 2 : ℝ) * V_hi ^ 2)
    let ss3 := secSlope V_lo V_hi 3
    let ii3 := secInt V_lo V_hi 3
    let ss5 := secSlope V_lo V_hi 5
    let ii5 := secInt V_lo V_hi 5
    let V3up : (ι → Bool) → ℝ := fun x =>
      (3 / 4 : ℝ) * (S.Y x ^ 6 - 3 * V_lo * S.Y x ^ 4 + 2 * ss3 * S.Y x ^ 2 + 2 * ii3)
    let V5up : (ι → Bool) → ℝ := fun x => 120 * (ss5 * S.Y x ^ 2 + ii5)
    let C5lo : (ι → Bool) → ℝ := fun x =>
      S.c x * S.Y x ^ 5 - 10 * Vm * S.c x * S.Y x ^ 3 + (5 / 2 : ℝ) * Vm * S.Y x ^ 4 +
      (3 / 2 : ℝ) * S.Y x ^ 6 - 15 * (ss3 * S.Y x ^ 2 + ii3) - ea
    let rowAt : ℝ → (ι → Bool) → ℝ := fun t x =>
      (S.a r x ^ 2 - t ^ 2 * (S.c x * S.a r x) - t ^ 2 * (1 - t) * S.Y x ^ 2) -
      t ^ 5 * (1 - t) * (2 * z3 * (S.c x * S.Y x ^ 3 - S.Y x ^ 4) + z3 ^ 2 * V3up x) -
      t ^ 7 * (1 - t ^ 3) * (2 * z5 * C5lo x + z5 ^ 2 * V5up x)
    let δ3 := r ^ 5 * (1 - r) - r₀ ^ 5 * (1 - r₀)
    let δ5 := r ^ 7 * (1 - r ^ 3) - r₀ ^ 7 * (1 - r₀ ^ 3)
    E (fun x => rowAt r₀ x - rowAt r x) =
      (r ^ 2 - r₀ ^ 2) * E (fun x => S.c x * S.a r x) +
      ((r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀)) +
        (3 / 2 : ℝ) * z3 ^ 2 * ss3 * δ3 +
        (-30 * z5 * ss3 + 120 * z5 ^ 2 * ss5) * δ5) * S.v +
      (2 * z3 * δ3 - 20 * z5 * Vm * δ5) * E (fun x => S.c x * S.Y x ^ 3) +
      (2 * z5 * δ5) * E (fun x => S.c x * S.Y x ^ 5) +
      (-(2 * z3 + (9 / 4 : ℝ) * z3 ^ 2 * V_lo) * δ3 + 5 * z5 * Vm * δ5) * E (fun x => S.Y x ^ 4) +
      ((3 / 4 : ℝ) * z3 ^ 2 * δ3 + 3 * z5 * δ5) * E (fun x => S.Y x ^ 6) +
      ((3 / 2 : ℝ) * z3 ^ 2 * ii3 * δ3 + (-30 * z5 * ii3 - 2 * z5 * ea + 120 * z5 ^ 2 * ii5) * δ5) := by
  intro Vm dv ea ss3 ii3 ss5 ii5 V3up V5up C5lo rowAt δ3 δ5
  have h : (fun x => rowAt r₀ x - rowAt r x) =
      fun x => (r ^ 2 - r₀ ^ 2) * (S.c x * S.a r x) +
        ((r ^ 2 * (1 - r) - r₀ ^ 2 * (1 - r₀)) +
          (3 / 2 : ℝ) * z3 ^ 2 * ss3 * δ3 +
          (-30 * z5 * ss3 + 120 * z5 ^ 2 * ss5) * δ5) * S.Y x ^ 2 +
        (2 * z3 * δ3 - 20 * z5 * Vm * δ5) * (S.c x * S.Y x ^ 3) +
        (2 * z5 * δ5) * (S.c x * S.Y x ^ 5) +
        (-(2 * z3 + (9 / 4 : ℝ) * z3 ^ 2 * V_lo) * δ3 + 5 * z5 * Vm * δ5) * S.Y x ^ 4 +
        ((3 / 4 : ℝ) * z3 ^ 2 * δ3 + 3 * z5 * δ5) * S.Y x ^ 6 +
        ((3 / 2 : ℝ) * z3 ^ 2 * ii3 * δ3 +
          (-30 * z5 * ii3 - 2 * z5 * ea + 120 * z5 ^ 2 * ii5) * δ5) := by
    funext x; dsimp only [rowAt, V3up, V5up, C5lo, δ3, δ5]; ring
  rw [h, E_add, E_add, E_add, E_add, E_add, E_add,
    E_smul, E_smul, E_smul, E_smul, E_smul, E_smul, E_const, S.E_Y_sq]

end RowDiffs

/-! ## Part 6: Master Degree-10 Bernstein Upper-Anchor Transfer Theorem (Section 3.3) -/

/-- **Master Section 3.3 Upper-Anchor Transfer Theorem (Degree-10 Bernstein `U_{r_0} - U_r`)**:
For any `SectionLaw ι` in a box `[r_lo, r_hi] × [B_lo, B_hi] × [V_lo, V_hi]` with upper anchor
`r₀ ≥ r_hi` (`0 ≤ r_lo ≤ r ≤ r_hi ≤ r₀` and `r_hi ≤ 1`):
if a dual upper-anchor function `U_r0 : (ι → Bool) → ℝ` satisfies
1. `E[sectionObjF9 (S.a r z) (S.b r z) r₀] ≤ E[U_r0]` (from pointwise positivity at `r₀`),
2. `E[U_r0] - F_9(r) ≤ C_unif + evalPoly c0 r + ∑ m : SourceMoment, evalPoly (cm m) r * m.eval S r`
   (the symbolic degree-10 `U_{r_0} - U_r` expectation correction plus `r`-uniform extra rows `C_unif`), and
3. every degree-10 Bernstein slot `i : Fin 11` on `[r_lo, r_hi]` satisfies
   `C_unif + bernCoeff 10 r_lo r_hi c0 i + ∑ m, max (bernCoeff 10 r_lo r_hi (cm m) i * L m) (bernCoeff 10 r_lo r_hi (cm m) i * U m) ≤ M`,
then `E[sectionObjF9 (S.a r z) (S.b r z) r] - F_9(r) ≤ M` uniformly for all `r ∈ [r_lo, r_hi]`. -/
theorem anchor_expectation_bernstein10 {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι)
    {r r_lo r_hi r₀ B_lo B_hi V_lo V_hi cap3 err3 d2cap d4cap cap5 C_unif M : ℝ}
    (hr0 : 0 ≤ r_lo) (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi) (hrr₀ : r_hi ≤ r₀) (hr1 : r_hi ≤ 1)
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi)
    (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hcap3 : Real.sqrt (3 * V_hi ^ 3) ≤ cap3)
    (herr3 : Real.sqrt (6 * max 0 (1 - B_lo - V_lo) * V_hi ^ 3) ≤ err3)
    (hd2cap : V_hi * min 1 (Real.sqrt (3 * B_hi)) ≤ d2cap)
    (hd4cap : V_hi ^ 2 * min 3 (Real.sqrt (105 * B_hi)) ≤ d4cap)
    (hcap5 : Real.sqrt (45 * V_hi ^ 5) ≤ cap5)
    (U_r0 : (ι → Bool) → ℝ)
    (hdom : E (fun z => sectionObjF9 (S.a r z) (S.b r z) r₀) ≤ E U_r0)
    (c0 : Fin 11 → ℝ) (cm : SourceMoment → Fin 11 → ℝ)
    (hcorr : E U_r0 - YuQ9.Spec.F9 r ≤
      C_unif + (evalPoly c0 r + ∑ m : SourceMoment, evalPoly (cm m) r * m.eval S r))
    (hbern : ∀ i : Fin 11,
      C_unif + (bernCoeff 10 r_lo r_hi c0 i +
        ∑ m : SourceMoment,
          max (bernCoeff 10 r_lo r_hi (cm m) i *
                SourceMoment.loBound r_lo B_lo B_hi V_lo V_hi cap3 err3 cap5 m)
              (bernCoeff 10 r_lo r_hi (cm m) i *
                SourceMoment.hiBound r_hi B_lo B_hi V_hi cap3 err3 d2cap d4cap cap5 m)) ≤ M) :
    E (fun z => sectionObjF9 (S.a r z) (S.b r z) r) - YuQ9.Spec.F9 r ≤ M := by
  have hmono := E_F9_section_le_anchor S (le_trans hr0 hrlo) (le_trans hrhi hrr₀)
  have hmem := SourceMoment.mem_enclosure S hr0 hrlo hrhi hr1 hB0 hBlo hBhi hV0 hVlo hVhi
    hcap3 herr3 hd2cap hd4cap hcap5
  have hpoly := evalPoly_moment_linear_le_bern (d := 10) (M := M - C_unif) hrlo hrhi c0 cm
    (fun m => m.eval S r)
    (SourceMoment.loBound r_lo B_lo B_hi V_lo V_hi cap3 err3 cap5)
    (SourceMoment.hiBound r_hi B_lo B_hi V_hi cap3 err3 d2cap d4cap cap5)
    hmem (fun i => by linarith [hbern i])
  linarith

end YuQ9.Base97.BernsteinUr


