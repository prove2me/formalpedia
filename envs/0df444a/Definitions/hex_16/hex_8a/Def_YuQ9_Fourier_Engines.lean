-- Prove2me | Definitions.hex_16.hex_8a.Def_YuQ9_Fourier_Engines
-- name    : YuQ9_Fourier_Engines
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T11:25:05.701319+00:00
-- url     : https://prove2.me/theorems/168ab550-41ee-5beb-8972-251492f23f4f
-- title:
--   YuQ9.Fourier.Engines: verbatim lift of upstream YuQ9/Fourier/Engines.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Fourier/Engines.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 39 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1940-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_59.hex_01.Def_YuQ9_E796
import Definitions.hex_14.hex_31.Def_YuQ9_Fourier_NewCAux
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
import Mathlib.Algebra.Category.CommBialgCat
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Action.Equidecomp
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
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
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
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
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
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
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
import Mathlib.Analysis.MeanInequalities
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
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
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
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.Zorn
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
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Divisibility
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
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
import Mathlib.Topology.Order.WithTop

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Fourier.Engines`: Subsection 4.2 — All Five Certified Fourier Refinements

Witness-driven mathematical soundness theorems for all five refinements in Subsection 4.2 of
`refs/yu_q9_end_to_end_proof.tex` (`exact_fourier_w1d.py`):

1. **Refinement 1 (`SPLIT`, `verify_split_witness_arb`):**
   - `xExcessPos`, `xExcessNeg`, `xExcess_add_le_W1d` (`x_+ + x_- ≤ W₁(d)`).
   - `split_S4_lower_bound`, `FourierSection.split_FtildePos`, `FourierSection.split_FtildeNeg`.
   - `split_sum_max_cancel` (`e_+ x_+ + e_- x_- ≤ max(e_+, e_-) W₁(d)`).
2. **Refinement 2 (`m-BIG`, `verify_mbig_witness_arb`, `m ∈ {1, 2}` and general `m`):**
   - `exists_top_m_finset`, `mbig_v_big_le`, `mbig_small_cap_le`.
   - `Q_mbig`, `Q_mbig_antitone` (antitone in `w_sm` BEFORE rescaling), `Q_mbig_rescale`.
   - `mbig_fourier_bound`, `mbig_S4_lower_bound`.
3. **Refinement 3 (`NEW_c`):**
   - Re-exported via `import YuQ9.Fourier.NewCAux` (`psi_ab`, `G_tilde`, `K_ab`,
     `ternary_NP_psi_ab`, `psi_ab_le_gaussExpect`, `gaussExpect_psi_ab_gauss`,
     `E_psi_ab_gauss_sub_eq`, `abs_K_ab_le`, `I_exp_tot_ab_le`, `I_cos_cubic_div_pow_four_mono`,
     `direct_c_S4_lower_bound`, `direct_c_box_exclude`).
4. **Refinement 4 (Convex-Tangent Pairs on `f(u) = u^{5/2} - c_A u²`):**
   - `fPow52`, `convexOn_fPow52`, `fPow52_tangent_le`.
   - `convex_tangent_pair_sym` and `convex_tangent_pair_asym` (`_verify_convex_pair_from_params_arb`).
5. **Refinement 5 (5-Vertex Polygon, `g_loc = m + 1` Cancellation, 2D Plane Fitting):**
   - `poly5_max_linear` (`_poly_max_linear_arb`).
   - `g_loc_cancellation`, `g_loc_cancellation_linearized`.
   - `SubCell`, `fit_2d_plane_cell_le`, `fit_2d_plane_sound` (`_fit_2d_plane_exact_q`).
-/

namespace YuQ9.Fourier

open MeasureTheory Set Filter Finset QStab QStab.HC YuHalf.Cert
open scoped Topology

/-! ## 1. Refinement 1: `SPLIT` (`verify_split_witness_arb`) -/

/-- Positive-side coordinate excess budget `x_+ := ∑ⱼ (aⱼ + d̂(j) - B_+)_+²`. -/
noncomputable def xExcessPos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (B_hi : ℝ) : ℝ :=
  ∑ j : ι, posPart (S.a j + S.dh j - B_hi) ^ 2

/-- Negative-side coordinate excess budget `x_- := ∑ⱼ (aⱼ - d̂(j) - B_+)_+²`. -/
noncomputable def xExcessNeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (B_hi : ℝ) : ℝ :=
  ∑ j : ι, posPart (S.a j - S.dh j - B_hi) ^ 2

lemma xExcessPos_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (B_hi : ℝ) : 0 ≤ xExcessPos S B_hi :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma xExcessNeg_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (B_hi : ℝ) : 0 ≤ xExcessNeg S B_hi :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Side-specific excess budget inequality (Section 4.2, item (1)):**
`x_+ + x_- ≤ W₁(d)` whenever `β ≤ B_+`. -/
theorem xExcess_add_le_W1d {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi : ℝ} (hBhi : S.β ≤ B_hi) :
    xExcessPos S B_hi + xExcessNeg S B_hi ≤ S.W1d := by
  unfold xExcessPos xExcessNeg FourierSection.W1d pow_sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have ha_le : S.a j ≤ B_hi := (S.a_le_β j).trans hBhi
  unfold posPart
  rcases le_total 0 (S.dh j) with hd | hd
  · have hneg : max (S.a j - S.dh j - B_hi) 0 = 0 := max_eq_right (by linarith)
    have hpos : max (S.a j + S.dh j - B_hi) 0 ≤ S.dh j := max_le (by linarith) hd
    rw [hneg]; nlinarith [le_max_right (S.a j + S.dh j - B_hi) 0]
  · have hpos : max (S.a j + S.dh j - B_hi) 0 = 0 := max_eq_right (by linarith)
    have hneg : max (S.a j - S.dh j - B_hi) 0 ≤ -S.dh j := max_le (by linarith) (by linarith)
    rw [hpos]; nlinarith [le_max_right (S.a j - S.dh j - B_hi) 0]

lemma xExcess_coeffPos_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi : ℝ} (hBhi : S.β ≤ B_hi) :
    ∑ o : Option ι, posPart (|S.coeffPos o| - B_hi) ^ 2 = xExcessPos S B_hi := by
  rw [Fintype.sum_option]
  have hnone : posPart (|S.coeffPos none| - B_hi) = 0 := by
    unfold FourierSection.coeffPos posPart
    rw [abs_of_nonneg S.β_nonneg]
    exact max_eq_right (by linarith)
  rw [hnone, zero_pow (by norm_num), zero_add]
  unfold xExcessPos
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnn : 0 ≤ S.a j + S.dh j := by
    unfold FourierSection.a FourierSection.dh
    linarith [(abs_le.mp (S.hfib_mono j)).1]
  unfold FourierSection.coeffPos
  rw [abs_of_nonneg hnn]

lemma xExcess_coeffNeg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi : ℝ} (hBhi : S.β ≤ B_hi) :
    ∑ o : Option ι, posPart (|S.coeffNeg o| - B_hi) ^ 2 = xExcessNeg S B_hi := by
  rw [Fintype.sum_option]
  have hnone : posPart (|S.coeffNeg none| - B_hi) = 0 := by
    unfold FourierSection.coeffNeg posPart
    dsimp only
    rw [abs_neg, abs_of_nonneg S.β_nonneg]
    exact max_eq_right (by linarith)
  rw [hnone, zero_pow (by norm_num), zero_add]
  unfold xExcessNeg
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnn : 0 ≤ S.a j - S.dh j := by
    unfold FourierSection.a FourierSection.dh
    linarith [(abs_le.mp (S.hfib_mono j)).2]
  unfold FourierSection.coeffNeg
  rw [abs_of_nonneg hnn]

/-- Coordinate excess inequality: for `0 < w_lo ≤ w` and `0 ≤ B_hi`,
`(|c| / √w - B_hi / √w_lo)_+² * w ≤ (|c| - B_hi)_+²`. -/
lemma coord_excess_le {c B_hi w_lo w : ℝ} (hB : 0 ≤ B_hi) (hwlo : 0 < w_lo) (hw : w_lo ≤ w) :
    posPart (|c| / Real.sqrt w - B_hi / Real.sqrt w_lo) ^ 2 * w ≤ posPart (|c| - B_hi) ^ 2 := by
  have hw_pos : 0 < w := hwlo.trans_le hw
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  have hsw_lo : 0 < Real.sqrt w_lo := Real.sqrt_pos.mpr hwlo
  have hsqrt_le : Real.sqrt w_lo ≤ Real.sqrt w := Real.sqrt_le_sqrt hw
  have hBdiv : B_hi / Real.sqrt w ≤ B_hi / Real.sqrt w_lo :=
    div_le_div_of_nonneg_left hB hsw_lo hsqrt_le
  have h1 : posPart (|c| / Real.sqrt w - B_hi / Real.sqrt w_lo) ≤ posPart (|c| - B_hi) / Real.sqrt w := by
    unfold posPart
    refine max_le ?_ (div_nonneg (le_max_right _ _) hsw.le)
    calc |c| / Real.sqrt w - B_hi / Real.sqrt w_lo
        ≤ |c| / Real.sqrt w - B_hi / Real.sqrt w := by linarith
      _ = (|c| - B_hi) / Real.sqrt w := (sub_div _ _ _).symm
      _ ≤ max (|c| - B_hi) 0 / Real.sqrt w := div_le_div_of_nonneg_right (le_max_left _ _) hsw.le
  have hsq := pow_le_pow_left₀ (le_max_right _ _) h1 2
  rw [div_pow, Real.sq_sqrt hw_pos.le] at hsq
  exact (le_div_iff₀ hw_pos).mp hsq

/-- **General `SPLIT` Theorem (Section 4.2, item (1)):**
for any `[-1, 1]`-valued `F` with linear part `c` (`w = ∑ cᵢ² ∈ [w_lo, w_hi]`, `E[F ∑ cᵢ Xᵢ] = w`),
cutoff `u_B = B_hi / √w_lo`, effective multiplier `M_eff > 0` (`= γ M_free(u_B, s)`), and excess
slope `E₂ ≥ 0` certifying `(g(u; s) - M_eff) u⁴ ≤ E₂ (u - u_B)²` on `(u_B, δ]`:
`(w² √w - (a₀ + A_free δ s) w²) / M_eff - (w_hi E₂ / M_eff) ∑ (|cᵢ| - B_hi)_+² ≤ ∑ cᵢ⁴`. -/
theorem split_S4_lower_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → Bool) → ℝ) (c : κ → ℝ) {B_hi w_lo w_hi δ s M_eff E₂ : ℝ}
    (hB : 0 ≤ B_hi) (hwlo_pos : 0 < w_lo) (hwlo : w_lo ≤ ∑ i : κ, c i ^ 2)
    (hwhi : ∑ i : κ, c i ^ 2 ≤ w_hi) (hδ : 0 < δ) (hs : 0 < s)
    (hMpos : 0 < M_eff) (hE2_nn : 0 ≤ E₂)
    (hF : ∀ y, |F y| ≤ 1)
    (hcorr : E (fun y => F y * radSum c y) = ∑ i : κ, c i ^ 2)
    (hcap : ∀ i : κ, |c i| / Real.sqrt (∑ j : κ, c j ^ 2) ≤ δ)
    (hfree : ∀ u : ℝ, 0 < u → u ≤ B_hi / Real.sqrt w_lo → g_fk u s ≤ M_eff)
    (hexcess : ∀ u : ℝ, B_hi / Real.sqrt w_lo < u → u ≤ δ →
      (g_fk u s - M_eff) * u ^ 4 ≤ E₂ * (u - B_hi / Real.sqrt w_lo) ^ 2) :
    let w := ∑ i : κ, c i ^ 2
    let x_exc := ∑ i : κ, posPart (|c i| - B_hi) ^ 2
    (w ^ 2 * Real.sqrt w - (a0 + A_free δ s) * w ^ 2) / M_eff - (w_hi * E₂ / M_eff) * x_exc ≤
      pow_sum c 4 := by
  intro w x_exc
  have hw : 0 < w := hwlo_pos.trans_le hwlo
  set sw : ℝ := Real.sqrt w
  have hsw : 0 < sw := Real.sqrt_pos.mpr hw
  have hsw2 : sw ^ 2 = w := Real.sq_sqrt hw.le
  set u_B : ℝ := B_hi / Real.sqrt w_lo
  let u : κ → ℝ := fun i => c i / sw
  have hnorm : ∑ i : κ, u i ^ 2 = 1 := by
    have h1 : ∑ i : κ, u i ^ 2 = (∑ i : κ, c i ^ 2) / w := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, hsw2]
    rw [h1]; exact div_self hw.ne'
  have hucap : ∀ i : κ, |u i| ≤ δ := fun i => by
    dsimp [u]; rw [abs_div, abs_of_pos hsw]; exact hcap i
  have hEabs : sw ≤ E (fun y => |radSum u y|) := by
    have h1 : E (fun y => F y * radSum u y) = sw := by
      have hrew : (fun y => F y * radSum u y) = fun y => (1 / sw) * (F y * radSum c y) := by
        funext y; unfold radSum; dsimp [u]
        have : ∑ i : κ, c i / sw * sgn (y i) = (1 / sw) * ∑ i : κ, c i * sgn (y i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      rw [hrew, E_smul, hcorr, one_div_mul_eq_div]
      field_simp [hsw.ne']; linarith [hsw2]
    rw [← h1]
    exact E_mono fun y => by
      calc F y * radSum u y ≤ |F y * radSum u y| := le_abs_self _
        _ = |F y| * |radSum u y| := abs_mul _ _
        _ ≤ 1 * |radSum u y| := mul_le_mul_of_nonneg_right (hF y) (abs_nonneg _)
        _ = |radSum u y| := one_mul _
  have hfk := fourier_khintchine_bound_support u hδ hs hnorm hucap
  have hsum_le : ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), (I_body (u i) s + I_cos (u i) s) ≤
      M_eff * (pow_sum c 4 / w ^ 2) + (E₂ / w) * x_exc := by
    have hpt : ∀ i ∈ Finset.univ.filter (fun i => u i ≠ 0),
        I_body (u i) s + I_cos (u i) s ≤ M_eff * u i ^ 4 + E₂ * posPart (|u i| - u_B) ^ 2 := by
      intro i hi
      have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < |u i| := abs_pos.mpr hne
      have heven : g_fk |u i| s = g_fk (u i) s := by
        unfold g_fk
        rcases le_total 0 (u i) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, I_body_even, I_cos_even, show (-u i) ^ 4 = u i ^ 4 by ring]
      have h4 : 0 < u i ^ 4 := by positivity
      have htot : I_body (u i) s + I_cos (u i) s = g_fk |u i| s * u i ^ 4 := by
        rw [heven]; unfold g_fk; exact (div_mul_cancel₀ _ h4.ne').symm
      rw [htot]
      rcases le_or_gt |u i| u_B with hle | hgt
      · have hg := hfree |u i| hpos hle
        have h1 : g_fk |u i| s * u i ^ 4 ≤ M_eff * u i ^ 4 := mul_le_mul_of_nonneg_right hg h4.le
        have h2 : 0 ≤ E₂ * posPart (|u i| - u_B) ^ 2 := mul_nonneg hE2_nn (sq_nonneg _)
        linarith
      · have hg := hexcess |u i| hgt (hucap i)
        have hpos_eq : posPart (|u i| - u_B) = |u i| - u_B := max_eq_left (by linarith)
        rw [hpos_eq]
        have hu4 : |u i| ^ 4 = u i ^ 4 := by
          rw [show |u i| ^ 4 = (|u i| ^ 2) ^ 2 by ring, sq_abs]; ring
        rw [hu4] at hg
        linarith
    calc ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), (I_body (u i) s + I_cos (u i) s)
        ≤ ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), (M_eff * u i ^ 4 + E₂ * posPart (|u i| - u_B) ^ 2) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ i : κ, (M_eff * u i ^ 4 + E₂ * posPart (|u i| - u_B) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            add_nonneg (mul_nonneg hMpos.le (by positivity)) (mul_nonneg hE2_nn (sq_nonneg _))
      _ = M_eff * (∑ i : κ, u i ^ 4) + E₂ * (∑ i : κ, posPart (|u i| - u_B) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ M_eff * (pow_sum c 4 / w ^ 2) + (E₂ / w) * x_exc := by
          have hS4 : ∑ i : κ, u i ^ 4 = pow_sum c 4 / w ^ 2 := by
            unfold pow_sum; rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [u]; rw [div_pow, show sw ^ 4 = (sw ^ 2) ^ 2 by ring, hsw2]
          have hxc : ∑ i : κ, posPart (|u i| - u_B) ^ 2 ≤ x_exc / w := by
            dsimp [x_exc]; rw [Finset.sum_div]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [le_div_iff₀ hw]
            have habs_u : |u i| = |c i| / sw := by dsimp [u]; rw [abs_div, abs_of_pos hsw]
            rw [habs_u]
            exact coord_excess_le hB hwlo_pos hwlo
          rw [hS4]
          have hmul := mul_le_mul_of_nonneg_left hxc hE2_nn
          linarith [show E₂ * (x_exc / w) = (E₂ / w) * x_exc by ring]
  have hcomb : sw - (a0 + A_free δ s) ≤ M_eff * (pow_sum c 4 / w ^ 2) + (E₂ / w) * x_exc := by
    unfold A_free; linarith
  have hx_nn : 0 ≤ x_exc := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (sq_nonneg w) hMpos.le)
  have hL : (w ^ 2 / M_eff) * (sw - (a0 + A_free δ s)) =
      (w ^ 2 * sw - (a0 + A_free δ s) * w ^ 2) / M_eff := by field_simp [hMpos.ne']
  have hR : (w ^ 2 / M_eff) * (M_eff * (pow_sum c 4 / w ^ 2) + (E₂ / w) * x_exc) =
      pow_sum c 4 + (w * E₂ / M_eff) * x_exc := by field_simp [hMpos.ne', hw.ne']
  have hwhi_le : (w * E₂ / M_eff) * x_exc ≤ (w_hi * E₂ / M_eff) * x_exc := by
    refine mul_le_mul_of_nonneg_right ?_ hx_nn
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwhi hE2_nn) hMpos.le
  linarith

/-- Positive-side `SPLIT` instantiation on `F̃_+`. -/
theorem FourierSection.split_FtildePos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi w_lo w_hi δ s M_eff E₂ : ℝ}
    (hBhi : S.β ≤ B_hi) (hwlo_pos : 0 < w_lo) (hwlo : w_lo ≤ S.wPos) (hwhi : S.wPos ≤ w_hi)
    (hδ : 0 < δ) (hs : 0 < s) (hMpos : 0 < M_eff) (hE2_nn : 0 ≤ E₂)
    (hcap : ∀ o : Option ι, |S.coeffPos o| / Real.sqrt S.wPos ≤ δ)
    (hfree : ∀ u : ℝ, 0 < u → u ≤ B_hi / Real.sqrt w_lo → g_fk u s ≤ M_eff)
    (hexcess : ∀ u : ℝ, B_hi / Real.sqrt w_lo < u → u ≤ δ →
      (g_fk u s - M_eff) * u ^ 4 ≤ E₂ * (u - B_hi / Real.sqrt w_lo) ^ 2) :
    (S.wPos ^ 2 * Real.sqrt S.wPos - (a0 + A_free δ s) * S.wPos ^ 2) / M_eff -
      (w_hi * E₂ / M_eff) * xExcessPos S B_hi ≤ pow_sum S.coeffPos 4 := by
  have hB0 : 0 ≤ B_hi := S.β_nonneg.trans hBhi
  have hsum : ∑ i : Option ι, S.coeffPos i ^ 2 = S.wPos := S.sum_coeffPos_sq
  have h := split_S4_lower_bound (w_hi := w_hi) S.FtildePos S.coeffPos hB0 hwlo_pos
    (by rw [hsum]; exact hwlo) (by rw [hsum]; exact hwhi)
    hδ hs hMpos hE2_nn
    (fun y => by rcases S.FtildePos_boolean y with h1 | h1 <;> rw [h1] <;> norm_num)
    (by rw [hsum]; exact S.E_FtildePos_mul_radSum)
    (by rw [hsum]; exact hcap) hfree hexcess
  rwa [hsum, xExcess_coeffPos_eq S hBhi] at h

/-- Negative-side `SPLIT` instantiation on `F̃_-`. -/
theorem FourierSection.split_FtildeNeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi w_lo w_hi δ s M_eff E₂ : ℝ}
    (hBhi : S.β ≤ B_hi) (hwlo_pos : 0 < w_lo) (hwlo : w_lo ≤ S.wNeg) (hwhi : S.wNeg ≤ w_hi)
    (hδ : 0 < δ) (hs : 0 < s) (hMpos : 0 < M_eff) (hE2_nn : 0 ≤ E₂)
    (hcap : ∀ o : Option ι, |S.coeffNeg o| / Real.sqrt S.wNeg ≤ δ)
    (hfree : ∀ u : ℝ, 0 < u → u ≤ B_hi / Real.sqrt w_lo → g_fk u s ≤ M_eff)
    (hexcess : ∀ u : ℝ, B_hi / Real.sqrt w_lo < u → u ≤ δ →
      (g_fk u s - M_eff) * u ^ 4 ≤ E₂ * (u - B_hi / Real.sqrt w_lo) ^ 2) :
    (S.wNeg ^ 2 * Real.sqrt S.wNeg - (a0 + A_free δ s) * S.wNeg ^ 2) / M_eff -
      (w_hi * E₂ / M_eff) * xExcessNeg S B_hi ≤ pow_sum S.coeffNeg 4 := by
  have hB0 : 0 ≤ B_hi := S.β_nonneg.trans hBhi
  have hsum : ∑ i : Option ι, S.coeffNeg i ^ 2 = S.wNeg := S.sum_coeffNeg_sq
  have h := split_S4_lower_bound (w_hi := w_hi) S.FtildeNeg S.coeffNeg hB0 hwlo_pos
    (by rw [hsum]; exact hwlo) (by rw [hsum]; exact hwhi)
    hδ hs hMpos hE2_nn
    (fun y => by rcases S.FtildeNeg_boolean y with h1 | h1 <;> rw [h1] <;> norm_num)
    (by rw [hsum]; exact S.E_FtildeNeg_mul_radSum)
    (by rw [hsum]; exact hcap) hfree hexcess
  rwa [hsum, xExcess_coeffNeg_eq S hBhi] at h

/-- **`max(e_+, e_-) W₁(d)` Cancellation (Section 4.2, item (1)):**
summing both sides incurs at most `max(e_+, e_-) W₁(d)` rather than `(e_+ + e_-) W₁(d)`. -/
theorem split_sum_max_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_hi e_p e_m : ℝ}
    (hBhi : S.β ≤ B_hi) (he : 0 ≤ max e_p e_m) :
    e_p * xExcessPos S B_hi + e_m * xExcessNeg S B_hi ≤ max e_p e_m * S.W1d := by
  have h1 : e_p * xExcessPos S B_hi ≤ max e_p e_m * xExcessPos S B_hi :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (xExcessPos_nonneg S B_hi)
  have h2 : e_m * xExcessNeg S B_hi ≤ max e_p e_m * xExcessNeg S B_hi :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (xExcessNeg_nonneg S B_hi)
  have h3 := mul_le_mul_of_nonneg_left (xExcess_add_le_W1d S hBhi) he
  linarith

/-! ## 2. Refinement 2: `m-BIG` (`verify_mbig_witness_arb`, `m ∈ {1, 2}` and general `m`) -/

/-- Existence of a top-`m` set of largest-magnitude coordinates for any `m ≤ Fintype.card κ`. -/
theorem exists_top_m_finset {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) {m : ℕ} (hm : m ≤ Fintype.card κ) :
    ∃ B : Finset κ, B.card = m ∧ ∀ j ∉ B, ∀ i ∈ B, |c j| ≤ |c i| := by
  induction m with
  | zero => exact ⟨∅, Finset.card_empty, fun _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | succ k ih =>
    obtain ⟨B, hBcard, hBtop⟩ := ih (Nat.le_of_succ_le hm)
    have hne : (Finset.univ \ B).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image (Finset.univ \ B) (fun i => |c i|) hne
    have ha_notB : a ∉ B := (Finset.mem_sdiff.mp ha_mem).2
    refine ⟨insert a B, by rw [Finset.card_insert_of_notMem ha_notB, hBcard], fun j hj i hi => ?_⟩
    have hj_notB : j ∉ B := fun h => hj (Finset.mem_insert_of_mem h)
    have hj_sdiff : j ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_notB⟩
    rcases Finset.mem_insert.mp hi with rfl | hiB
    · exact ha_max j hj_sdiff
    · exact hBtop j hj_notB i hiB

/-- **`m-BIG` big-block variance cap (Section 4.2, item (2)):**
for any `B_big` with `#B_big ≤ m`, `∀ i, |cᵢ| ≤ 2 B_+`, and `x_exc = ∑ (|cᵢ| - B_+)_+²`:
`∑_{i ∈ B_big} cᵢ² ≤ min(4 m B_+², (√m B_+ + √x_exc)²)`. -/
theorem mbig_v_big_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) (B_big : Finset κ) {m : ℕ} {B_hi : ℝ}
    (hcard : B_big.card ≤ m) (hB : 0 ≤ B_hi) (hcap2 : ∀ i, |c i| ≤ 2 * B_hi) :
    let x_exc := ∑ i : κ, posPart (|c i| - B_hi) ^ 2
    ∑ i ∈ B_big, c i ^ 2 ≤ min (4 * (m : ℝ) * B_hi ^ 2) ((Real.sqrt m * B_hi + Real.sqrt x_exc) ^ 2) := by
  intro x_exc
  have hm_ge : (B_big.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
  have hx_nn : 0 ≤ x_exc := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_min ?_ ?_
  · calc ∑ i ∈ B_big, c i ^ 2
        ≤ ∑ _i ∈ B_big, (2 * B_hi) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs (c i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcap2 i) 2
      _ = (B_big.card : ℝ) * (4 * B_hi ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * (m : ℝ) * B_hi ^ 2 := by nlinarith [sq_nonneg B_hi]
  · have hsum_ex_sq : ∑ i ∈ B_big, posPart (|c i| - B_hi) ^ 2 ≤ x_exc :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hcs : (∑ i ∈ B_big, posPart (|c i| - B_hi)) ^ 2 ≤
        (B_big.card : ℝ) * ∑ i ∈ B_big, posPart (|c i| - B_hi) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq B_big (fun _ => (1 : ℝ)) (fun i => posPart (|c i| - B_hi))
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    have hlin_le : ∑ i ∈ B_big, posPart (|c i| - B_hi) ≤ Real.sqrt m * Real.sqrt x_exc := by
      have hsq_le : (∑ i ∈ B_big, posPart (|c i| - B_hi)) ^ 2 ≤ (Real.sqrt m * Real.sqrt x_exc) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hx_nn]
        calc (∑ i ∈ B_big, posPart (|c i| - B_hi)) ^ 2
            ≤ (B_big.card : ℝ) * ∑ i ∈ B_big, posPart (|c i| - B_hi) ^ 2 := hcs
          _ ≤ (m : ℝ) * x_exc := mul_le_mul hm_ge hsum_ex_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg m)
      have h1 := Real.sqrt_le_sqrt hsq_le
      have hsum_nn : 0 ≤ ∑ i ∈ B_big, posPart (|c i| - B_hi) :=
        Finset.sum_nonneg fun _ _ => le_max_right _ _
      rwa [Real.sqrt_sq hsum_nn,
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
    have hcoord : ∀ i ∈ B_big, c i ^ 2 ≤ B_hi ^ 2 + 2 * B_hi * posPart (|c i| - B_hi) + posPart (|c i| - B_hi) ^ 2 := by
      intro i _
      have habs : |c i| ≤ B_hi + posPart (|c i| - B_hi) := by
        unfold posPart; linarith [le_max_left (|c i| - B_hi) 0]
      have hsq := pow_le_pow_left₀ (abs_nonneg (c i)) habs 2
      rw [sq_abs] at hsq; linarith
    calc ∑ i ∈ B_big, c i ^ 2
        ≤ ∑ i ∈ B_big, (B_hi ^ 2 + 2 * B_hi * posPart (|c i| - B_hi) + posPart (|c i| - B_hi) ^ 2) :=
          Finset.sum_le_sum hcoord
      _ = (B_big.card : ℝ) * B_hi ^ 2 + 2 * B_hi * (∑ i ∈ B_big, posPart (|c i| - B_hi)) +
            ∑ i ∈ B_big, posPart (|c i| - B_hi) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (m : ℝ) * B_hi ^ 2 + 2 * B_hi * (Real.sqrt m * Real.sqrt x_exc) + x_exc := by
          nlinarith [sq_nonneg B_hi]
      _ = (Real.sqrt m * B_hi + Real.sqrt x_exc) ^ 2 := by
          have hm_sq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
          have hx_sq : Real.sqrt x_exc ^ 2 = x_exc := Real.sq_sqrt hx_nn
          nlinarith

/-- **`m-BIG` small-block coordinate cap (Section 4.2, item (2)):**
for any `j ∉ B_big` where `#B_big = m` and `|c j| ≤ |c i|` for all `i ∈ B_big`:
`|c j| ≤ min(2 B_+, B_+ + √(x_exc / (m + 1)))`. -/
theorem mbig_small_cap_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) (B_big : Finset κ) {m : ℕ} {B_hi : ℝ} {j : κ}
    (hcard : B_big.card = m) (hj : j ∉ B_big) (htop : ∀ i ∈ B_big, |c j| ≤ |c i|)
    (hcap2 : ∀ i, |c i| ≤ 2 * B_hi) :
    let x_exc := ∑ i : κ, posPart (|c i| - B_hi) ^ 2
    |c j| ≤ min (2 * B_hi) (B_hi + Real.sqrt (x_exc / ((m : ℝ) + 1))) := by
  intro x_exc
  refine le_min (hcap2 j) ?_
  let T : Finset κ := insert j B_big
  have hTcard : T.card = m + 1 := by rw [Finset.card_insert_of_notMem hj, hcard]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsum_le : ((m : ℝ) + 1) * posPart (|c j| - B_hi) ^ 2 ≤ x_exc := by
    calc ((m : ℝ) + 1) * posPart (|c j| - B_hi) ^ 2
        = ∑ _i ∈ T, posPart (|c j| - B_hi) ^ 2 := by
          rw [Finset.sum_const, hTcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ i ∈ T, posPart (|c i| - B_hi) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hci : |c j| ≤ |c i| := by
            rcases Finset.mem_insert.mp hi with rfl | hiB
            · exact le_rfl
            · exact htop i hiB
          have hpp : posPart (|c j| - B_hi) ≤ posPart (|c i| - B_hi) :=
            max_le_max_right 0 (by linarith)
          exact pow_le_pow_left₀ (le_max_right _ _) hpp 2
      _ ≤ x_exc := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hdiv : posPart (|c j| - B_hi) ^ 2 ≤ x_exc / ((m : ℝ) + 1) :=
    (le_div_iff₀ hm1_pos).mpr (by linarith)
  have hsqrt := Real.sqrt_le_sqrt hdiv
  have hpp_nn : 0 ≤ posPart (|c j| - B_hi) := le_max_right _ _
  rw [Real.sqrt_sq hpp_nn] at hsqrt
  unfold posPart at hsqrt
  linarith [le_max_left (|c j| - B_hi) 0]

/-- Per-coordinate `m-BIG` cosine-tail kernel (Section 4.2, eq. (1756)):
`Q(w_sm; u, s) := (2 / (π w_sm u²)) ∫_{π/(2|u|)}^∞ e^{-s² t²/2} |cos(u t)|^{w_sm / u²} / t² dt`. -/
noncomputable def Q_mbig (w_sm u s : ℝ) : ℝ :=
  (2 / (Real.pi * w_sm * u ^ 2)) *
    ∫ t in Ioi (Real.pi / (2 * |u|)),
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2)

lemma Q_mbig_even (w_sm u s : ℝ) : Q_mbig w_sm (-u) s = Q_mbig w_sm u s := by
  unfold Q_mbig
  simp only [abs_neg, neg_sq, neg_mul, Real.cos_neg]

lemma integrableOn_Q_mbig_integrand {w_sm u s T : ℝ} (hw : 0 < w_sm) (hu : u ≠ 0) (hs : 0 < s) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2)) (Ioi T) volume := by
  have hexp := integrableOn_exp_div_sq hT (sq_pos_of_pos hs)
  have hmeas : AEStronglyMeasurable (fun t : ℝ =>
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2))
      (volume.restrict (Ioi T)) := by
    have h1 : Continuous (fun t : ℝ => |Real.cos (u * t)| ^ (w_sm / u ^ 2)) :=
      Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)
    have hcont : ContinuousOn (fun t : ℝ =>
        Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2)) (Ioi T) :=
      ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
        (ContinuousOn.div h1.continuousOn (Continuous.continuousOn (by fun_prop))
          (fun t ht => (sq_pos_of_pos (hT.trans ht)).ne'))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hexp.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have hrp_nn : 0 ≤ |Real.cos (u * t)| ^ (w_sm / u ^ 2) := Real.rpow_nonneg (abs_nonneg _) _
  have hrp_le : |Real.cos (u * t)| ^ (w_sm / u ^ 2) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hrp_nn (sq_nonneg t)))]
  calc Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2)
      ≤ Real.exp (-(s ^ 2 * t ^ 2) / 2) * (1 / t ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrp_le (sq_nonneg t)) (Real.exp_pos _).le
    _ = Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2 := by ring

/-- **Monotonicity of `Q_mbig` in `w_sm` BEFORE rescaling (Section 4.2, eq. (1763)):**
for `0 < w₁ ≤ w₂`, `u ≠ 0`, `s > 0`, `Q_mbig w₂ u s ≤ Q_mbig w₁ u s`. -/
theorem Q_mbig_antitone {w₁ w₂ u s : ℝ} (hw₁ : 0 < w₁) (h12 : w₁ ≤ w₂) (hu : u ≠ 0) (hs : 0 < s) :
    Q_mbig w₂ u s ≤ Q_mbig w₁ u s := by
  have hw₂ : 0 < w₂ := hw₁.trans_le h12
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hT : 0 < Real.pi / (2 * |u|) := div_pos Real.pi_pos (by positivity)
  unfold Q_mbig
  have hpref : 2 / (Real.pi * w₂ * u ^ 2) ≤ 2 / (Real.pi * w₁ * u ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 Real.pi_pos.le) (sq_nonneg u))
  have hint_le : ∫ t in Ioi (Real.pi / (2 * |u|)),
        Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w₂ / u ^ 2) / t ^ 2) ≤
      ∫ t in Ioi (Real.pi / (2 * |u|)),
        Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w₁ / u ^ 2) / t ^ 2) := by
    refine setIntegral_mono_on (integrableOn_Q_mbig_integrand hw₂ hu hs hT)
      (integrableOn_Q_mbig_integrand hw₁ hu hs hT) measurableSet_Ioi fun t _ => ?_
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg t)) (Real.exp_pos _).le
    by_cases hc : Real.cos (u * t) = 0
    · rw [hc, abs_zero, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hc) (Real.abs_cos_le_one _)
        (div_le_div_of_nonneg_right h12 (sq_nonneg u))
  have hint_nn : 0 ≤ ∫ t in Ioi (Real.pi / (2 * |u|)),
      Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w₂ / u ^ 2) / t ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ =>
      mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg t))
  exact mul_le_mul hpref hint_le hint_nn (by positivity)

/-- **Rescaling Identity for `Q_mbig` (Section 4.2, eq. (1766)):**
substituting `t̃ = √w_sm * t` gives `Q_mbig w_sm u s = w_sm^{-3/2} * (I_cos(û; s') / û⁴)`
where `û = u / √w_sm` and `s' = s / √w_sm`. -/
theorem Q_mbig_rescale {w_sm u s : ℝ} (hw : 0 < w_sm) (hu : u ≠ 0) :
    let sw := Real.sqrt w_sm
    let u_hat := u / sw
    let s' := s / sw
    Q_mbig w_sm u s = w_sm ^ (-(3 : ℝ) / 2) * (I_cos u_hat s' / u_hat ^ 4) := by
  intro sw u_hat s'
  have hsw : 0 < sw := Real.sqrt_pos.mpr hw
  have hsw2 : sw ^ 2 = w_sm := Real.sq_sqrt hw.le
  have huhat : u_hat ≠ 0 := div_ne_zero hu hsw.ne'
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun τ : ℝ => Real.exp (-(s' ^ 2 * τ ^ 2) / 2) *
      (|Real.cos (u_hat * τ)| ^ (1 / u_hat ^ 2) / (τ / sw) ^ 2))
    (Real.pi / (2 * |u|)) hsw
  have hpt : (fun t : ℝ => Real.exp (-(s' ^ 2 * (sw * t) ^ 2) / 2) *
      (|Real.cos (u_hat * (sw * t))| ^ (1 / u_hat ^ 2) / (sw * t / sw) ^ 2)) =
      fun t => Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u * t)| ^ (w_sm / u ^ 2) / t ^ 2) := by
    funext t
    have h1 : s' ^ 2 * (sw * t) ^ 2 = s ^ 2 * t ^ 2 := by dsimp [s']; field_simp [hsw.ne']
    have h2 : u_hat * (sw * t) = u * t := by dsimp [u_hat]; field_simp [hsw.ne']
    have h3 : 1 / u_hat ^ 2 = w_sm / u ^ 2 := by dsimp [u_hat]; rw [div_pow, hsw2]; field_simp [hu, hw.ne']
    rw [h1, h2, h3, mul_div_cancel_left₀ t hsw.ne']
  have hlim : sw * (Real.pi / (2 * |u|)) = Real.pi / (2 * |u_hat|) := by
    dsimp [u_hat]; rw [abs_div, abs_of_pos hsw]; field_simp [hsw.ne', hu_pos.ne']
  rw [hpt, hlim, smul_eq_mul] at hsub
  unfold Q_mbig I_cos
  rw [hsub]
  have hpull : ∫ τ in Ioi (Real.pi / (2 * |u_hat|)),
      Real.exp (-(s' ^ 2 * τ ^ 2) / 2) * (|Real.cos (u_hat * τ)| ^ (1 / u_hat ^ 2) / (τ / sw) ^ 2) =
      w_sm * ∫ τ in Ioi (Real.pi / (2 * |u_hat|)),
        Real.exp (-(s' ^ 2 * τ ^ 2) / 2) * (|Real.cos (u_hat * τ)| ^ (1 / u_hat ^ 2) / τ ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [div_pow τ sw 2, div_div_eq_mul_div, hsw2]; ring
  rw [hpull]
  have hrpow : w_sm ^ (-(3 : ℝ) / 2) = (w_sm * sw)⁻¹ := by
    rw [neg_div, Real.rpow_neg hw.le]
    congr 1
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hw, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hu_eq : u = u_hat * sw := by dsimp [u_hat]; field_simp [hsw.ne']
  have h4 : u ^ 2 = u_hat ^ 2 * w_sm := by rw [hu_eq, mul_pow, hsw2]
  rw [h4]
  field_simp [Real.pi_pos.ne', hw.ne', hsw.ne', huhat]

/-- **`m-BIG` Fourier Bound (Section 4.2, item (2)):**
retains all coordinates on `[0, T_cut]`, drops `B_big` on `[T_cut, ∞)`, replaces the second
`I_exp(T_cut, σ²)` by `I_exp(T_cut, w_{sm,lo} + s²)`, and bounds each small coordinate's tail
via `uᵢ⁴ Q_mbig(w_{sm,lo}; uᵢ, s)`. -/
theorem mbig_fourier_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : κ → ℝ) (B_big : Finset κ) {δ s w_sm_lo : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hwlo : 0 < w_sm_lo)
    (hnorm : ∑ i : κ, u i ^ 2 = 1) (hcap : ∀ i, |u i| ≤ δ)
    (hwsm : w_sm_lo ≤ ∑ i ∈ Finset.univ \ B_big, u i ^ 2) :
    E (fun x => |radSum u x|) - a0 ≤
      a0 * (Real.sqrt (1 + s ^ 2) - 1) +
        I_exp (Real.pi / (2 * δ)) (1 + s ^ 2) +
        I_exp (Real.pi / (2 * δ)) (w_sm_lo + s ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), I_body (u i) s) +
        ∑ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0), u i ^ 4 * Q_mbig w_sm_lo (u i) s := by
  have hjensen : E (fun x => |radSum u x|) ≤
      E (fun x => gaussExpect (fun z => |radSum u x + s * z|)) :=
    E_mono fun x => abs_le_gaussExpect_add (radSum u x) s
  have hf := E_abs_radSum_gauss_sub_eq u hs
  set T : ℝ := Real.pi / (2 * δ)
  have hT : 0 < T := div_pos Real.pi_pos (by positivity)
  let supp : Finset κ := Finset.univ.filter (fun i => u i ≠ 0)
  let S_sm : Finset κ := (Finset.univ \ B_big).filter (fun i => u i ≠ 0)
  set w_sm : ℝ := ∑ i ∈ S_sm, u i ^ 2
  have hwsm_eq : w_sm = ∑ i ∈ Finset.univ \ B_big, u i ^ 2 := by
    dsimp [w_sm, S_sm]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' => ?_
    have : u i = 0 := by simpa [Finset.mem_filter, hi] using hi'
    simp [this]
  have hwsm_ge : w_sm_lo ≤ w_sm := by rwa [hwsm_eq]
  have hwsm_pos : 0 < w_sm := hwlo.trans_le hwsm_ge
  set F : ℝ → ℝ := fun t =>
    (Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2) * (Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t))
  have hF_int : IntegrableOn F (Ioi (0 : ℝ)) volume := by
    have hprod : IntegrableOn (fun t : ℝ =>
        ((1 - ∏ i, Real.cos (u i * t)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume := by
      have hsum : IntegrableOn (fun t : ℝ =>
          (∑ x : κ → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) * Real.cos (0 * t) *
            Real.exp (-(s ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card κ) (Ioi (0 : ℝ)) volume :=
        (integrable_finsetSum Finset.univ fun x _ =>
          integrableOn_one_sub_cos_div_sq_mul_exp 0 hs (radSum u x)).div_const _
      refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      have hpull : (∑ x : κ → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) *
          Real.cos (0 * t) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card κ =
          E (fun x => 1 - Real.cos (t * radSum u x)) / t ^ 2 * Real.exp (-(s ^ 2 * t ^ 2) / 2) := by
        unfold E; simp only [zero_mul, Real.cos_zero, mul_one]
        rw [← Finset.sum_mul, ← Finset.sum_div]; ring
      rw [hpull]
      have hrew : (fun x : κ → Bool => 1 - Real.cos (t * radSum u x)) =
          fun x => (1 : ℝ) + (-1 : ℝ) * Real.cos (t * radSum u x) := funext fun x => by ring
      rw [hrew, E_add, E_const, E_smul, E_cos_radSum]
      have hcomm : ∏ i, Real.cos (t * u i) = ∏ i, Real.cos (u i * t) :=
        Finset.prod_congr rfl fun i _ => by rw [mul_comm]
      rw [hcomm]; ring
    have hexp : IntegrableOn (fun t : ℝ =>
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume := by
      have hb : 0 < s ^ 2 / 2 := by positivity
      have hd : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume :=
        (((integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by
          dsimp only; rw [show -(s ^ 2 / 2) * t ^ 2 = -(s ^ 2 * t ^ 2) / 2 by ring])).const_mul _).integrableOn
      refine hd.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
        show |t ^ 2| = t ^ 2 from abs_of_pos (sq_pos_of_pos ht)]
      have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hge : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2) / 2) := by
        have := Real.add_one_le_exp (-(t ^ 2) / 2); linarith
      have h1 : |1 - Real.exp (-(t ^ 2) / 2)| / t ^ 2 ≤ 1 / 2 := by
        rw [abs_of_nonneg (by linarith), div_le_iff₀ (sq_pos_of_pos ht)]; linarith
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hsub_pe : IntegrableOn (fun t : ℝ =>
        ((1 - ∏ i, Real.cos (u i * t)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2) -
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.exp (-(s ^ 2 * t ^ 2) / 2)) (Ioi (0 : ℝ)) volume :=
      hprod.sub hexp
    exact hsub_pe.congr_fun (fun t _ => by dsimp only [F]; ring) measurableSet_Ioi
  have hsplit_int : ∫ t in Ioi (0 : ℝ), F t = (∫ t in Ioc 0 T, F t) + (∫ t in Ioi T, F t) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT.le).symm
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF_int.mono_set Ioc_subset_Ioi_self) (hF_int.mono_set (Ioi_subset_Ioi hT.le))]
  -- Part A: Body `[0, T]` retains all coordinates:
  have hbody : (2 / Real.pi) * ∫ t in Ioc 0 T, F t ≤ ∑ i ∈ supp, I_body (u i) s := by
    have hT_le : ∀ i ∈ supp, T ≤ Real.pi / (2 * |u i|) := fun i hi => by
      have hpos_i : 0 < |u i| := abs_pos.mpr (Finset.mem_filter.mp hi).2
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [hcap i])
    have hint_rhs : ∀ i ∈ supp, IntegrableOn (fun t : ℝ =>
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
          ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2)) (Ioc 0 T) volume := fun i hi =>
      (integrableOn_I_body_integrand (Finset.mem_filter.mp hi).2 hs).mono_set (Ioc_subset_Ioc_right (hT_le i hi))
    have hpt : ∀ t ∈ Ioc (0 : ℝ) T, F t ≤ ∑ i ∈ supp,
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
          ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2) := by
      intro t ht
      have hp_mem : ∀ i ∈ supp, 0 ≤ Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t) ∧
          Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t) ≤ 1 := fun i _ => by
        have hut : |u i * t| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos ht.1]
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp ht.2
          have h2 : |u i| * t ≤ δ * t := mul_le_mul_of_nonneg_right (hcap i) ht.1.le
          linarith
        have hcos := cos_le_exp_neg_sq_div_two hut
        refine ⟨mul_nonneg (Real.exp_pos _).le hcos.1, ?_⟩
        have hmul := mul_le_mul_of_nonneg_left hcos.2 (Real.exp_pos (u i ^ 2 * t ^ 2 / 2)).le
        rw [← Real.exp_add, show u i ^ 2 * t ^ 2 / 2 + -((u i * t) ^ 2) / 2 = 0 by ring, Real.exp_zero] at hmul
        exact hmul
      have htele := (one_sub_prod_le_sum supp
        (fun i => Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t))
        (fun i hi => (hp_mem i hi).1) (fun i hi => (hp_mem i hi).2)).2
      have hnorm_s : ∑ i ∈ supp, u i ^ 2 = 1 := by
        rw [← hnorm]; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have : u i = 0 := by simpa [supp] using hi
        simp [this]
      have hprod_s : ∏ i ∈ supp, Real.cos (u i * t) = ∏ i : κ, Real.cos (u i * t) := by
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        have : u i = 0 := by simpa [supp] using hi
        simp [this]
      have hprod_exp : Real.exp (-(t ^ 2) / 2) *
          ∏ i ∈ supp, (Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) =
          ∏ i : κ, Real.cos (u i * t) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add, hprod_s]
        have hsum_u : ∑ i ∈ supp, u i ^ 2 * t ^ 2 / 2 = t ^ 2 / 2 := by
          have : ∑ i ∈ supp, u i ^ 2 * t ^ 2 / 2 = (∑ i ∈ supp, u i ^ 2) * (t ^ 2 / 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hnorm_s, one_mul]
        rw [hsum_u, show -(t ^ 2) / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero, one_mul]
      have hdiff_le : Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t) ≤
          Real.exp (-(t ^ 2) / 2) * ∑ i ∈ supp, (1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) := by
        have heq : Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t) =
            Real.exp (-(t ^ 2) / 2) * (1 - ∏ i ∈ supp, (Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t))) := by
          rw [mul_sub, mul_one, hprod_exp]
        rw [heq]; exact mul_le_mul_of_nonneg_left htele (Real.exp_pos _).le
      have hcomb := mul_le_mul_of_nonneg_left hdiff_le
        (div_nonneg (Real.exp_pos (-(s ^ 2 * t ^ 2) / 2)).le (sq_nonneg t))
      dsimp only [F]
      refine hcomb.trans_eq ?_
      rw [← mul_assoc, mul_comm (Real.exp (-(s ^ 2 * t ^ 2) / 2) / t ^ 2), mul_div_assoc',
        ← Real.exp_add, show -(t ^ 2) / 2 + -(s ^ 2 * t ^ 2) / 2 = -((1 + s ^ 2) * t ^ 2) / 2 by ring,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hint_mono := setIntegral_mono_on (hF_int.mono_set Ioc_subset_Ioi_self)
      (integrable_finsetSum supp hint_rhs) measurableSet_Ioc hpt
    rw [integral_finsetSum supp hint_rhs] at hint_mono
    calc (2 / Real.pi) * ∫ t in Ioc 0 T, F t
        ≤ (2 / Real.pi) * ∑ i ∈ supp, ∫ t in Ioc 0 T,
            Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
              ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2) :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = ∑ i ∈ supp, (2 / Real.pi) * ∫ t in Ioc 0 T,
            Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
              ((1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t)) / t ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ supp, I_body (u i) s := by
          refine Finset.sum_le_sum fun i hi => ?_
          unfold I_body
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine setIntegral_mono_set (integrableOn_I_body_integrand (Finset.mem_filter.mp hi).2 hs)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
            (Eventually.of_forall (Ioc_subset_Ioc_right (hT_le i hi)))
          have hpos_i : 0 < |u i| := abs_pos.mpr (Finset.mem_filter.mp hi).2
          have hut : |u i * t| ≤ Real.pi / 2 := by
            rw [abs_mul, abs_of_pos ht.1]
            have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u i|)).mp ht.2; linarith
          have hcos := (cos_le_exp_neg_sq_div_two hut).2
          have hnn : 0 ≤ 1 - Real.exp (u i ^ 2 * t ^ 2 / 2) * Real.cos (u i * t) := by
            have hmul := mul_le_mul_of_nonneg_left hcos (Real.exp_pos (u i ^ 2 * t ^ 2 / 2)).le
            rw [← Real.exp_add, show u i ^ 2 * t ^ 2 / 2 + -((u i * t) ^ 2) / 2 = 0 by ring, Real.exp_zero] at hmul
            linarith
          exact mul_nonneg (Real.exp_pos _).le (div_nonneg hnn (sq_nonneg t))
  -- Part B: Tail `[T, ∞)` drops `B_big` and uses weighted AM–GM on `S_sm` with weights `uᵢ² / w_sm`:
  have htail : (2 / Real.pi) * ∫ t in Ioi T, F t ≤
      I_exp T (1 + s ^ 2) + I_exp T (w_sm_lo + s ^ 2) +
        ∑ i ∈ S_sm, u i ^ 4 * Q_mbig w_sm_lo (u i) s := by
    have hw_sum : ∑ i ∈ S_sm, u i ^ 2 / w_sm = 1 := by
      rw [← Finset.sum_div]; exact div_self hwsm_pos.ne'
    have hpt : ∀ t ∈ Ioi T, F t ≤
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 +
          ∑ i ∈ S_sm, (u i ^ 2 / w_sm) * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) := by
      intro t _
      have hdrop : |∏ i : κ, Real.cos (u i * t)| ≤ ∏ i ∈ S_sm, |Real.cos (u i * t)| := by
        rw [Finset.abs_prod]
        have hsplit_p : ∏ i : κ, |Real.cos (u i * t)| =
            (∏ i ∈ B_big, |Real.cos (u i * t)|) * (∏ i ∈ Finset.univ \ B_big, |Real.cos (u i * t)|) := by
          rw [← Finset.prod_mul_prod_compl B_big (fun i => |Real.cos (u i * t)|)]
          rfl
        have hSsm_p : ∏ i ∈ S_sm, |Real.cos (u i * t)| = ∏ i ∈ Finset.univ \ B_big, |Real.cos (u i * t)| := by
          refine Finset.prod_subset (Finset.filter_subset _ _) fun i hi hi' => ?_
          have : u i = 0 := by simpa [S_sm, Finset.mem_filter, hi] using hi'
          simp [this]
        rw [hsplit_p, hSsm_p]
        have hB1 : ∏ i ∈ B_big, |Real.cos (u i * t)| ≤ 1 := by
          calc ∏ i ∈ B_big, |Real.cos (u i * t)| ≤ ∏ _i ∈ B_big, (1 : ℝ) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
            _ = 1 := Finset.prod_const_one
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) hB1
      have hamgm : ∏ i ∈ S_sm, |Real.cos (u i * t)| ≤
          ∑ i ∈ S_sm, (u i ^ 2 / w_sm) * |Real.cos (u i * t)| ^ (w_sm / u i ^ 2) := by
        have hgm := Real.geom_mean_le_arith_mean_weighted S_sm
          (fun i => u i ^ 2 / w_sm) (fun i => |Real.cos (u i * t)| ^ (w_sm / u i ^ 2))
          (fun _ _ => by positivity) hw_sum (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        have hprod_eq : ∏ i ∈ S_sm, (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2)) ^ (u i ^ 2 / w_sm) =
            ∏ i ∈ S_sm, |Real.cos (u i * t)| := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
          rw [← Real.rpow_mul (abs_nonneg _), show (w_sm / u i ^ 2) * (u i ^ 2 / w_sm) = 1 by
            field_simp [hwsm_pos.ne', hne], Real.rpow_one]
        rwa [hprod_eq] at hgm
      have hneg_prod : -∏ i : κ, Real.cos (u i * t) ≤
          ∑ i ∈ S_sm, (u i ^ 2 / w_sm) * |Real.cos (u i * t)| ^ (w_sm / u i ^ 2) :=
        ((neg_le_abs _).trans hdrop).trans hamgm
      have hdiff : Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t) ≤
          Real.exp (-(t ^ 2) / 2) + ∑ i ∈ S_sm, (u i ^ 2 / w_sm) * |Real.cos (u i * t)| ^ (w_sm / u i ^ 2) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff
        (div_nonneg (Real.exp_pos (-(s ^ 2 * t ^ 2) / 2)).le (sq_nonneg t))
      dsimp only [F]
      refine hmul.trans_eq ?_
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hint1 := integrableOn_exp_div_sq hT (by positivity : 0 < 1 + s ^ 2)
    have hint2 : ∀ i ∈ S_sm, IntegrableOn (fun t : ℝ =>
        (u i ^ 2 / w_sm) * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
          (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2))) (Ioi T) volume := fun i hi =>
      (integrableOn_Q_mbig_integrand hwsm_pos (Finset.mem_filter.mp hi).2 hs hT).const_mul _
    have hsum_int : IntegrableOn (fun t : ℝ =>
        Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 +
          ∑ i ∈ S_sm, (u i ^ 2 / w_sm) * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2))) (Ioi T) volume :=
      (hint1.add (integrable_finsetSum S_sm hint2)).congr_fun (fun _ _ => rfl) measurableSet_Ioi
    have hmono := setIntegral_mono_on (hF_int.mono_set (Ioi_subset_Ioi hT.le)) hsum_int measurableSet_Ioi hpt
    rw [integral_add hint1 (integrable_finsetSum S_sm hint2), integral_finsetSum S_sm hint2] at hmono
    have hsplit_i : ∀ i ∈ S_sm,
        (2 / Real.pi) * ∫ t in Ioi T, (u i ^ 2 / w_sm) * (Real.exp (-(s ^ 2 * t ^ 2) / 2) *
          (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) ≤
        (u i ^ 2 / w_sm) * I_exp T (w_sm_lo + s ^ 2) + u i ^ 4 * Q_mbig w_sm_lo (u i) s := by
      intro i hi
      have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos_i : 0 < |u i| := abs_pos.mpr hne
      set Ti : ℝ := Real.pi / (2 * |u i|)
      have hT_le_Ti : T ≤ Ti := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [hcap i])
      have hint_i := integrableOn_Q_mbig_integrand hwsm_pos hne hs hT
      rw [integral_const_mul]
      have hunion : Ioi T = Ioc T Ti ∪ Ioi Ti := (Ioc_union_Ioi_eq_Ioi hT_le_Ti).symm
      rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_i.mono_set Ioc_subset_Ioi_self) (hint_i.mono_set (Ioi_subset_Ioi hT_le_Ti))]
      have hp1 : ∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) *
            (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2) ≤
          ∫ t in Ioi T, Real.exp (-((w_sm + s ^ 2) * t ^ 2) / 2) / t ^ 2 := by
        have hint_ws := integrableOn_exp_div_sq hT (by positivity : 0 < w_sm + s ^ 2)
        calc ∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)
            ≤ ∫ t in Ioc T Ti, Real.exp (-((w_sm + s ^ 2) * t ^ 2) / 2) / t ^ 2 := by
              refine setIntegral_mono_on (hint_i.mono_set Ioc_subset_Ioi_self)
                (hint_ws.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
              have ht0 : 0 < t := hT.trans ht.1
              have hut : |u i * t| ≤ Real.pi / 2 := by
                rw [abs_mul, abs_of_pos ht0]
                have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u i|)).mp ht.2; linarith
              have hcos := cos_le_exp_neg_sq_div_two hut
              have hrp : |Real.cos (u i * t)| ^ (w_sm / u i ^ 2) ≤ Real.exp (-(w_sm * t ^ 2) / 2) := by
                rw [abs_of_nonneg hcos.1]
                calc Real.cos (u i * t) ^ (w_sm / u i ^ 2)
                    ≤ (Real.exp (-((u i * t) ^ 2) / 2)) ^ (w_sm / u i ^ 2) :=
                      Real.rpow_le_rpow hcos.1 hcos.2 (by positivity)
                  _ = Real.exp (-(w_sm * t ^ 2) / 2) := by rw [← Real.exp_mul]; congr 1; field_simp [hne]
              calc Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)
                  ≤ Real.exp (-(s ^ 2 * t ^ 2) / 2) * (Real.exp (-(w_sm * t ^ 2) / 2) / t ^ 2) :=
                    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrp (sq_nonneg t)) (Real.exp_pos _).le
                _ = Real.exp (-((w_sm + s ^ 2) * t ^ 2) / 2) / t ^ 2 := by
                    rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
          _ ≤ ∫ t in Ioi T, Real.exp (-((w_sm + s ^ 2) * t ^ 2) / 2) / t ^ 2 :=
              setIntegral_mono_set hint_ws
                (ae_of_all _ fun t => div_nonneg (Real.exp_pos _).le (sq_nonneg t))
                (Eventually.of_forall Ioc_subset_Ioi_self)
      have hIexp_anti : I_exp T (w_sm + s ^ 2) ≤ I_exp T (w_sm_lo + s ^ 2) :=
        I_exp_antitone_right hT (by positivity) (by linarith)
      have hQ_anti : Q_mbig w_sm (u i) s ≤ Q_mbig w_sm_lo (u i) s :=
        Q_mbig_antitone hwlo hwsm_ge hne hs
      have hQ_eq : (2 / Real.pi) * ((u i ^ 2 / w_sm) *
            ∫ t in Ioi Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) =
          u i ^ 4 * Q_mbig w_sm (u i) s := by
        unfold Q_mbig; field_simp [Real.pi_pos.ne', hwsm_pos.ne', hne]; ring
      have hp1_mul := mul_le_mul_of_nonneg_left hp1
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi) (div_nonneg (sq_nonneg (u i)) hwsm_pos.le))
      have hp1' : (2 / Real.pi) * ((u i ^ 2 / w_sm) *
            ∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) ≤
          (u i ^ 2 / w_sm) * I_exp T (w_sm_lo + s ^ 2) := by
        calc (2 / Real.pi) * ((u i ^ 2 / w_sm) *
              ∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2))
            ≤ (2 / Real.pi) * ((u i ^ 2 / w_sm) *
                ∫ t in Ioi T, Real.exp (-((w_sm + s ^ 2) * t ^ 2) / 2) / t ^ 2) := by
              rw [← mul_assoc, ← mul_assoc]; exact hp1_mul
          _ = (u i ^ 2 / w_sm) * I_exp T (w_sm + s ^ 2) := by unfold I_exp; ring
          _ ≤ (u i ^ 2 / w_sm) * I_exp T (w_sm_lo + s ^ 2) :=
              mul_le_mul_of_nonneg_left hIexp_anti (div_nonneg (sq_nonneg _) hwsm_pos.le)
      have hp2' : u i ^ 4 * Q_mbig w_sm (u i) s ≤ u i ^ 4 * Q_mbig w_sm_lo (u i) s :=
        mul_le_mul_of_nonneg_left hQ_anti (by positivity)
      linarith [show (2 / Real.pi) * ((u i ^ 2 / w_sm) *
          ((∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) +
           ∫ t in Ioi Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2))) =
          (2 / Real.pi) * ((u i ^ 2 / w_sm) *
            ∫ t in Ioc T Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) +
          (2 / Real.pi) * ((u i ^ 2 / w_sm) *
            ∫ t in Ioi Ti, Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) by ring]
    have hsum_tail : ∑ i ∈ S_sm, (2 / Real.pi) * ∫ t in Ioi T, (u i ^ 2 / w_sm) *
          (Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2)) ≤
        I_exp T (w_sm_lo + s ^ 2) + ∑ i ∈ S_sm, u i ^ 4 * Q_mbig w_sm_lo (u i) s := by
      calc ∑ i ∈ S_sm, (2 / Real.pi) * ∫ t in Ioi T, (u i ^ 2 / w_sm) *
              (Real.exp (-(s ^ 2 * t ^ 2) / 2) * (|Real.cos (u i * t)| ^ (w_sm / u i ^ 2) / t ^ 2))
          ≤ ∑ i ∈ S_sm, ((u i ^ 2 / w_sm) * I_exp T (w_sm_lo + s ^ 2) + u i ^ 4 * Q_mbig w_sm_lo (u i) s) :=
            Finset.sum_le_sum hsplit_i
        _ = (∑ i ∈ S_sm, u i ^ 2 / w_sm) * I_exp T (w_sm_lo + s ^ 2) +
              ∑ i ∈ S_sm, u i ^ 4 * Q_mbig w_sm_lo (u i) s := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = I_exp T (w_sm_lo + s ^ 2) + ∑ i ∈ S_sm, u i ^ 4 * Q_mbig w_sm_lo (u i) s := by rw [hw_sum, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    rw [mul_add, Finset.mul_sum] at hmul
    have hI1 : 2 / Real.pi * ∫ t in Ioi T, Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) / t ^ 2 =
        I_exp T (1 + s ^ 2) := rfl
    rw [hI1] at hmul
    linarith
  rw [hsplit_int, mul_add] at hf
  linarith

/-- **Witness-Driven `m-BIG` `S₄` Lower Bound (`verify_mbig_witness_arb`):**
given `F`, `c`, `w = ∑ cᵢ² > 0`, top-`m` drop set `B_big` with `w_sm_lo ≤ 1 - v_big`,
small-coordinate cap `h_sm`, and witness bound `C_cos_ub` on `I_cos(û; s') / û⁴` for
`0 < û ≤ h_sm / √w_sm_lo` (`s' = s / √w_sm_lo`):
`w² √w - c_{A,mbig} w² ≤ (M_body δ s + w_sm_lo^{-3/2} C_cos_ub) * pow_sum c 4`. -/
theorem mbig_S4_lower_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → Bool) → ℝ) (c : κ → ℝ) (B_big : Finset κ)
    {δ s w_sm_lo h_sm C_cos_ub : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hw : 0 < ∑ i : κ, c i ^ 2) (hwlo : 0 < w_sm_lo)
    (hF : ∀ y, |F y| ≤ 1)
    (hcorr : E (fun y => F y * radSum c y) = ∑ i : κ, c i ^ 2)
    (hcap : ∀ i : κ, |c i| / Real.sqrt (∑ j : κ, c j ^ 2) ≤ δ)
    (hwsm : w_sm_lo ≤ (∑ i ∈ Finset.univ \ B_big, c i ^ 2) / ∑ i : κ, c i ^ 2)
    (hsm_cap : ∀ i ∈ Finset.univ \ B_big, |c i| / Real.sqrt (∑ j : κ, c j ^ 2) ≤ h_sm)
    (hCcos : ∀ u_hat : ℝ, 0 < u_hat → u_hat ≤ h_sm / Real.sqrt w_sm_lo →
      I_cos u_hat (s / Real.sqrt w_sm_lo) / u_hat ^ 4 ≤ C_cos_ub)
    (hCcos_nn : 0 ≤ C_cos_ub) :
    let w := ∑ i : κ, c i ^ 2
    let cA := a0 * Real.sqrt (1 + s ^ 2) +
      I_exp (Real.pi / (2 * δ)) (1 + s ^ 2) + I_exp (Real.pi / (2 * δ)) (w_sm_lo + s ^ 2)
    let M_mbig := M_body δ s + w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub
    w ^ 2 * Real.sqrt w - cA * w ^ 2 ≤ M_mbig * pow_sum c 4 := by
  intro w cA M_mbig
  set sw : ℝ := Real.sqrt w
  have hsw : 0 < sw := Real.sqrt_pos.mpr hw
  have hsw2 : sw ^ 2 = w := Real.sq_sqrt hw.le
  let u : κ → ℝ := fun i => c i / sw
  have hnorm : ∑ i : κ, u i ^ 2 = 1 := by
    have h1 : ∑ i : κ, u i ^ 2 = (∑ i : κ, c i ^ 2) / w := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, hsw2]
    rw [h1]; exact div_self hw.ne'
  have hucap : ∀ i : κ, |u i| ≤ δ := fun i => by
    dsimp [u]; rw [abs_div, abs_of_pos hsw]; exact hcap i
  have hwsm_u : w_sm_lo ≤ ∑ i ∈ Finset.univ \ B_big, u i ^ 2 := by
    have h1 : ∑ i ∈ Finset.univ \ B_big, u i ^ 2 = (∑ i ∈ Finset.univ \ B_big, c i ^ 2) / w := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, hsw2]
    rwa [h1]
  have hEabs : sw ≤ E (fun y => |radSum u y|) := by
    have h1 : E (fun y => F y * radSum u y) = sw := by
      have hrew : (fun y => F y * radSum u y) = fun y => (1 / sw) * (F y * radSum c y) := by
        funext y; unfold radSum; dsimp [u]
        have : ∑ i : κ, c i / sw * sgn (y i) = (1 / sw) * ∑ i : κ, c i * sgn (y i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      rw [hrew, E_smul, hcorr, one_div_mul_eq_div]
      field_simp [hsw.ne']; linarith [hsw2]
    rw [← h1]
    exact E_mono fun y => by
      calc F y * radSum u y ≤ |F y * radSum u y| := le_abs_self _
        _ = |F y| * |radSum u y| := abs_mul _ _
        _ ≤ 1 * |radSum u y| := mul_le_mul_of_nonneg_right (hF y) (abs_nonneg _)
        _ = |radSum u y| := one_mul _
  have hmbig := mbig_fourier_bound u B_big hδ hs hwlo hnorm hucap hwsm_u
  have hbody_sum : ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), I_body (u i) s ≤
      M_body δ s * (pow_sum c 4 / w ^ 2) := by
    have hpt : ∀ i ∈ Finset.univ.filter (fun i => u i ≠ 0), I_body (u i) s ≤ M_body δ s * u i ^ 4 := by
      intro i hi
      have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
      have h1 := I_body_div_pow_four_le hne hs
      have h2 : M_body (u i) s ≤ M_body δ s := by
        unfold M_body
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg a0_pos.le (by positivity))
        have hu2 : u i ^ 2 ≤ δ ^ 2 := by rw [← sq_abs (u i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hucap i) 2
        have hu4 : u i ^ 4 ≤ δ ^ 4 := by
          rw [show u i ^ 4 = (u i ^ 2) ^ 2 by ring, show δ ^ 4 = (δ ^ 2) ^ 2 by ring]
          exact pow_le_pow_left₀ (sq_nonneg _) hu2 2
        have h1s2 : 0 < 1 + s ^ 2 := by positivity
        have ha : u i ^ 2 / (15 * (1 + s ^ 2)) ≤ δ ^ 2 / (15 * (1 + s ^ 2)) :=
          div_le_div_of_nonneg_right hu2 (by positivity)
        have hb : (15 * 43 / 10000 : ℝ) * u i ^ 4 / (1 + s ^ 2) ^ 2 ≤
            (15 * 43 / 10000 : ℝ) * δ ^ 4 / (1 + s ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu4 (by norm_num)) (by positivity)
        linarith
      exact (div_le_iff₀ (by positivity : 0 < u i ^ 4)).mp (h1.trans h2)
    calc ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), I_body (u i) s
        ≤ ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), M_body δ s * u i ^ 4 := Finset.sum_le_sum hpt
      _ = M_body δ s * ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), u i ^ 4 := (Finset.mul_sum _ _ _).symm
      _ = M_body δ s * (pow_sum c 4 / w ^ 2) := by
          congr 1
          have hfull : ∑ i ∈ Finset.univ.filter (fun i => u i ≠ 0), u i ^ 4 = ∑ i : κ, u i ^ 4 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            have : u i = 0 := by simpa using hi
            simp [this]
          rw [hfull]; unfold pow_sum; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, show sw ^ 4 = (sw ^ 2) ^ 2 by ring, hsw2]
  have hcos_sum : ∑ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0), u i ^ 4 * Q_mbig w_sm_lo (u i) s ≤
      w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub * (pow_sum c 4 / w ^ 2) := by
    have hpt : ∀ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0),
        u i ^ 4 * Q_mbig w_sm_lo (u i) s ≤ (w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub) * u i ^ 4 := by
      intro i hi
      have hi_sm : i ∈ Finset.univ \ B_big := (Finset.mem_filter.mp hi).1
      have hne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < |u i| := abs_pos.mpr hne
      have habs_le : |u i| ≤ h_sm := by dsimp [u]; rw [abs_div, abs_of_pos hsw]; exact hsm_cap i hi_sm
      have hQ_eq : Q_mbig w_sm_lo (u i) s = Q_mbig w_sm_lo |u i| s := by
        rcases le_total 0 (u i) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, Q_mbig_even]
      rw [hQ_eq, Q_mbig_rescale hwlo hpos.ne']
      have huhat_pos : 0 < |u i| / Real.sqrt w_sm_lo := div_pos hpos (Real.sqrt_pos.mpr hwlo)
      have huhat_le : |u i| / Real.sqrt w_sm_lo ≤ h_sm / Real.sqrt w_sm_lo :=
        div_le_div_of_nonneg_right habs_le (Real.sqrt_nonneg _)
      have hC := hCcos (|u i| / Real.sqrt w_sm_lo) huhat_pos huhat_le
      have hmul := mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hwlo.le (-(3 : ℝ) / 2))
      nlinarith [show 0 ≤ u i ^ 4 by positivity]
    calc ∑ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0), u i ^ 4 * Q_mbig w_sm_lo (u i) s
        ≤ ∑ i ∈ (Finset.univ \ B_big).filter (fun i => u i ≠ 0), (w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub) * u i ^ 4 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ i : κ, (w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub) * u i ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hwlo.le _) hCcos_nn) (by positivity)
      _ = w_sm_lo ^ (-(3 : ℝ) / 2) * C_cos_ub * (pow_sum c 4 / w ^ 2) := by
          rw [← Finset.mul_sum]; congr 1
          unfold pow_sum; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by dsimp [u]; rw [div_pow, show sw ^ 4 = (sw ^ 2) ^ 2 by ring, hsw2]
  have hcomb : sw - cA ≤ M_mbig * (pow_sum c 4 / w ^ 2) := by
    dsimp only [cA, M_mbig]; linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg w)
  have hw_ne : w ≠ 0 := hw.ne'
  have hR : w ^ 2 * (M_mbig * (pow_sum c 4 / w ^ 2)) = M_mbig * pow_sum c 4 := by
    field_simp [hw_ne]
  linarith

/-! ## 3. Refinement 4: Convex-Tangent Pairs on `f(u) = u^{5/2} - c_A u²` -/

/-- The Fourier lower-envelope function `f(u) = u^{5/2} - c_A u² = u² √u - c_A u²` (`u ≥ 0`). -/
noncomputable def fPow52 (c_A u : ℝ) : ℝ := u ^ 2 * Real.sqrt u - c_A * u ^ 2

/-- First derivative `f'(u) = (5/2) u √u - 2 c_A u` (`u > 0`). -/
noncomputable def fPow52_deriv (c_A u : ℝ) : ℝ := (5 / 2 : ℝ) * u * Real.sqrt u - 2 * c_A * u

/-- Second derivative `f''(u) = (15/4) √u - 2 c_A` (`u > 0`). -/
noncomputable def fPow52_deriv2 (c_A u : ℝ) : ℝ := (15 / 4 : ℝ) * Real.sqrt u - 2 * c_A

lemma fPow52_eq_rpow (c_A : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    fPow52 c_A u = u ^ ((5 : ℝ) / 2) - c_A * u ^ 2 := by
  unfold fPow52
  congr 1
  rw [show (5 : ℝ) / 2 = (2 : ℕ) + 1 / 2 by norm_num]
  rcases eq_or_lt_of_le hu with rfl | hpos
  · rw [zero_pow (by norm_num), zero_mul, Real.zero_rpow (by norm_num)]
  · rw [Real.rpow_add hpos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]

lemma hasDerivAt_fPow52 (c_A : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fPow52 c_A) (fPow52_deriv c_A u) u := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have hrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := (hasDerivAt_id u).sqrt hu.ne'
  have ht1 : HasDerivAt (fun x : ℝ => x ^ 2 * Real.sqrt x) ((5 / 2 : ℝ) * u * Real.sqrt u) u := by
    refine (hsq.mul hrt).congr_deriv ?_
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hsu2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
    field_simp [hsu.ne']
    nlinarith [hsu2]
  have ht2 : HasDerivAt (fun x : ℝ => c_A * x ^ 2) (2 * c_A * u) u := by
    refine (hsq.const_mul c_A).congr_deriv ?_; ring
  exact (ht1.sub ht2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

lemma hasDerivAt_fPow52_deriv (c_A : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fPow52_deriv c_A) (fPow52_deriv2 c_A u) u := by
  have hrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := (hasDerivAt_id u).sqrt hu.ne'
  have ht1 : HasDerivAt (fun x : ℝ => (5 / 2 : ℝ) * x * Real.sqrt x) ((15 / 4 : ℝ) * Real.sqrt u) u := by
    have hlin : HasDerivAt (fun x : ℝ => (5 / 2 : ℝ) * x) (5 / 2) u := by
      simpa using (hasDerivAt_id u).const_mul (5 / 2 : ℝ)
    refine (hlin.mul hrt).congr_deriv ?_
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hsu2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
    field_simp [hsu.ne']; nlinarith [hsu2]
  have ht2 : HasDerivAt (fun x : ℝ => 2 * c_A * x) (2 * c_A) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * c_A)
  exact (ht1.sub ht2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

lemma monotoneOn_fPow52_deriv {c_A u_lo : ℝ} (hu : 0 < u_lo)
    (hconv : 2 * c_A ≤ (15 / 4 : ℝ) * Real.sqrt u_lo) :
    MonotoneOn (fPow52_deriv c_A) (Ici u_lo) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici u_lo)
    (fun x hx => (hasDerivAt_fPow52_deriv c_A (hu.trans_le hx)).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      exact (hasDerivAt_fPow52_deriv c_A (hu.trans hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hasDerivAt_fPow52_deriv c_A (hu.trans hx)).deriv]
      unfold fPow52_deriv2
      have hrt : Real.sqrt u_lo ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.le
      linarith)

/-- Convexity of `f(u) = u^{5/2} - c_A u²` on `[u_lo, ∞)` whenever `(15/4) √u_lo ≥ 2 c_A`. -/
theorem convexOn_fPow52 {c_A u_lo : ℝ} (hu : 0 < u_lo)
    (hconv : 2 * c_A ≤ (15 / 4 : ℝ) * Real.sqrt u_lo) :
    ConvexOn ℝ (Ici u_lo) (fPow52 c_A) := by
  have hmono := monotoneOn_fPow52_deriv hu hconv
  have hd_mono : MonotoneOn (deriv (fPow52 c_A)) (interior (Ici u_lo)) := by
    intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    rw [(hasDerivAt_fPow52 c_A (hu.trans hx)).deriv, (hasDerivAt_fPow52 c_A (hu.trans hy)).deriv]
    exact hmono (mem_Ici.mpr (mem_Ioi.mp hx).le) (mem_Ici.mpr (mem_Ioi.mp hy).le) hxy
  exact hd_mono.convexOn_of_deriv (convex_Ici u_lo)
    (fun x hx => (hasDerivAt_fPow52 c_A (hu.trans_le hx)).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      exact (hasDerivAt_fPow52 c_A (hu.trans hx)).differentiableAt.differentiableWithinAt)

/-- Supporting tangent lower bound `f(u₀) + f'(u₀)(u - u₀) ≤ f(u)` for all `u, u₀ ≥ u_lo`. -/
theorem fPow52_tangent_le {c_A u_lo u₀ u : ℝ} (hu_lo : 0 < u_lo)
    (hconv : 2 * c_A ≤ (15 / 4 : ℝ) * Real.sqrt u_lo) (hu₀ : u_lo ≤ u₀) (hu : u_lo ≤ u) :
    fPow52 c_A u₀ + fPow52_deriv c_A u₀ * (u - u₀) ≤ fPow52 c_A u := by
  have hmono := monotoneOn_fPow52_deriv hu_lo hconv
  rcases eq_or_ne u u₀ with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fPow52 c_A) (fPow52_deriv c_A) hlt
        (fun y hy => (hasDerivAt_fPow52 c_A (hu_lo.trans_le (hu.trans hy.1))).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_fPow52 c_A (hu_lo.trans_le (hu.trans hy.1.le)))
      have hdc : fPow52_deriv c_A c ≤ fPow52_deriv c_A u₀ := hmono (hu.trans hc.1.le) hu₀ hc.2.le
      have hmul : fPow52 c_A u₀ - fPow52 c_A u = fPow52_deriv c_A c * (u₀ - u) := by
        have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hmv; linarith
      nlinarith
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fPow52 c_A) (fPow52_deriv c_A) hgt
        (fun y hy => (hasDerivAt_fPow52 c_A (hu_lo.trans_le (hu₀.trans hy.1))).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_fPow52 c_A (hu_lo.trans_le (hu₀.trans hy.1.le)))
      have hdc : fPow52_deriv c_A u₀ ≤ fPow52_deriv c_A c := hmono hu₀ (hu₀.trans hc.1.le) hc.1.le
      have hmul : fPow52 c_A u - fPow52 c_A u₀ = fPow52_deriv c_A c * (u - u₀) := by
        have := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hmv; linarith
      nlinarith

/-- **Symmetric Convex-Tangent Pair (Section 4.2, item (4), eq. (1799)):**
for ALL `w ≥ w_lo` and `|Δ| ∈ [D_0, D_1]` (with `0 ≤ D_0 ≤ D_1`, `0 < u_lo ≤ w_lo - D_1`,
and `(15/4) √u_lo ≥ 2 c_A`):
`f(w + Δ) + f(w - Δ) ≥ f(w_lo + D_0) + f(w_lo - D_0) + (f'(w_lo + D_0) + f'(w_lo - D_0)) (w - w_lo)`. -/
theorem convex_tangent_pair_sym {c_A u_lo w_lo D₀ D₁ w Δ : ℝ}
    (hu_lo : 0 < u_lo) (hD0 : 0 ≤ D₀) (hD01 : D₀ ≤ D₁) (humin : u_lo ≤ w_lo - D₁)
    (hconv : 2 * c_A ≤ (15 / 4 : ℝ) * Real.sqrt u_lo)
    (hw : w_lo ≤ w) (hΔ0 : D₀ ≤ |Δ|) (hΔ1 : |Δ| ≤ D₁) :
    fPow52 c_A (w_lo + D₀) + fPow52 c_A (w_lo - D₀) +
      (fPow52_deriv c_A (w_lo + D₀) + fPow52_deriv c_A (w_lo - D₀)) * (w - w_lo) ≤
      fPow52 c_A (w + Δ) + fPow52 c_A (w - Δ) := by
  have hsym : fPow52 c_A (w + Δ) + fPow52 c_A (w - Δ) =
      fPow52 c_A (w + |Δ|) + fPow52 c_A (w - |Δ|) := by
    rcases le_total 0 Δ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]
  rw [hsym]
  have hp := fPow52_tangent_le hu_lo hconv (u₀ := w_lo + D₀) (u := w + |Δ|) (by linarith) (by linarith)
  have hm := fPow52_tangent_le hu_lo hconv (u₀ := w_lo - D₀) (u := w - |Δ|) (by linarith) (by linarith)
  have hmono := monotoneOn_fPow52_deriv hu_lo hconv (by linarith : u_lo ≤ w_lo - D₀)
    (by linarith : u_lo ≤ w_lo + D₀) (by linarith)
  have hΔ_term : 0 ≤ (fPow52_deriv c_A (w_lo + D₀) - fPow52_deriv c_A (w_lo - D₀)) * (|Δ| - D₀) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- **Asymmetric Convex-Tangent Pair (`_verify_convex_pair_from_params_arb`, line 2545):**
supports distinct `(c_{A,+}, M_+)` and `(c_{A,-}, M_-)` with arbitrary expansion point `D_s ∈ [D_0, D_1]`
and holds uniformly for ALL `w ≥ w_lo` and `Δ ∈ [D_0, D_1]`. -/
theorem convex_tangent_pair_asym {w_lo D₀ D₁ D_s cAp Mp cAm Mm w Δ : ℝ}
    (hDs0 : D₀ ≤ D_s) (hDs1 : D_s ≤ D₁)
    (hMp : 0 < Mp) (hMm : 0 < Mm)
    (hwp_pos : 0 < w_lo + D₀) (hwm_pos : 0 < w_lo - D₁)
    (hconv_p : 2 * cAp ≤ (15 / 4 : ℝ) * Real.sqrt (w_lo + D₀))
    (hconv_m : 2 * cAm ≤ (15 / 4 : ℝ) * Real.sqrt (w_lo - D₁))
    (hw : w_lo ≤ w) (hΔ0 : D₀ ≤ Δ) (hΔ1 : Δ ≤ D₁) :
    let up := w_lo + D_s
    let um := w_lo - D_s
    let sp := fPow52_deriv cAp up / Mp
    let sm := fPow52_deriv cAm um / Mm
    let sd := sp - sm
    let d_min := min (sd * (D₀ - D_s)) (sd * (D₁ - D_s))
    let L₀ := fPow52 cAp up / Mp + fPow52 cAm um / Mm + d_min
    let Sw := sp + sm
    L₀ + Sw * (w - w_lo) ≤ fPow52 cAp (w + Δ) / Mp + fPow52 cAm (w - Δ) / Mm := by
  intro up um sp sm sd d_min L₀ Sw
  have hp := div_le_div_of_nonneg_right
    (fPow52_tangent_le hwp_pos hconv_p (u₀ := up) (u := w + Δ) (by dsimp [up]; linarith) (by linarith)) hMp.le
  have hm := div_le_div_of_nonneg_right
    (fPow52_tangent_le hwm_pos hconv_m (u₀ := um) (u := w - Δ) (by dsimp [um]; linarith) (by linarith)) hMm.le
  have hd_le : d_min ≤ sd * (Δ - D_s) := by
    rcases le_total 0 sd with hsd | hsd
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by linarith) hsd)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (by linarith) hsd)
  have halg : fPow52 cAp up / Mp + fPow52 cAm um / Mm + sd * (Δ - D_s) + Sw * (w - w_lo) =
      (fPow52 cAp up + fPow52_deriv cAp up * (w + Δ - up)) / Mp +
      (fPow52 cAm um + fPow52_deriv cAm um * (w - Δ - um)) / Mm := by
    dsimp only [up, um, sp, sm, sd, Sw]; field_simp [hMp.ne', hMm.ne']; ring
  dsimp only [L₀]; linarith

/-! ## 4. Refinement 5: 5-Vertex Polygon, `g_loc = m + 1` Cancellation, and 2D Plane Fitting -/

/-- **5-Vertex Polygon Maximization (`_poly_max_linear_arb`, Section 4.2, item (5)):**
on `P = {(x̃, Δw) : x_a ≤ x̃ ≤ x_b, 0 ≤ Δw ≤ min(Δw_max, x̃)}`, every affine objective
`L(x̃, Δw) = c_0 + c_x (x̃ - x_a) + c_y Δw` attains its maximum at one of the at most 5 vertices:
`(x_a, 0)`, `(x_b, 0)`, `(x_a, min(x_a, Δw_max))`, `(x_b, min(x_b, Δw_max))`,
and (when `x_a < Δw_max < x_b`) `(Δw_max, Δw_max)`. -/
theorem poly5_max_linear {x_a x_b dw_max c₀ c_x c_y x_tilde dw : ℝ}
    (hxab : x_a ≤ x_b)
    (hx_lo : x_a ≤ x_tilde) (hx_hi : x_tilde ≤ x_b)
    (hdw0 : 0 ≤ dw) (hdw_hi : dw ≤ min dw_max x_tilde) :
    let L : ℝ → ℝ → ℝ := fun x y => c₀ + c_x * (x - x_a) + c_y * y
    L x_tilde dw ≤
      max (L x_a 0)
        (max (L x_b 0)
          (max (L x_a (min x_a dw_max))
            (max (L x_b (min x_b dw_max))
              (if x_a < dw_max ∧ dw_max < x_b then L dw_max dw_max else L x_a 0)))) := by
  intro L
  have h1d : ∀ {a b t α β : ℝ}, a ≤ t → t ≤ b → α + β * t ≤ max (α + β * a) (α + β * b) := by
    intro a b t α β hat htb
    rcases le_total 0 β with hβ | hβ
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  rcases le_total c_y 0 with hcy | hcy
  · -- `c_y ≤ 0`: maximize at `dw = 0`, then `x_tilde ∈ [x_a, x_b]`:
    have h0 : L x_tilde dw ≤ L x_tilde 0 := by dsimp [L]; nlinarith
    have hx : L x_tilde 0 ≤ max (L x_a 0) (L x_b 0) := by
      have h := h1d hx_lo hx_hi (α := c₀ - c_x * x_a) (β := c_x)
      dsimp [L]; simp only [mul_zero, add_zero, sub_self]
      have hL : c₀ + c_x * (x_tilde - x_a) = (c₀ - c_x * x_a) + c_x * x_tilde := by ring
      have hA : c₀ = (c₀ - c_x * x_a) + c_x * x_a := by ring
      have hB : c₀ + c_x * (x_b - x_a) = (c₀ - c_x * x_a) + c_x * x_b := by ring
      linarith [le_max_left (c₀ - c_x * x_a + c_x * x_a) (c₀ - c_x * x_a + c_x * x_b),
        le_max_right (c₀ - c_x * x_a + c_x * x_a) (c₀ - c_x * x_a + c_x * x_b),
        show max (c₀ - c_x * x_a + c_x * x_a) (c₀ - c_x * x_a + c_x * x_b) =
          max c₀ (c₀ + c_x * (x_b - x_a)) by rw [← hA, ← hB]]
    exact (h0.trans hx).trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
  · -- `0 ≤ c_y`: maximize at `dw = min x_tilde dw_max`:
    have htop : L x_tilde dw ≤ L x_tilde (min x_tilde dw_max) := by
      dsimp [L]; rw [min_comm]; nlinarith
    have hupper : L x_tilde (min x_tilde dw_max) ≤
        max (L x_a (min x_a dw_max))
          (max (L x_b (min x_b dw_max))
            (if x_a < dw_max ∧ dw_max < x_b then L dw_max dw_max else L x_a 0)) := by
      rcases le_or_gt dw_max x_a with h1 | h1
      · -- `dw_max ≤ x_a ≤ x_tilde ≤ x_b`: upper boundary is `y = dw_max`:
        have hmin_t : min x_tilde dw_max = dw_max := min_eq_right (h1.trans hx_lo)
        have hmin_a : min x_a dw_max = dw_max := min_eq_right h1
        have hmin_b : min x_b dw_max = dw_max := min_eq_right (h1.trans hxab)
        rw [hmin_t, hmin_a, hmin_b]
        have h := h1d hx_lo hx_hi (α := c₀ - c_x * x_a + c_y * dw_max) (β := c_x)
        have hL : (c₀ - c_x * x_a + c_y * dw_max) + c_x * x_tilde = L x_tilde dw_max := by dsimp [L]; ring
        have hA : (c₀ - c_x * x_a + c_y * dw_max) + c_x * x_a = L x_a dw_max := by dsimp [L]; ring
        have hB : (c₀ - c_x * x_a + c_y * dw_max) + c_x * x_b = L x_b dw_max := by dsimp [L]; ring
        rw [hL, hA, hB] at h
        exact h.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
      · rcases le_or_gt x_b dw_max with h2 | h2
        · -- `x_a ≤ x_tilde ≤ x_b ≤ dw_max`: upper boundary is `y = x`:
          have hmin_t : min x_tilde dw_max = x_tilde := min_eq_left (hx_hi.trans h2)
          have hmin_a : min x_a dw_max = x_a := min_eq_left (hxab.trans h2)
          have hmin_b : min x_b dw_max = x_b := min_eq_left h2
          rw [hmin_t, hmin_a, hmin_b]
          have h := h1d hx_lo hx_hi (α := c₀ - c_x * x_a) (β := c_x + c_y)
          have hL : (c₀ - c_x * x_a) + (c_x + c_y) * x_tilde = L x_tilde x_tilde := by dsimp [L]; ring
          have hA : (c₀ - c_x * x_a) + (c_x + c_y) * x_a = L x_a x_a := by dsimp [L]; ring
          have hB : (c₀ - c_x * x_a) + (c_x + c_y) * x_b = L x_b x_b := by dsimp [L]; ring
          rw [hL, hA, hB] at h
          exact h.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
        · -- `x_a < dw_max < x_b`: split at the corner `(dw_max, dw_max)`!
          rw [if_pos ⟨h1, h2⟩, min_eq_left h1.le, min_eq_right h2.le]
          rcases le_or_gt x_tilde dw_max with hL_side | hR_side
          · rw [min_eq_left hL_side]
            have h := h1d hx_lo hL_side (α := c₀ - c_x * x_a) (β := c_x + c_y)
            have hL : (c₀ - c_x * x_a) + (c_x + c_y) * x_tilde = L x_tilde x_tilde := by dsimp [L]; ring
            have hA : (c₀ - c_x * x_a) + (c_x + c_y) * x_a = L x_a x_a := by dsimp [L]; ring
            have hC : (c₀ - c_x * x_a) + (c_x + c_y) * dw_max = L dw_max dw_max := by dsimp [L]; ring
            rw [hL, hA, hC] at h
            exact h.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))
          · rw [min_eq_right hR_side.le]
            have h := h1d hR_side.le hx_hi (α := c₀ - c_x * x_a + c_y * dw_max) (β := c_x)
            have hL : (c₀ - c_x * x_a + c_y * dw_max) + c_x * x_tilde = L x_tilde dw_max := by dsimp [L]; ring
            have hC : (c₀ - c_x * x_a + c_y * dw_max) + c_x * dw_max = L dw_max dw_max := by dsimp [L]; ring
            have hB : (c₀ - c_x * x_a + c_y * dw_max) + c_x * x_b = L x_b dw_max := by dsimp [L]; ring
            rw [hL, hC, hB] at h
            exact h.trans (max_le (le_max_of_le_right (le_max_right _ _)) (le_max_of_le_right (le_max_left _ _)))
    exact (htop.trans hupper).trans (le_max_of_le_right (le_max_of_le_right le_rfl))

/-- **Exact `g_loc = m + 1` Cancellation Identity (Section 4.2, eq. (1819)):**
setting `Δw₀ = (β² + v) - (B_-² + V_-)` and `x̃ = W₁(d) + Δw₀`,
`m W₁(d) - 2 S₄(c) + (m + 1) Δw₀ = m x̃ - 2 S₄(c) + Δw₀`. -/
theorem g_loc_cancellation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (B_lo V_lo m : ℝ) :
    let dw₀ := (S.β ^ 2 + S.v) - (B_lo ^ 2 + V_lo)
    let x_tilde := S.W1d + dw₀
    m * S.W1d - 2 * S.S4c + (m + 1) * dw₀ = m * x_tilde - 2 * S.S4c + dw₀ := by
  intro dw₀ x_tilde
  dsimp only [x_tilde]; ring

/-- Linearized `(β, v)`-tilt corollary of `g_loc = m + 1` cancellation:
since `Δw₀ ≥ 2 B_- (β - B_-) + (v - V_-)`, for `m + 1 ≥ 0`:
`m W₁(d) - 2 S₄(c) + (m + 1) (2 B_- (β - B_-) + (v - V_-)) ≤ m x̃ - 2 S₄(c) + Δw₀`. -/
theorem g_loc_cancellation_linearized {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {B_lo V_lo m : ℝ} (hm : 0 ≤ m + 1) :
    let dw₀ := (S.β ^ 2 + S.v) - (B_lo ^ 2 + V_lo)
    let x_tilde := S.W1d + dw₀
    m * S.W1d - 2 * S.S4c + (m + 1) * (2 * B_lo * (S.β - B_lo) + (S.v - V_lo)) ≤
      m * x_tilde - 2 * S.S4c + dw₀ := by
  intro dw₀ x_tilde
  have hsq : 2 * B_lo * (S.β - B_lo) + (S.v - V_lo) ≤ dw₀ := by
    dsimp only [dw₀]; nlinarith [sq_nonneg (S.β - B_lo)]
  have hmul := mul_le_mul_of_nonneg_left hsq hm
  linarith [g_loc_cancellation S B_lo V_lo m]

/-- A 2D box sub-cell `[b_lo, b_hi] × [v_lo, v_hi]` with a local affine upper bound
`(U_loc, g_B_loc, g_V_loc)`. -/
structure SubCellBound where
  b_lo : ℝ
  b_hi : ℝ
  v_lo : ℝ
  v_hi : ℝ
  U_loc : ℝ
  g_B_loc : ℝ
  g_V_loc : ℝ

/-- **Single-Cell 2D Plane Re-Tilting Soundness (`_fit_2d_plane_exact_q`, Section 4.2, eq. (1829)):**
from a local bound `F(β, v) + g_{B,loc}(β - b_lo) + g_{V,loc}(v - v_lo) ≤ U_loc` on
`[b_lo, b_hi] × [v_lo, v_hi]`, any global tilt `(g_B, g_V)` anchored at `(B_lo, V_lo)` satisfies:
`F(β, v) + g_B (β - B_lo) + g_V (v - V_lo) ≤ U_loc + g_B(b_lo - B_lo) + g_V(v_lo - V_lo) + (g_B - g_{B,loc})_+ (b_hi - b_lo) + (g_V - g_{V,loc})_+ (v_hi - v_lo)`. -/
theorem fit_2d_plane_cell_le {F : ℝ → ℝ → ℝ} (C : SubCellBound) {B_lo V_lo g_B g_V β v : ℝ}
    (hb_lo : C.b_lo ≤ β) (hb_hi : β ≤ C.b_hi) (hv_lo : C.v_lo ≤ v) (hv_hi : v ≤ C.v_hi)
    (hloc : F β v + C.g_B_loc * (β - C.b_lo) + C.g_V_loc * (v - C.v_lo) ≤ C.U_loc) :
    F β v + g_B * (β - B_lo) + g_V * (v - V_lo) ≤
      C.U_loc + g_B * (C.b_lo - B_lo) + g_V * (C.v_lo - V_lo) +
        posPart (g_B - C.g_B_loc) * (C.b_hi - C.b_lo) +
        posPart (g_V - C.g_V_loc) * (C.v_hi - C.v_lo) := by
  have hB : (g_B - C.g_B_loc) * (β - C.b_lo) ≤ posPart (g_B - C.g_B_loc) * (C.b_hi - C.b_lo) := by
    calc (g_B - C.g_B_loc) * (β - C.b_lo)
        ≤ posPart (g_B - C.g_B_loc) * (β - C.b_lo) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ posPart (g_B - C.g_B_loc) * (C.b_hi - C.b_lo) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
  have hV : (g_V - C.g_V_loc) * (v - C.v_lo) ≤ posPart (g_V - C.g_V_loc) * (C.v_hi - C.v_lo) := by
    calc (g_V - C.g_V_loc) * (v - C.v_lo)
        ≤ posPart (g_V - C.g_V_loc) * (v - C.v_lo) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ posPart (g_V - C.g_V_loc) * (C.v_hi - C.v_lo) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
  linarith

/-- **Global 2D Plane Fitting Soundness across Adaptive Sub-Cells (`_fit_2d_plane_exact_q`):**
if `(β, v)` belongs to some surviving sub-cell `k` (all excluded sub-cells being vacuously
contradictory), and each surviving sub-cell `k` has a local witness `C k` whose re-tilted upper
bound is `≤ U`, then `F(β, v) + g_B (β - B_lo) + g_V (v - V_lo) ≤ U`. -/
theorem fit_2d_plane_sound {ι : Type*} {F : ℝ → ℝ → ℝ} (cells : ι → SubCellBound)
    {B_lo V_lo g_B g_V U β v : ℝ}
    (hcover : ∃ k : ι,
      (cells k).b_lo ≤ β ∧ β ≤ (cells k).b_hi ∧
      (cells k).v_lo ≤ v ∧ v ≤ (cells k).v_hi)
    (hloc : ∀ k : ι,
      (cells k).b_lo ≤ β → β ≤ (cells k).b_hi →
      (cells k).v_lo ≤ v → v ≤ (cells k).v_hi →
      F β v + (cells k).g_B_loc * (β - (cells k).b_lo) +
        (cells k).g_V_loc * (v - (cells k).v_lo) ≤ (cells k).U_loc)
    (hU : ∀ k : ι,
      (cells k).U_loc + g_B * ((cells k).b_lo - B_lo) + g_V * ((cells k).v_lo - V_lo) +
        posPart (g_B - (cells k).g_B_loc) * ((cells k).b_hi - (cells k).b_lo) +
        posPart (g_V - (cells k).g_V_loc) * ((cells k).v_hi - (cells k).v_lo) ≤ U) :
    F β v + g_B * (β - B_lo) + g_V * (v - V_lo) ≤ U := by
  obtain ⟨k, hb1, hb2, hv1, hv2⟩ := hcover
  exact (fit_2d_plane_cell_le (cells k) hb1 hb2 hv1 hv2 (hloc k hb1 hb2 hv1 hv2)).trans (hU k)

end YuQ9.Fourier


