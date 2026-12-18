-- Prove2me | Definitions.hex_79.hex_ae.Def_YuQ9_Ell_SOSChannelSound
-- name    : YuQ9_Ell_SOSChannelSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T11:24:54.229171+00:00
-- url     : https://prove2.me/theorems/79aee919-c696-5ccf-856b-069f22126467
-- title:
--   YuQ9.Ell.SOSChannelSound: verbatim lift of upstream YuQ9/Ell/SOSChannelSound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Ell/SOSChannelSound.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 45 public constants, 63 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1940-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_4e.hex_f1.Def_YuQ9_E710
import Definitions.hex_29.hex_d5.Def_YuQ9_E805a
import Definitions.hex_81.hex_e1.Def_YuQ9_E806
import Definitions.hex_e3.hex_0b.Def_YuQ9_E807
import Definitions.hex_c6.hex_a6.Def_YuQ9_Ell_SOSChannelEval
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
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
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
import Mathlib.Data.Fintype.Fin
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
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.WithTop

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Ell.SOSChannelSound`: Soundness of Multi-Atom & Multi-Channel 4D SOS Bounds

Proves complete soundness of the pure-kernel checker `YuQ9.Ell.SOSChannelEval` against
`YuQ9.Ell.Defs` and `YuQ9.Ell.Tensor`:

1. **Dihedral & Multi-Atom Closure of `TwoPointValid`:**
   - `twoPointValid_frechetPhi`: Fréchet lower bound `max 0 (a + b - 1)`.
   - `TwoPointValid.max`, `TwoPointValid.swap`, `TwoPointValid.dual`, `TwoPointValid.sym4`.
   - `twoPointValid_envelopePhi`: pointwise `max` of all 4 dihedral copies of arbitrary lists of
     certified `PolySOSCertKron` and `SqrtSOSCertKron` atoms plus the Fréchet floor.
2. **Exact 1D & 2D de Casteljau Bernstein Soundness:**
   - `atomLowerPoly1D_sound`: unified soundness across all 10 `AtomRef` orientations and 3 `VarMode`s.
   - `U_Phi_le_of_checkU1DEnv`: soundness of piecewise multi-atom 1D verification.
   - `U_branch_le_of_checkBranchSliced`: soundness of universal `β`-sliced 1D branch verification.
   - `checkPoly2DNonnegIcc_sound` & `U_branch_le_of_checkBranch2DPoly`: soundness of exact 2D
     bivariate de Casteljau Bernstein verification via Fubini column reduction to `PolySOS`.
3. **Complete 5-Channel Interior Cover Theorems (`b`, `1 - b`, `u`, `v`, and 4-hinge `f`):**
   - `lorenz_channel_b_of_SOS`, `lorenz_channel_one_sub_b_of_SOS`,
   - `lorenz_channel_u_of_SOS`, `lorenz_channel_v_of_SOS`,
   - `lorenz_channel_f_of_SOS` (connecting directly to `YuQ9.Ell.lorenz_f_channel_four_hinge`).
-/

namespace YuQ9.Ell

open Set Finset
open YuQ9.Ell.PolySOSEval YuQ9.Ell.SqrtIdealSOSEval YuQ9.Ell.SOSChannelEval

/-! ## 1. `QVal` and Sqrt-Enclosure Soundness -/

/-- Real value `num / den` of a `QVal`. -/
noncomputable def evalQVal (q : QVal) : ℝ :=
  (q.num : ℝ) / (q.den : ℝ)

lemma qValid_pos {q : QVal} (h : qValid q = true) : (0 : ℝ) < (q.den : ℝ) := by
  exact_mod_cast (blt_eq_true_iff _ _).mp h

lemma qNonneg_sound {q : QVal} (h : qNonneg q = true) :
    qValid q = true ∧ 0 ≤ evalQVal q := by
  obtain ⟨hv, hn⟩ := (band_eq_true_iff _ _).mp h
  refine ⟨hv, div_nonneg (intNonneg_sound hn) (qValid_pos hv).le⟩

lemma qLe_sound {a b : QVal} (h : qLe a b = true) :
    qValid a = true ∧ qValid b = true ∧ evalQVal a ≤ evalQVal b := by
  obtain ⟨ha, hrest⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hb, hle⟩ := (band_eq_true_iff _ _).mp hrest
  have ha_pos := qValid_pos ha
  have hb_pos := qValid_pos hb
  have hint : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) := by
    have h0 := intLe_sound hle
    simp only [Int.cast_mul] at h0
    exact h0
  refine ⟨ha, hb, ?_⟩
  unfold evalQVal
  rwa [div_le_div_iff₀ ha_pos hb_pos]

lemma qEq_sound {a b : QVal} (h : qEq a b = true) :
    qValid a = true ∧ qValid b = true ∧ evalQVal a = evalQVal b := by
  obtain ⟨ha, hrest⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hb, heq⟩ := (band_eq_true_iff _ _).mp hrest
  have ha_pos := qValid_pos ha
  have hb_pos := qValid_pos hb
  have hint : (a.num : ℝ) * (b.den : ℝ) = (b.num : ℝ) * (a.den : ℝ) := by
    have h0 := congrArg (Int.cast (R := ℝ)) (intEq_sound heq)
    simp only [Int.cast_mul] at h0
    exact h0
  refine ⟨ha, hb, ?_⟩
  unfold evalQVal
  rwa [div_eq_div_iff ha_pos.ne' hb_pos.ne']

lemma checkSqrtEnc_sound {xNum : Int} {xDen : Nat} {cLo cHi : Int} {cDen : Nat}
    (h : checkSqrtEnc xNum xDen cLo cHi cDen = true) :
    (0 : ℝ) < (xDen : ℝ) ∧ (0 : ℝ) < (cDen : ℝ) ∧
    (0 : ℝ) ≤ (cLo : ℝ) / (cDen : ℝ) ∧
    (cLo : ℝ) / (cDen : ℝ) ≤ Real.sqrt ((xNum : ℝ) / (xDen : ℝ)) ∧
    Real.sqrt ((xNum : ℝ) / (xDen : ℝ)) ≤ (cHi : ℝ) / (cDen : ℝ) := by
  unfold checkSqrtEnc at h
  dsimp only at h
  obtain ⟨hxD, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hcD, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hx0, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hc0, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hle, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hlo, hhi⟩ := (band_eq_true_iff _ _).mp h
  have hxD_pos : (0 : ℝ) < (xDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hxD
  have hcD_pos : (0 : ℝ) < (cDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hcD
  have hc0' : (0 : ℝ) ≤ (cLo : ℝ) := intNonneg_sound hc0
  have hle' : (cLo : ℝ) ≤ (cHi : ℝ) := intLe_sound hle
  have hcHi0' : (0 : ℝ) ≤ (cHi : ℝ) := le_trans hc0' hle'
  have hlo' : (cLo : ℝ) * (cLo : ℝ) * (xDen : ℝ) ≤ (xNum : ℝ) * ((cDen : ℝ) * (cDen : ℝ)) := by
    have := intLe_sound hlo; simp only [Int.cast_mul] at this; exact this
  have hhi' : (xNum : ℝ) * ((cDen : ℝ) * (cDen : ℝ)) ≤ (cHi : ℝ) * (cHi : ℝ) * (xDen : ℝ) := by
    have := intLe_sound hhi; simp only [Int.cast_mul] at this; exact this
  have hsq_lo : ((cLo : ℝ) / (cDen : ℝ)) ^ 2 ≤ (xNum : ℝ) / (xDen : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hxD_pos]; nlinarith
  have hsq_hi : (xNum : ℝ) / (xDen : ℝ) ≤ ((cHi : ℝ) / (cDen : ℝ)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hxD_pos (by positivity)]; nlinarith
  refine ⟨hxD_pos, hcD_pos, div_nonneg hc0' hcD_pos.le, ?_, ?_⟩
  · exact (Real.le_sqrt (div_nonneg hc0' hcD_pos.le) (div_nonneg (intNonneg_sound hx0) hxD_pos.le)).mpr hsq_lo
  · exact (Real.sqrt_le_left (div_nonneg hcHi0' hcD_pos.le)).mpr hsq_hi

lemma checkSqrtIccEnc_sound {aLo aHi : Int} {segDen : Nat} {vLo vHi : Int} {vDen : Nat}
    (h : checkSqrtIccEnc aLo aHi segDen vLo vHi vDen = true) :
    (0 : ℝ) < (segDen : ℝ) ∧ (0 : ℝ) < (vDen : ℝ) ∧
    (0 : ℝ) ≤ (vLo : ℝ) / (vDen : ℝ) ∧ vLo < vHi ∧
    ∀ α ∈ Icc ((aLo : ℝ) / (segDen : ℝ)) ((aHi : ℝ) / (segDen : ℝ)),
      Real.sqrt α ∈ Icc ((vLo : ℝ) / (vDen : ℝ)) ((vHi : ℝ) / (vDen : ℝ)) := by
  unfold checkSqrtIccEnc at h
  dsimp only at h
  obtain ⟨hsD, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hvD, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨ha0, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hale, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hv0, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hvlt, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hlo, hhi⟩ := (band_eq_true_iff _ _).mp h
  have hsD_pos : (0 : ℝ) < (segDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hsD
  have hvD_pos : (0 : ℝ) < (vDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hvD
  have hv0' : (0 : ℝ) ≤ (vLo : ℝ) := intNonneg_sound hv0
  have hvlt_r : (vLo : ℝ) < (vHi : ℝ) := intLt_sound hvlt
  have hvlt_i : vLo < vHi := by exact_mod_cast hvlt_r
  have hvHi0' : (0 : ℝ) ≤ (vHi : ℝ) := le_trans hv0' hvlt_r.le
  have hlo' : (vLo : ℝ) * (vLo : ℝ) * (segDen : ℝ) ≤ (aLo : ℝ) * ((vDen : ℝ) * (vDen : ℝ)) := by
    have := intLe_sound hlo; simp only [Int.cast_mul] at this; exact this
  have hhi' : (aHi : ℝ) * ((vDen : ℝ) * (vDen : ℝ)) ≤ (vHi : ℝ) * (vHi : ℝ) * (segDen : ℝ) := by
    have := intLe_sound hhi; simp only [Int.cast_mul] at this; exact this
  have hsq_lo : ((vLo : ℝ) / (vDen : ℝ)) ^ 2 ≤ (aLo : ℝ) / (segDen : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hsD_pos]; nlinarith
  have hsq_hi : (aHi : ℝ) / (segDen : ℝ) ≤ ((vHi : ℝ) / (vDen : ℝ)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hsD_pos (by positivity)]; nlinarith
  refine ⟨hsD_pos, hvD_pos, div_nonneg hv0' hvD_pos.le, hvlt_i, fun α hα => ?_⟩
  have hα0 : 0 ≤ α := le_trans (div_nonneg (intNonneg_sound ha0) hsD_pos.le) hα.1
  constructor
  · exact (Real.le_sqrt (div_nonneg hv0' hvD_pos.le) hα0).mpr (le_trans hsq_lo hα.1)
  · exact (Real.sqrt_le_left (div_nonneg hvHi0' hvD_pos.le)).mpr (le_trans hα.2 hsq_hi)

/-! ## 2. Dihedral & Multi-Atom Closure of `TwoPointValid` -/

/-- Fréchet lower bound `max 0 (a + b - 1)`. -/
def frechetPhi (a b : ℝ) : ℝ := max 0 (a + b - 1)

/-- Dual (complement) reflection `max 0 (a + b - 1 + Φ(1 - a, 1 - b))`. -/
def dualPhi (Φ : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ := max 0 (a + b - 1 + Φ (1 - a) (1 - b))

/-- 4-fold dihedral symmetrization of `Φ` (`orig`, `swap`, `dual`, `dualSwap`). -/
def sym4Phi (Φ : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  max (max (Φ a b) (Φ b a)) (max (dualPhi Φ a b) (dualPhi Φ b a))

/-- Pointwise maximum of a list of 2-point functions over a base function `init`. -/
def maxPhiList (init : ℝ → ℝ → ℝ) : List (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | [], a, b => init a b
  | Φ :: rest, a, b => max (Φ a b) (maxPhiList init rest a b)

/-- Complete dihedral multi-atom envelope of certified `PolySOSCertKron` and `SqrtSOSCertKron` lists. -/
noncomputable def envelopePhi (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron) :
    ℝ → ℝ → ℝ :=
  maxPhiList frechetPhi
    ((polyCerts.map fun c => sym4Phi (polyPhiKron c)) ++
     (sqrtCerts.map fun c => sym4Phi (sqrtPhiKron c)))

theorem twoPointValid_frechetPhi {r : ℝ} (hr : |r| ≤ 1) : TwoPointValid r frechetPhi where
  mem_Icc := fun a ha b hb => by
    unfold frechetPhi
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [ha.2, hb.2])⟩
  zero_left := fun b hb => by unfold frechetPhi; exact max_eq_left (by linarith [hb.2])
  zero_right := fun a ha => by unfold frechetPhi; exact max_eq_left (by linarith [ha.2])
  one_left := fun b hb => by
    unfold frechetPhi
    have : (1 : ℝ) + b - 1 = b := by ring
    rw [this, max_eq_right hb.1]
  one_right := fun a ha => by
    unfold frechetPhi
    have : a + (1 : ℝ) - 1 = a := by ring
    rw [this, max_eq_right ha.1]
  twoPt_nonneg := fun a b h k _ _ _ _ => by
    have hr' := abs_le.mp hr
    have hw1 : 0 ≤ (1 + r) / 4 := by linarith
    have hw2 : 0 ≤ (1 - r) / 4 := by linarith
    unfold twoPtOp frechetPhi
    have h0 : (0 : ℝ) ≤ ((1 + r) / 4) * (max 0 ((a + h) + (b + k) - 1) + max 0 ((a - h) + (b - k) - 1)) +
        ((1 - r) / 4) * (max 0 ((a + h) + (b - k) - 1) + max 0 ((a - h) + (b + k) - 1)) := by
      have : (0 : ℝ) ≤ max 0 ((a + h) + (b + k) - 1) := le_max_left _ _
      have : (0 : ℝ) ≤ max 0 ((a - h) + (b - k) - 1) := le_max_left _ _
      have : (0 : ℝ) ≤ max 0 ((a + h) + (b - k) - 1) := le_max_left _ _
      have : (0 : ℝ) ≤ max 0 ((a - h) + (b + k) - 1) := le_max_left _ _
      nlinarith
    have h1 : a + b - 1 ≤ ((1 + r) / 4) * (max 0 ((a + h) + (b + k) - 1) + max 0 ((a - h) + (b - k) - 1)) +
        ((1 - r) / 4) * (max 0 ((a + h) + (b - k) - 1) + max 0 ((a - h) + (b + k) - 1)) := by
      have m1 : (a + h) + (b + k) - 1 ≤ max 0 ((a + h) + (b + k) - 1) := le_max_right _ _
      have m2 : (a - h) + (b - k) - 1 ≤ max 0 ((a - h) + (b - k) - 1) := le_max_right _ _
      have m3 : (a + h) + (b - k) - 1 ≤ max 0 ((a + h) + (b - k) - 1) := le_max_right _ _
      have m4 : (a - h) + (b + k) - 1 ≤ max 0 ((a - h) + (b + k) - 1) := le_max_right _ _
      have hlin : ((1 + r) / 4) * (((a + h) + (b + k) - 1) + ((a - h) + (b - k) - 1)) +
          ((1 - r) / 4) * (((a + h) + (b - k) - 1) + ((a - h) + (b + k) - 1)) = a + b - 1 := by ring
      nlinarith
    linarith [max_le h0 h1]

theorem TwoPointValid.max {r : ℝ} (hr : |r| ≤ 1) {Φ₁ Φ₂ : ℝ → ℝ → ℝ}
    (h1 : TwoPointValid r Φ₁) (h2 : TwoPointValid r Φ₂) :
    TwoPointValid r (fun a b => max (Φ₁ a b) (Φ₂ a b)) where
  mem_Icc := fun a ha b hb =>
    ⟨le_trans (h1.mem_Icc a ha b hb).1 (le_max_left _ _),
     max_le (h1.mem_Icc a ha b hb).2 (h2.mem_Icc a ha b hb).2⟩
  zero_left := fun b hb => by rw [h1.zero_left b hb, h2.zero_left b hb, max_self]
  zero_right := fun a ha => by rw [h1.zero_right a ha, h2.zero_right a ha, max_self]
  one_left := fun b hb => by rw [h1.one_left b hb, h2.one_left b hb, max_self]
  one_right := fun a ha => by rw [h1.one_right a ha, h2.one_right a ha, max_self]
  twoPt_nonneg := fun a b h k hahp hahm hbkp hbkm => by
    have hr' := abs_le.mp hr
    have hw1 : 0 ≤ (1 + r) / 4 := by linarith
    have hw2 : 0 ≤ (1 - r) / 4 := by linarith
    have p1 := h1.twoPt_nonneg a b h k hahp hahm hbkp hbkm
    have p2 := h2.twoPt_nonneg a b h k hahp hahm hbkp hbkm
    unfold twoPtOp at p1 p2 ⊢
    have l1 : Φ₁ a b ≤ ((1 + r) / 4) * (Max.max (Φ₁ (a + h) (b + k)) (Φ₂ (a + h) (b + k)) +
        Max.max (Φ₁ (a - h) (b - k)) (Φ₂ (a - h) (b - k))) +
      ((1 - r) / 4) * (Max.max (Φ₁ (a + h) (b - k)) (Φ₂ (a + h) (b - k)) +
        Max.max (Φ₁ (a - h) (b + k)) (Φ₂ (a - h) (b + k))) := by
      have := le_max_left (Φ₁ (a + h) (b + k)) (Φ₂ (a + h) (b + k))
      have := le_max_left (Φ₁ (a - h) (b - k)) (Φ₂ (a - h) (b - k))
      have := le_max_left (Φ₁ (a + h) (b - k)) (Φ₂ (a + h) (b - k))
      have := le_max_left (Φ₁ (a - h) (b + k)) (Φ₂ (a - h) (b + k))
      nlinarith
    have l2 : Φ₂ a b ≤ ((1 + r) / 4) * (Max.max (Φ₁ (a + h) (b + k)) (Φ₂ (a + h) (b + k)) +
        Max.max (Φ₁ (a - h) (b - k)) (Φ₂ (a - h) (b - k))) +
      ((1 - r) / 4) * (Max.max (Φ₁ (a + h) (b - k)) (Φ₂ (a + h) (b - k)) +
        Max.max (Φ₁ (a - h) (b + k)) (Φ₂ (a - h) (b + k))) := by
      have := le_max_right (Φ₁ (a + h) (b + k)) (Φ₂ (a + h) (b + k))
      have := le_max_right (Φ₁ (a - h) (b - k)) (Φ₂ (a - h) (b - k))
      have := le_max_right (Φ₁ (a + h) (b - k)) (Φ₂ (a + h) (b - k))
      have := le_max_right (Φ₁ (a - h) (b + k)) (Φ₂ (a - h) (b + k))
      nlinarith
    linarith [max_le l1 l2]

theorem TwoPointValid.swap {r : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ) :
    TwoPointValid r (fun a b => Φ b a) where
  mem_Icc := fun a ha b hb => hΦ.mem_Icc b hb a ha
  zero_left := fun b hb => hΦ.zero_right b hb
  zero_right := fun a ha => hΦ.zero_left a ha
  one_left := fun b hb => hΦ.one_right b hb
  one_right := fun a ha => hΦ.one_left a ha
  twoPt_nonneg := fun a b h k hahp hahm hbkp hbkm => by
    have h2 := hΦ.twoPt_nonneg b a k h hbkp hbkm hahp hahm
    unfold twoPtOp at h2 ⊢
    linarith

theorem TwoPointValid.dual {r : ℝ} (hr : |r| ≤ 1) {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ) :
    TwoPointValid r (dualPhi Φ) where
  mem_Icc := fun a ha b hb => by
    unfold dualPhi
    have h1a : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have h1b : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    have hle := hΦ.le_mul h1a h1b
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    nlinarith [ha.1, ha.2, hb.1, hb.2]
  zero_left := fun b hb => by
    unfold dualPhi
    have h1b : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rw [sub_zero, hΦ.one_left (1 - b) h1b]
    have : 0 + b - 1 + (1 - b) = 0 := by ring
    rw [this, max_self]
  zero_right := fun a ha => by
    unfold dualPhi
    have h1a : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    rw [sub_zero, hΦ.one_right (1 - a) h1a]
    have : a + 0 - 1 + (1 - a) = 0 := by ring
    rw [this, max_self]
  one_left := fun b hb => by
    unfold dualPhi
    have h1b : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rw [sub_self, hΦ.zero_left (1 - b) h1b]
    have : 1 + b - 1 + 0 = b := by ring
    rw [this, max_eq_right hb.1]
  one_right := fun a ha => by
    unfold dualPhi
    have h1a : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    rw [sub_self, hΦ.zero_right (1 - a) h1a]
    have : a + 1 - 1 + 0 = a := by ring
    rw [this, max_eq_right ha.1]
  twoPt_nonneg := fun a b h k hahp hahm hbkp hbkm => by
    have hr' := abs_le.mp hr
    have hw1 : 0 ≤ (1 + r) / 4 := by linarith
    have hw2 : 0 ≤ (1 - r) / 4 := by linarith
    have h2 := hΦ.twoPt_nonneg (1 - a) (1 - b) (-h) (-k)
      ⟨by linarith [hahp.2], by linarith [hahp.1]⟩
      ⟨by linarith [hahm.2], by linarith [hahm.1]⟩
      ⟨by linarith [hbkp.2], by linarith [hbkp.1]⟩
      ⟨by linarith [hbkm.2], by linarith [hbkm.1]⟩
    have e1 : 1 - a + -h = 1 - (a + h) := by ring
    have e2 : 1 - a - -h = 1 - (a - h) := by ring
    have e3 : 1 - b + -k = 1 - (b + k) := by ring
    have e4 : 1 - b - -k = 1 - (b - k) := by ring
    unfold twoPtOp at h2 ⊢
    rw [e1, e2, e3, e4] at h2
    have h0 : (0 : ℝ) ≤ ((1 + r) / 4) * (dualPhi Φ (a + h) (b + k) + dualPhi Φ (a - h) (b - k)) +
        ((1 - r) / 4) * (dualPhi Φ (a + h) (b - k) + dualPhi Φ (a - h) (b + k)) := by
      have : 0 ≤ dualPhi Φ (a + h) (b + k) := le_max_left _ _
      have : 0 ≤ dualPhi Φ (a - h) (b - k) := le_max_left _ _
      have : 0 ≤ dualPhi Φ (a + h) (b - k) := le_max_left _ _
      have : 0 ≤ dualPhi Φ (a - h) (b + k) := le_max_left _ _
      nlinarith
    have h1 : a + b - 1 + Φ (1 - a) (1 - b) ≤
        ((1 + r) / 4) * (dualPhi Φ (a + h) (b + k) + dualPhi Φ (a - h) (b - k)) +
        ((1 - r) / 4) * (dualPhi Φ (a + h) (b - k) + dualPhi Φ (a - h) (b + k)) := by
      have m1 : (a + h) + (b + k) - 1 + Φ (1 - (a + h)) (1 - (b + k)) ≤ dualPhi Φ (a + h) (b + k) := le_max_right _ _
      have m2 : (a - h) + (b - k) - 1 + Φ (1 - (a - h)) (1 - (b - k)) ≤ dualPhi Φ (a - h) (b - k) := le_max_right _ _
      have m3 : (a + h) + (b - k) - 1 + Φ (1 - (a + h)) (1 - (b - k)) ≤ dualPhi Φ (a + h) (b - k) := le_max_right _ _
      have m4 : (a - h) + (b + k) - 1 + Φ (1 - (a - h)) (1 - (b + k)) ≤ dualPhi Φ (a - h) (b + k) := le_max_right _ _
      have hlin : ((1 + r) / 4) * (((a + h) + (b + k) - 1) + ((a - h) + (b - k) - 1)) +
          ((1 - r) / 4) * (((a + h) + (b - k) - 1) + ((a - h) + (b + k) - 1)) = a + b - 1 := by ring
      nlinarith
    unfold dualPhi at h0 h1 ⊢
    linarith [max_le h0 h1]

theorem TwoPointValid.sym4 {r : ℝ} (hr : |r| ≤ 1) {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ) :
    TwoPointValid r (sym4Phi Φ) :=
  (hΦ.max hr hΦ.swap).max hr ((hΦ.dual hr).max hr (hΦ.dual hr).swap)

lemma twoPointValid_maxPhiList {r : ℝ} (hr : |r| ≤ 1) {init : ℝ → ℝ → ℝ}
    (hinit : TwoPointValid r init) (ls : List (ℝ → ℝ → ℝ))
    (hls : ∀ Φ ∈ ls, TwoPointValid r Φ) : TwoPointValid r (maxPhiList init ls) := by
  induction ls with
  | nil => exact hinit
  | cons Φ rest ih =>
    exact (hls Φ (List.mem_cons_self ..)).max hr
      (ih fun Ψ hΨ => hls Ψ (List.mem_cons_of_mem _ hΨ))

/-- **Multi-Atom Dihedral Envelope Validity (`twoPointValid_envelopePhi`):**
If every `PolySOSCertKron` in `polyCerts` and every `SqrtSOSCertKron` in `sqrtCerts` passes its
kernel checker at correlation `r` (`|r| ≤ 1`), then `envelopePhi polyCerts sqrtCerts` satisfies
`TwoPointValid r`. -/
theorem twoPointValid_envelopePhi {r : ℝ} (hr : |r| ≤ 1)
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    (hp : ∀ c ∈ polyCerts, checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = r)
    (hs : ∀ c ∈ sqrtCerts, checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = r) :
    TwoPointValid r (envelopePhi polyCerts sqrtCerts) := by
  refine twoPointValid_maxPhiList hr (twoPointValid_frechetPhi hr) _ ?_
  intro Φ hΦ
  rcases List.mem_append.mp hΦ with h | h
  · rcases List.mem_map.mp h with ⟨c, hc, rfl⟩
    obtain ⟨hok, hreq⟩ := hp c hc
    have hv := twoPointValid_of_polySOSKron hok
    rw [hreq] at hv
    exact hv.sym4 hr
  · rcases List.mem_map.mp h with ⟨c, hc, rfl⟩
    obtain ⟨hok, hreq⟩ := hs c hc
    have hv := twoPointValid_of_sqrtIdealSOSKron hok
    rw [hreq] at hv
    exact hv.sym4 hr

lemma init_le_maxPhiList (init : ℝ → ℝ → ℝ) (ls : List (ℝ → ℝ → ℝ)) (a b : ℝ) :
    init a b ≤ maxPhiList init ls a b := by
  induction ls with
  | nil => exact le_rfl
  | cons Φ rest ih => exact ih.trans (le_max_right _ _)

lemma mem_le_maxPhiList (init : ℝ → ℝ → ℝ) {ls : List (ℝ → ℝ → ℝ)} {Φ : ℝ → ℝ → ℝ}
    (h : Φ ∈ ls) (a b : ℝ) : Φ a b ≤ maxPhiList init ls a b := by
  induction ls with
  | nil => cases h
  | cons Ψ rest ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (ih h').trans (le_max_right _ _)

lemma getOpt_mem {α : Type} {ls : List α} {idx : Nat} {x : α} (h : getOpt ls idx = some x) :
    x ∈ ls := by
  induction ls generalizing idx with
  | nil => simp [getOpt] at h
  | cons y ys ih =>
    cases idx with
    | zero => simp [getOpt] at h; subst h; exact List.mem_cons_self ..
    | succ k => exact List.mem_cons_of_mem _ (ih h)

lemma frechetPhi_le_envelopePhi (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (a b : ℝ) : frechetPhi a b ≤ envelopePhi polyCerts sqrtCerts a b :=
  init_le_maxPhiList _ _ a b

lemma polyCert_sym4_le_envelopePhi {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {idx : Nat} {c : PolySOSCertKron} (h : getOpt polyCerts idx = some c) (a b : ℝ) :
    sym4Phi (polyPhiKron c) a b ≤ envelopePhi polyCerts sqrtCerts a b := by
  unfold envelopePhi
  have hmem : sym4Phi (polyPhiKron c) ∈
      (polyCerts.map fun c => sym4Phi (polyPhiKron c)) ++
      (sqrtCerts.map fun c => sym4Phi (sqrtPhiKron c)) :=
    List.mem_append_left _ (List.mem_map.mpr ⟨c, getOpt_mem h, rfl⟩)
  exact mem_le_maxPhiList frechetPhi hmem a b

lemma sqrtCert_sym4_le_envelopePhi {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {idx : Nat} {c : SqrtSOSCertKron} (h : getOpt sqrtCerts idx = some c) (a b : ℝ) :
    sym4Phi (sqrtPhiKron c) a b ≤ envelopePhi polyCerts sqrtCerts a b := by
  unfold envelopePhi
  have hmem : sym4Phi (sqrtPhiKron c) ∈
      (polyCerts.map fun c => sym4Phi (polyPhiKron c)) ++
      (sqrtCerts.map fun c => sym4Phi (sqrtPhiKron c)) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨c, getOpt_mem h, rfl⟩)
  exact mem_le_maxPhiList frechetPhi hmem a b

/-! ## 3. Soundness of `atomLowerPoly1D` and `checkU1DEnv` -/

lemma evalPolyXY_swapPTerms (pTerms : List (Nat × Nat × Int)) (x y : ℝ) :
    evalPolyXY (swapPTerms pTerms) x y = evalPolyXY pTerms y x := by
  unfold evalPolyXY swapPTerms
  suffices h : ∀ (ts : List (Nat × Nat × Int)) (acc : ℝ),
      (ts.map fun (i, j, c) => (j, i, c)).foldl (fun a (i, j, c) => a + (c : ℝ) * x ^ i * y ^ j) acc =
      ts.foldl (fun a (i, j, c) => a + (c : ℝ) * y ^ i * x ^ j) acc from h pTerms 0
  intro ts
  induction ts with
  | nil => intro acc; rfl
  | cons t rest ih =>
    intro acc
    rcases t with ⟨i, j, c⟩
    simp only [List.map_cons, List.foldl_cons]
    have hring : acc + (c : ℝ) * x ^ j * y ^ i = acc + (c : ℝ) * y ^ i * x ^ j := by ring
    rw [hring]
    exact ih _

lemma evalPoly1_polySubstSq (p : List Int) (t : ℝ) :
    evalPoly1 (polySubstSq p) t = evalPoly1 p (t ^ 2) := by
  induction p with
  | nil => simp [polySubstSq, evalPoly1]
  | cons a rest ih =>
    cases rest with
    | nil => simp [polySubstSq, evalPoly1]
    | cons b bs =>
      simp only [polySubstSq, evalPoly1, Int.cast_zero, zero_add] at ih ⊢
      rw [ih]; ring

/-- Coordinate value `t` corresponding to `α ∈ [0, 1]` under `mode : VarMode`. -/
noncomputable def modeCoord (mode : VarMode) (α : ℝ) : ℝ :=
  match mode with
  | .linAlpha => α
  | .sqrtAlpha => Real.sqrt α
  | .sqrtOneSub => Real.sqrt (1 - α)

lemma evalPoly1_polyToMode (mode : VarMode) (p : List Int) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    evalPoly1 (polyToMode mode p) (modeCoord mode α) = evalPoly1 p α := by
  cases mode with
  | linAlpha => rfl
  | sqrtAlpha =>
    simp only [polyToMode, modeCoord, evalPoly1_polySubstSq, Real.sq_sqrt hα.1]
  | sqrtOneSub =>
    simp only [polyToMode, modeCoord, evalPoly1_polySubstSq, Real.sq_sqrt (by linarith [hα.2] : 0 ≤ 1 - α)]
    have hsub := evalPoly1_polySubAffine (1 : Int) (-1 : Int) (1 : Int) (hden := by norm_num) p (1 - α)
    simp only [Int.cast_one, Int.cast_neg, one_pow, one_mul, div_one] at hsub
    rw [hsub]
    congr 1; ring

private lemma polySliceAtA_sound (aNum : Int) (aDen deg : Nat) (ha : (aDen : ℝ) ≠ 0)
    (pTerms : List (Nat × Nat × Int)) (y : ℝ)
    (hok : (polySliceAtA aNum aDen deg pTerms).2 = true) :
    evalPoly1 (polySliceAtA aNum aDen deg pTerms).1 y =
      (aDen : ℝ) ^ deg * evalPolyXY pTerms (2 * ((aNum : ℝ) / (aDen : ℝ)) - 1) y := by
  unfold polySliceAtA evalPolyXY
  set x0Num : Int := 2 * aNum - Int.ofNat aDen
  set aDenI : Int := Int.ofNat aDen
  suffices h : ∀ (ts : List (Nat × Nat × Int)) (acc : List Int) (ok : Bool) (accR : ℝ),
      acc.length = deg + 1 →
      evalPoly1 acc y = (aDen : ℝ) ^ deg * accR →
      (ts.foldl (fun (st : List Int × Bool) (t : Nat × Nat × Int) =>
        if !st.2 then (st.1, false)
        else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
        else
          let term := withInt (t.2.2 * intPow x0Num t.1 * intPow aDenI (deg - t.1)) id
          (addAtList t.2.1 term st.1, true)) (acc, ok)).2 = true →
      evalPoly1 (ts.foldl (fun (st : List Int × Bool) (t : Nat × Nat × Int) =>
        if !st.2 then (st.1, false)
        else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
        else
          let term := withInt (t.2.2 * intPow x0Num t.1 * intPow aDenI (deg - t.1)) id
          (addAtList t.2.1 term st.1, true)) (acc, ok)).1 y =
        (aDen : ℝ) ^ deg * ts.foldl (fun a (i, j, c) =>
          a + (c : ℝ) * (2 * ((aNum : ℝ) / (aDen : ℝ)) - 1) ^ i * y ^ j) accR by
    exact h pTerms (zerosList (deg + 1)) true 0 (length_zerosList _)
      (by rw [evalPoly1_zerosList, mul_zero]) hok
  intro ts
  induction ts with
  | nil => intro acc _ accR _ hev _; exact hev
  | cons t rest ih =>
    intro acc ok accR hlen hev hres
    rcases t with ⟨i, j, c⟩
    simp only [List.foldl_cons] at hres ⊢
    cases ok with
    | false =>
      have hfalse : ∀ (xs : List (Nat × Nat × Int)) (a : List Int),
          (xs.foldl (fun (st : List Int × Bool) (t : Nat × Nat × Int) =>
            if !st.2 then (st.1, false)
            else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
            else
              let term := withInt (t.2.2 * intPow x0Num t.1 * intPow aDenI (deg - t.1)) id
              (addAtList t.2.1 term st.1, true)) (a, false)).2 = false := by
        intro xs; induction xs with
        | nil => intro a; rfl
        | cons _ rs ihr => intro a; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ihr _
      simp only [Bool.not_false, ↓reduceIte] at hres
      rw [hfalse] at hres; cases hres
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢
      by_cases hbd : (Nat.blt deg i || Nat.blt deg j) = true
      · rw [if_pos hbd] at hres
        have hfalse : ∀ (xs : List (Nat × Nat × Int)) (a : List Int),
            (xs.foldl (fun (st : List Int × Bool) (t : Nat × Nat × Int) =>
              if !st.2 then (st.1, false)
              else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
              else
                let term := withInt (t.2.2 * intPow x0Num t.1 * intPow aDenI (deg - t.1)) id
                (addAtList t.2.1 term st.1, true)) (a, false)).2 = false := by
          intro xs; induction xs with
          | nil => intro a; rfl
          | cons _ rs ihr => intro a; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ihr _
        rw [hfalse] at hres; cases hres
      · have hbd' : (Nat.blt deg i || Nat.blt deg j) = false := Bool.eq_false_iff.mpr hbd
        rw [if_neg hbd] at hres ⊢
        have hi : i ≤ deg := by
          have : Nat.blt deg i = false := by cases h1 : Nat.blt deg i <;> simp_all
          have hnot : ¬ deg < i := by intro hlt; rw [(blt_eq_true_iff _ _).mpr hlt] at this; cases this
          omega
        have hj : j < acc.length := by
          have : Nat.blt deg j = false := by cases h1 : Nat.blt deg j <;> simp_all
          have hnot : ¬ deg < j := by intro hlt; rw [(blt_eq_true_iff _ _).mpr hlt] at this; cases this
          omega
        refine ih _ true _ (by rw [length_addAtList, hlen]) ?_ hres
        rw [evalPoly1_addAtList _ _ _ hj, hev, withInt_eq]
        simp only [id, Int.cast_mul, intPow_cast, x0Num, aDenI, Int.cast_sub, Int.cast_ofNat,
          Int.ofNat_eq_natCast, Int.cast_natCast]
        have hx0 : (2 * (aNum : ℝ) - (aDen : ℝ)) = (aDen : ℝ) * (2 * ((aNum : ℝ) / (aDen : ℝ)) - 1) := by
          field_simp [ha]
        rw [hx0, mul_pow]
        have hpow : (aDen : ℝ) ^ i * (aDen : ℝ) ^ (deg - i) = (aDen : ℝ) ^ deg := by
          rw [← pow_add, Nat.add_sub_of_le hi]
        calc (aDen : ℝ) ^ deg * accR +
              (c : ℝ) * ((aDen : ℝ) ^ i * (2 * ((aNum : ℝ) / (aDen : ℝ)) - 1) ^ i) *
                (aDen : ℝ) ^ (deg - i) * y ^ j
            = (aDen : ℝ) ^ deg * accR +
              (c : ℝ) * ((aDen : ℝ) ^ i * (aDen : ℝ) ^ (deg - i)) *
                (2 * ((aNum : ℝ) / (aDen : ℝ)) - 1) ^ i * y ^ j := by ring
          _ = (aDen : ℝ) ^ deg * (accR + (c : ℝ) * (2 * ((aNum : ℝ) / (aDen : ℝ)) - 1) ^ i * y ^ j) := by
              rw [hpow]; ring

private lemma sqrtSliceVLo_sound' (cLoNum cHiNum : Int) (cDen deg : Nat) (hcD : (0 : ℝ) < (cDen : ℝ))
    (pTerms : List (Nat × Nat × Int)) {x v : ℝ}
    (hcLo0 : 0 ≤ (cLoNum : ℝ) / (cDen : ℝ))
    (hcLo : (cLoNum : ℝ) / (cDen : ℝ) ≤ x) (hcHi : x ≤ (cHiNum : ℝ) / (cDen : ℝ))
    (hv0 : 0 ≤ v) (hok : (sqrtSliceVLo cLoNum cHiNum cDen deg pTerms).2 = true) :
    evalPoly1 (sqrtSliceVLo cLoNum cHiNum cDen deg pTerms).1 v ≤
      (cDen : ℝ) ^ deg * evalPolyXY pTerms x v := by
  unfold sqrtSliceVLo evalPolyXY
  set cDenI : Int := Int.ofNat cDen
  suffices h : ∀ (ts : List (Nat × Nat × Int)) (acc : List Int) (ok : Bool) (accR : ℝ),
      acc.length = deg + 1 →
      evalPoly1 acc v ≤ (cDen : ℝ) ^ deg * accR →
      (ts.foldl (fun (st : List Int × Bool) (t : Nat × Nat × Int) =>
        if !st.2 then (st.1, false)
        else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
        else
          let base := if intNonneg t.2.2 then cLoNum else cHiNum
          let term := withInt (t.2.2 * intPow base t.1 * intPow cDenI (deg - t.1)) id
          (addAtList t.2.1 term st.1, true)) (acc, ok)).2 = true →
      evalPoly1 (ts.foldl (fun (st : List Int × Bool) (t : Nat × Nat × Int) =>
        if !st.2 then (st.1, false)
        else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
        else
          let base := if intNonneg t.2.2 then cLoNum else cHiNum
          let term := withInt (t.2.2 * intPow base t.1 * intPow cDenI (deg - t.1)) id
          (addAtList t.2.1 term st.1, true)) (acc, ok)).1 v ≤
        (cDen : ℝ) ^ deg * ts.foldl (fun a (i, j, c) => a + (c : ℝ) * x ^ i * v ^ j) accR by
    exact h pTerms (zerosList (deg + 1)) true 0 (length_zerosList _)
      (by rw [evalPoly1_zerosList, mul_zero]) hok
  intro ts
  induction ts with
  | nil => intro acc _ accR _ hle _; exact hle
  | cons t rest ih =>
    intro acc ok accR hlen hle hres
    rcases t with ⟨i, j, c⟩
    simp only [List.foldl_cons] at hres ⊢
    cases ok with
    | false =>
      have hfalse : ∀ (xs : List (Nat × Nat × Int)) (a : List Int),
          (xs.foldl (fun (st : List Int × Bool) (t : Nat × Nat × Int) =>
            if !st.2 then (st.1, false)
            else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
            else
              let base := if intNonneg t.2.2 then cLoNum else cHiNum
              let term := withInt (t.2.2 * intPow base t.1 * intPow cDenI (deg - t.1)) id
              (addAtList t.2.1 term st.1, true)) (a, false)).2 = false := by
        intro xs; induction xs with
        | nil => intro a; rfl
        | cons _ rs ihr => intro a; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ihr _
      simp only [Bool.not_false, ↓reduceIte] at hres
      rw [hfalse] at hres; cases hres
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢
      by_cases hbd : (Nat.blt deg i || Nat.blt deg j) = true
      · rw [if_pos hbd] at hres
        have hfalse : ∀ (xs : List (Nat × Nat × Int)) (a : List Int),
            (xs.foldl (fun (st : List Int × Bool) (t : Nat × Nat × Int) =>
              if !st.2 then (st.1, false)
              else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
              else
                let base := if intNonneg t.2.2 then cLoNum else cHiNum
                let term := withInt (t.2.2 * intPow base t.1 * intPow cDenI (deg - t.1)) id
                (addAtList t.2.1 term st.1, true)) (a, false)).2 = false := by
          intro xs; induction xs with
          | nil => intro a; rfl
          | cons _ rs ihr => intro a; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ihr _
        rw [hfalse] at hres; cases hres
      · rw [if_neg hbd] at hres ⊢
        have hi : i ≤ deg := by
          have : Nat.blt deg i = false := by cases h1 : Nat.blt deg i <;> simp_all
          have hnot : ¬ deg < i := by intro hlt; rw [(blt_eq_true_iff _ _).mpr hlt] at this; cases this
          omega
        have hj : j < acc.length := by
          have : Nat.blt deg j = false := by cases h1 : Nat.blt deg j <;> simp_all
          have hnot : ¬ deg < j := by intro hlt; rw [(blt_eq_true_iff _ _).mpr hlt] at this; cases this
          omega
        refine ih _ true _ (by rw [length_addAtList, hlen]) ?_ hres
        rw [evalPoly1_addAtList _ _ _ hj, withInt_eq]
        have hpow : (cDen : ℝ) ^ i * (cDen : ℝ) ^ (deg - i) = (cDen : ℝ) ^ deg := by
          rw [← pow_add, Nat.add_sub_of_le hi]
        have hx0 : 0 ≤ x := le_trans hcLo0 hcLo
        have hterm : ((c * intPow (if intNonneg c then cLoNum else cHiNum) i *
            intPow cDenI (deg - i) : Int) : ℝ) * v ^ j ≤
            (cDen : ℝ) ^ deg * ((c : ℝ) * x ^ i * v ^ j) := by
          simp only [Int.cast_mul, intPow_cast, cDenI, Int.ofNat_eq_natCast, Int.cast_natCast]
          have hvj : 0 ≤ v ^ j := pow_nonneg hv0 j
          by_cases hcn : intNonneg c = true
          · rw [if_pos hcn]
            have hc_nn : (0 : ℝ) ≤ (c : ℝ) := intNonneg_sound hcn
            have hcpow : ((cLoNum : ℝ) / (cDen : ℝ)) ^ i ≤ x ^ i := pow_le_pow_left₀ hcLo0 hcLo i
            have h1 : (cLoNum : ℝ) ^ i ≤ (cDen : ℝ) ^ i * x ^ i := by
              rw [div_pow] at hcpow
              exact (div_le_iff₀ (pow_pos hcD i)).mp hcpow |>.trans (le_of_eq (mul_comm _ _))
            have h2 : (c : ℝ) * (cLoNum : ℝ) ^ i * (cDen : ℝ) ^ (deg - i) * v ^ j ≤
                (c : ℝ) * ((cDen : ℝ) ^ i * x ^ i) * (cDen : ℝ) ^ (deg - i) * v ^ j := by
              have hd_nn : 0 ≤ (cDen : ℝ) ^ (deg - i) := pow_nonneg hcD.le _
              nlinarith [mul_nonneg hc_nn (mul_nonneg hd_nn hvj)]
            calc (c : ℝ) * (cLoNum : ℝ) ^ i * (cDen : ℝ) ^ (deg - i) * v ^ j
                ≤ (c : ℝ) * ((cDen : ℝ) ^ i * x ^ i) * (cDen : ℝ) ^ (deg - i) * v ^ j := h2
              _ = ((cDen : ℝ) ^ i * (cDen : ℝ) ^ (deg - i)) * ((c : ℝ) * x ^ i * v ^ j) := by ring
              _ = (cDen : ℝ) ^ deg * ((c : ℝ) * x ^ i * v ^ j) := by rw [hpow]
          · rw [if_neg hcn]
            have hc_neg : (c : ℝ) ≤ 0 := by
              cases c with
              | ofNat _ => simp [intNonneg] at hcn
              | negSucc n => exact_mod_cast Int.negSucc_le_zero n
            have hcpow : x ^ i ≤ ((cHiNum : ℝ) / (cDen : ℝ)) ^ i := pow_le_pow_left₀ hx0 hcHi i
            have h1 : (cDen : ℝ) ^ i * x ^ i ≤ (cHiNum : ℝ) ^ i := by
              rw [div_pow] at hcpow
              have := (le_div_iff₀ (pow_pos hcD i)).mp hcpow
              linarith
            have h2 : (c : ℝ) * (cHiNum : ℝ) ^ i * (cDen : ℝ) ^ (deg - i) * v ^ j ≤
                (c : ℝ) * ((cDen : ℝ) ^ i * x ^ i) * (cDen : ℝ) ^ (deg - i) * v ^ j := by
              have hd_nn : 0 ≤ (cDen : ℝ) ^ (deg - i) := pow_nonneg hcD.le _
              have hprod : 0 ≤ (-c : ℝ) * ((cDen : ℝ) ^ (deg - i) * v ^ j) :=
                mul_nonneg (by linarith) (mul_nonneg hd_nn hvj)
              nlinarith
            calc (c : ℝ) * (cHiNum : ℝ) ^ i * (cDen : ℝ) ^ (deg - i) * v ^ j
                ≤ (c : ℝ) * ((cDen : ℝ) ^ i * x ^ i) * (cDen : ℝ) ^ (deg - i) * v ^ j := h2
              _ = ((cDen : ℝ) ^ i * (cDen : ℝ) ^ (deg - i)) * ((c : ℝ) * x ^ i * v ^ j) := by ring
              _ = (cDen : ℝ) ^ deg * ((c : ℝ) * x ^ i * v ^ j) := by rw [hpow]
        simp only [id] at hterm ⊢
        linarith

/-- Unified soundness of `atomLowerPoly1D` across all 10 `AtomRef` orientations and 3 `VarMode`s. -/
theorem atomLowerPoly1D_sound {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {aNum : Int} {aDen : Nat} {mode : VarMode} {hint : AtomHint}
    {p : List Int} {S : Int}
    (hok : atomLowerPoly1D polyCerts sqrtCerts aNum aDen mode hint = (p, S, true))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (0 : ℝ) < (S : ℝ) ∧
    evalPoly1 p (modeCoord mode α) ≤
      (S : ℝ) * envelopePhi polyCerts sqrtCerts ((aNum : ℝ) / (aDen : ℝ)) α := by
  set a : ℝ := (aNum : ℝ) / (aDen : ℝ)
  unfold atomLowerPoly1D at hok
  by_cases haD : Nat.blt 0 aDen = true
  · have haD_pos : (0 : ℝ) < (aDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp haD
    simp only [haD, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases hat : hint.atom with
    | zero =>
      rw [hat] at hok; dsimp only at hok
      injection hok with hp hrest; injection hrest with hS _
      subst hp; subst hS
      refine ⟨by norm_num, ?_⟩
      simp only [evalPoly1, Int.cast_zero, Int.cast_one, one_mul, mul_zero, add_zero]
      exact (le_max_left 0 (a + α - 1)).trans (frechetPhi_le_envelopePhi polyCerts sqrtCerts a α)
    | frechet =>
      rw [hat] at hok; dsimp only at hok
      injection hok with hp hrest; injection hrest with hS _
      subst hp; subst hS
      refine ⟨by rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact haD_pos, ?_⟩
      rw [evalPoly1_polyToMode mode _ hα]
      simp only [evalPoly1, mul_zero, add_zero, Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]
      have hlin : (aNum : ℝ) - (aDen : ℝ) + α * (aDen : ℝ) = (aDen : ℝ) * (a + α - 1) := by
        dsimp [a]; field_simp [haD_pos.ne']; ring
      rw [hlin]
      exact mul_le_mul_of_nonneg_left
        ((le_max_right 0 (a + α - 1)).trans (frechetPhi_le_envelopePhi polyCerts sqrtCerts a α))
        haD_pos.le
    | polyOrig idx =>
      rw [hat] at hok; dsimp only at hok
      cases hg : getOpt polyCerts idx with
      | none => rw [hg] at hok; simp at hok
      | some cert =>
        rw [hg] at hok; dsimp only at hok
        split_ifs at hok with hpD hokS
        · simp at hok
        · simp at hok
        have hpD' : Nat.blt 0 cert.pDen = true := by cases h0 : Nat.blt 0 cert.pDen <;> simp_all
        have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD'
        rcases hsl : polySliceAtA aNum aDen cert.deg cert.pTerms with ⟨py, okS⟩
        rw [hsl] at hok hokS
        cases okS with
        | false => simp at hokS
        | true =>
          injection hok with hp hrest; injection hrest with hS _
          subst hp; subst hS
          have hS_eq : ((withInt (intPow (Int.ofNat aDen) cert.deg * Int.ofNat cert.pDen) id : Int) : ℝ) =
              (aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) := by
            rw [withInt_eq]; simp [intPow_cast]
          rw [hS_eq]
          refine ⟨by positivity, ?_⟩
          rw [evalPoly1_polyToMode mode _ hα, polySubAffineS_eq, evalPoly1_polySubAffine (hden := by norm_num)]
          simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_pow, one_mul, div_one]
          have hpy : evalPoly1 py (-1 + 2 * α) = (aDen : ℝ) ^ cert.deg * evalPolyXY cert.pTerms (2 * a - 1) (2 * α - 1) := by
            have := polySliceAtA_sound aNum aDen cert.deg haD_pos.ne' cert.pTerms (2 * α - 1) (by rw [hsl])
            rw [hsl] at this; simpa [a, show -1 + 2 * α = 2 * α - 1 by ring] using this
          rw [hpy]
          have heq : (aDen : ℝ) ^ cert.deg * evalPolyXY cert.pTerms (2 * a - 1) (2 * α - 1) =
              (aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * evalPolyAB cert.pTerms cert.pDen a α := by
            unfold evalPolyAB; field_simp [hpD_pos.ne']
          rw [heq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : evalPolyAB cert.pTerms cert.pDen a α ≤ polyPhiKron cert a α := le_max_left _ _
          have h2 : polyPhiKron cert a α ≤ sym4Phi (polyPhiKron cert) a α :=
            (le_max_left _ _).trans (le_max_left _ _)
          exact h1.trans (h2.trans (polyCert_sym4_le_envelopePhi hg a α))
    | polySwap idx =>
      rw [hat] at hok; dsimp only at hok
      cases hg : getOpt polyCerts idx with
      | none => rw [hg] at hok; simp at hok
      | some cert =>
        rw [hg] at hok; dsimp only at hok
        split_ifs at hok with hpD hokS
        · simp at hok
        · simp at hok
        have hpD' : Nat.blt 0 cert.pDen = true := by cases h0 : Nat.blt 0 cert.pDen <;> simp_all
        have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD'
        rcases hsl : polySliceAtA aNum aDen cert.deg (swapPTerms cert.pTerms) with ⟨py, okS⟩
        rw [hsl] at hok hokS
        cases okS with
        | false => simp at hokS
        | true =>
          injection hok with hp hrest; injection hrest with hS _
          subst hp; subst hS
          have hS_eq : ((withInt (intPow (Int.ofNat aDen) cert.deg * Int.ofNat cert.pDen) id : Int) : ℝ) =
              (aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) := by
            rw [withInt_eq]; simp [intPow_cast]
          rw [hS_eq]
          refine ⟨by positivity, ?_⟩
          rw [evalPoly1_polyToMode mode _ hα, polySubAffineS_eq, evalPoly1_polySubAffine (hden := by norm_num)]
          simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_pow, one_mul, div_one]
          have hpy : evalPoly1 py (-1 + 2 * α) = (aDen : ℝ) ^ cert.deg * evalPolyXY cert.pTerms (2 * α - 1) (2 * a - 1) := by
            have := polySliceAtA_sound aNum aDen cert.deg haD_pos.ne' (swapPTerms cert.pTerms) (2 * α - 1) (by rw [hsl])
            rw [hsl, evalPolyXY_swapPTerms] at this
            simpa [a, show -1 + 2 * α = 2 * α - 1 by ring] using this
          rw [hpy]
          have heq : (aDen : ℝ) ^ cert.deg * evalPolyXY cert.pTerms (2 * α - 1) (2 * a - 1) =
              (aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * evalPolyAB cert.pTerms cert.pDen α a := by
            unfold evalPolyAB; field_simp [hpD_pos.ne']
          rw [heq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : evalPolyAB cert.pTerms cert.pDen α a ≤ polyPhiKron cert α a := le_max_left _ _
          have h2 : polyPhiKron cert α a ≤ sym4Phi (polyPhiKron cert) a α :=
            (le_max_right _ _).trans (le_max_left _ _)
          exact h1.trans (h2.trans (polyCert_sym4_le_envelopePhi hg a α))
    | polyDual idx =>
      rw [hat] at hok; dsimp only at hok
      cases hg : getOpt polyCerts idx with
      | none => rw [hg] at hok; simp at hok
      | some cert =>
        rw [hg] at hok; dsimp only at hok
        split_ifs at hok with hpD hokS
        · simp at hok
        · simp at hok
        have hpD' : Nat.blt 0 cert.pDen = true := by cases h0 : Nat.blt 0 cert.pDen <;> simp_all
        have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD'
        rcases hsl : polySliceAtA (Int.ofNat aDen - aNum) aDen cert.deg cert.pTerms with ⟨py, okS⟩
        rw [hsl] at hok hokS
        cases okS with
        | false => simp at hokS
        | true =>
          injection hok with hp hrest; injection hrest with hS _
          subst hp; subst hS
          have hS_eq : ((withInt (Int.ofNat aDen * intPow (Int.ofNat aDen) cert.deg * Int.ofNat cert.pDen) id : Int) : ℝ) =
              (aDen : ℝ) * (aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) := by
            rw [withInt_eq]; simp [intPow_cast]
          rw [hS_eq]
          refine ⟨by positivity, ?_⟩
          rw [evalPoly1_polyToMode mode _ hα, evalPoly1_polyAdd, evalPoly1_polyScale,
              polySubAffineS_eq, evalPoly1_polySubAffine (hden := by norm_num)]
          simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.ofNat_eq_natCast, Int.cast_natCast,
            one_pow, one_mul, div_one]
          have hpy : evalPoly1 py (1 + (-2) * α) =
              (aDen : ℝ) ^ cert.deg * evalPolyXY cert.pTerms (2 * (1 - a) - 1) (2 * (1 - α) - 1) := by
            have := polySliceAtA_sound (Int.ofNat aDen - aNum) aDen cert.deg haD_pos.ne'
              cert.pTerms (2 * (1 - α) - 1) (by rw [hsl])
            rw [hsl] at this
            have hx : 2 * (((Int.ofNat aDen - aNum : Int) : ℝ) / (aDen : ℝ)) - 1 = 2 * (1 - a) - 1 := by
              simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, a]; field_simp [haD_pos.ne']
            have hy : 1 + (-2 : ℝ) * α = 2 * (1 - α) - 1 := by ring
            rw [hx] at this; rwa [hy]
          rw [hpy]
          simp only [evalPoly1, withInt_eq, id, mul_zero, add_zero, Int.cast_mul, Int.cast_sub,
            Int.cast_natCast, intPow_cast]
          have heq : (aDen : ℝ) * ((aDen : ℝ) ^ cert.deg *
                evalPolyXY cert.pTerms (2 * (1 - a) - 1) (2 * (1 - α) - 1)) +
              ((aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * ((aNum : ℝ) - (aDen : ℝ)) +
                α * ((aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * (aDen : ℝ))) =
              (aDen : ℝ) * (aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) *
                (a + α - 1 + evalPolyAB cert.pTerms cert.pDen (1 - a) (1 - α)) := by
            unfold evalPolyAB; dsimp [a]; field_simp [haD_pos.ne', hpD_pos.ne']; ring
          rw [heq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : a + α - 1 + evalPolyAB cert.pTerms cert.pDen (1 - a) (1 - α) ≤
              dualPhi (polyPhiKron cert) a α :=
            (add_le_add le_rfl (le_max_left _ _)).trans (le_max_right _ _)
          have h2 : dualPhi (polyPhiKron cert) a α ≤ sym4Phi (polyPhiKron cert) a α :=
            (le_max_left _ _).trans (le_max_right _ _)
          exact h1.trans (h2.trans (polyCert_sym4_le_envelopePhi hg a α))
    | polyDualSwap idx =>
      rw [hat] at hok; dsimp only at hok
      cases hg : getOpt polyCerts idx with
      | none => rw [hg] at hok; simp at hok
      | some cert =>
        rw [hg] at hok; dsimp only at hok
        split_ifs at hok with hpD hokS
        · simp at hok
        · simp at hok
        have hpD' : Nat.blt 0 cert.pDen = true := by cases h0 : Nat.blt 0 cert.pDen <;> simp_all
        have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD'
        rcases hsl : polySliceAtA (Int.ofNat aDen - aNum) aDen cert.deg (swapPTerms cert.pTerms) with ⟨py, okS⟩
        rw [hsl] at hok hokS
        cases okS with
        | false => simp at hokS
        | true =>
          injection hok with hp hrest; injection hrest with hS _
          subst hp; subst hS
          have hS_eq : ((withInt (Int.ofNat aDen * intPow (Int.ofNat aDen) cert.deg * Int.ofNat cert.pDen) id : Int) : ℝ) =
              (aDen : ℝ) * (aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) := by
            rw [withInt_eq]; simp [intPow_cast]
          rw [hS_eq]
          refine ⟨by positivity, ?_⟩
          rw [evalPoly1_polyToMode mode _ hα, evalPoly1_polyAdd, evalPoly1_polyScale,
              polySubAffineS_eq, evalPoly1_polySubAffine (hden := by norm_num)]
          simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.ofNat_eq_natCast, Int.cast_natCast,
            one_pow, one_mul, div_one]
          have hpy : evalPoly1 py (1 + (-2) * α) =
              (aDen : ℝ) ^ cert.deg * evalPolyXY cert.pTerms (2 * (1 - α) - 1) (2 * (1 - a) - 1) := by
            have := polySliceAtA_sound (Int.ofNat aDen - aNum) aDen cert.deg haD_pos.ne'
              (swapPTerms cert.pTerms) (2 * (1 - α) - 1) (by rw [hsl])
            rw [hsl, evalPolyXY_swapPTerms] at this
            have hx : 2 * (((Int.ofNat aDen - aNum : Int) : ℝ) / (aDen : ℝ)) - 1 = 2 * (1 - a) - 1 := by
              simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, a]; field_simp [haD_pos.ne']
            have hy : 1 + (-2 : ℝ) * α = 2 * (1 - α) - 1 := by ring
            rw [hx] at this; rwa [hy]
          rw [hpy]
          simp only [evalPoly1, withInt_eq, id, mul_zero, add_zero, Int.cast_mul, Int.cast_sub,
            Int.cast_natCast, intPow_cast]
          have heq : (aDen : ℝ) * ((aDen : ℝ) ^ cert.deg *
                evalPolyXY cert.pTerms (2 * (1 - α) - 1) (2 * (1 - a) - 1)) +
              ((aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * ((aNum : ℝ) - (aDen : ℝ)) +
                α * ((aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * (aDen : ℝ))) =
              (aDen : ℝ) * (aDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) *
                (α + a - 1 + evalPolyAB cert.pTerms cert.pDen (1 - α) (1 - a)) := by
            unfold evalPolyAB; dsimp [a]; field_simp [haD_pos.ne', hpD_pos.ne']; ring
          rw [heq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : α + a - 1 + evalPolyAB cert.pTerms cert.pDen (1 - α) (1 - a) ≤
              dualPhi (polyPhiKron cert) α a :=
            (add_le_add le_rfl (le_max_left _ _)).trans (le_max_right _ _)
          have h2 : dualPhi (polyPhiKron cert) α a ≤ sym4Phi (polyPhiKron cert) a α :=
            (le_max_right _ _).trans (le_max_right _ _)
          exact h1.trans (h2.trans (polyCert_sym4_le_envelopePhi hg a α))
    | sqrtOrig idx =>
      rw [hat] at hok; dsimp only at hok
      cases mode with
      | linAlpha => simp at hok
      | sqrtOneSub => simp at hok
      | sqrtAlpha =>
        dsimp only at hok
        cases hg : getOpt sqrtCerts idx with
        | none => rw [hg] at hok; simp at hok
        | some cert =>
          rw [hg] at hok; dsimp only at hok
          split_ifs at hok with hchk hokS
          · simp at hok
          · simp at hok
          have hchk' : PolySOSEval.band (Nat.blt 0 cert.pDen)
              (checkSqrtEnc aNum aDen hint.cLo hint.cHi hint.cDen) = true := by
            cases h0 : PolySOSEval.band (Nat.blt 0 cert.pDen) _ <;> simp_all
          obtain ⟨hpD, henc⟩ := (band_eq_true_iff _ _).mp hchk'
          have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD
          obtain ⟨_, hcD_pos, hcLo0, hcLo, hcHi⟩ := checkSqrtEnc_sound henc
          rcases hsl : sqrtSliceVLo hint.cLo hint.cHi hint.cDen cert.deg cert.pTerms with ⟨pv, okS⟩
          rw [hsl] at hok hokS
          cases okS with
          | false => simp at hokS
          | true =>
            injection hok with hp hrest; injection hrest with hS _
            subst hp; subst hS
            have hS_eq : ((withInt (intPow (Int.ofNat hint.cDen) cert.deg * Int.ofNat cert.pDen) id : Int) : ℝ) =
                (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) := by
              rw [withInt_eq]; simp [intPow_cast]
            rw [hS_eq]
            refine ⟨by positivity, ?_⟩
            have hle := sqrtSliceVLo_sound' hint.cLo hint.cHi hint.cDen cert.deg hcD_pos cert.pTerms
              hcLo0 hcLo hcHi (Real.sqrt_nonneg α) (by rw [hsl])
            rw [hsl] at hle
            dsimp only [modeCoord]
            refine hle.trans ?_
            have heq : (hint.cDen : ℝ) ^ cert.deg * evalPolyXY cert.pTerms (Real.sqrt a) (Real.sqrt α) =
                (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * evalSqrtAB cert.pTerms cert.pDen a α := by
              unfold evalSqrtAB; field_simp [hpD_pos.ne']
            rw [heq]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans
              (sqrtCert_sym4_le_envelopePhi hg a α)
    | sqrtSwap idx =>
      rw [hat] at hok; dsimp only at hok
      cases mode with
      | linAlpha => simp at hok
      | sqrtOneSub => simp at hok
      | sqrtAlpha =>
        dsimp only at hok
        cases hg : getOpt sqrtCerts idx with
        | none => rw [hg] at hok; simp at hok
        | some cert =>
          rw [hg] at hok; dsimp only at hok
          split_ifs at hok with hchk hokS
          · simp at hok
          · simp at hok
          have hchk' : PolySOSEval.band (Nat.blt 0 cert.pDen)
              (checkSqrtEnc aNum aDen hint.cLo hint.cHi hint.cDen) = true := by
            cases h0 : PolySOSEval.band (Nat.blt 0 cert.pDen) _ <;> simp_all
          obtain ⟨hpD, henc⟩ := (band_eq_true_iff _ _).mp hchk'
          have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD
          obtain ⟨_, hcD_pos, hcLo0, hcLo, hcHi⟩ := checkSqrtEnc_sound henc
          rcases hsl : sqrtSliceVLo hint.cLo hint.cHi hint.cDen cert.deg (swapPTerms cert.pTerms) with ⟨pv, okS⟩
          rw [hsl] at hok hokS
          cases okS with
          | false => simp at hokS
          | true =>
            injection hok with hp hrest; injection hrest with hS _
            subst hp; subst hS
            have hS_eq : ((withInt (intPow (Int.ofNat hint.cDen) cert.deg * Int.ofNat cert.pDen) id : Int) : ℝ) =
                (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) := by
              rw [withInt_eq]; simp [intPow_cast]
            rw [hS_eq]
            refine ⟨by positivity, ?_⟩
            have hle := sqrtSliceVLo_sound' hint.cLo hint.cHi hint.cDen cert.deg hcD_pos
              (swapPTerms cert.pTerms) hcLo0 hcLo hcHi (Real.sqrt_nonneg α) (by rw [hsl])
            rw [hsl, evalPolyXY_swapPTerms] at hle
            dsimp only [modeCoord]
            refine hle.trans ?_
            have heq : (hint.cDen : ℝ) ^ cert.deg * evalPolyXY cert.pTerms (Real.sqrt α) (Real.sqrt a) =
                (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * evalSqrtAB cert.pTerms cert.pDen α a := by
              unfold evalSqrtAB; field_simp [hpD_pos.ne']
            rw [heq]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans
              (sqrtCert_sym4_le_envelopePhi hg a α)
    | sqrtDual idx =>
      rw [hat] at hok; dsimp only at hok
      cases mode with
      | linAlpha => simp at hok
      | sqrtAlpha => simp at hok
      | sqrtOneSub =>
        dsimp only at hok
        cases hg : getOpt sqrtCerts idx with
        | none => rw [hg] at hok; simp at hok
        | some cert =>
          rw [hg] at hok; dsimp only at hok
          split_ifs at hok with hchk hokS
          · simp at hok
          · simp at hok
          have hchk' : PolySOSEval.band (Nat.blt 0 cert.pDen)
              (checkSqrtEnc (Int.ofNat aDen - aNum) aDen hint.cLo hint.cHi hint.cDen) = true := by
            cases h0 : PolySOSEval.band (Nat.blt 0 cert.pDen) _ <;> simp_all
          obtain ⟨hpD, henc⟩ := (band_eq_true_iff _ _).mp hchk'
          have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD
          obtain ⟨_, hcD_pos, hcLo0, hcLo, hcHi⟩ := checkSqrtEnc_sound henc
          have h1ma : ((Int.ofNat aDen - aNum : Int) : ℝ) / (aDen : ℝ) = 1 - a := by
            simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, a]; field_simp [haD_pos.ne']
          rw [h1ma] at hcLo hcHi
          rcases hsl : sqrtSliceVLo hint.cLo hint.cHi hint.cDen cert.deg cert.pTerms with ⟨pw, okS⟩
          rw [hsl] at hok hokS
          cases okS with
          | false => simp at hokS
          | true =>
            injection hok with hp hrest; injection hrest with hS _
            subst hp; subst hS
            have hS_eq : ((withInt (Int.ofNat aDen * intPow (Int.ofNat hint.cDen) cert.deg *
                Int.ofNat cert.pDen) id : Int) : ℝ) =
                (aDen : ℝ) * (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) := by
              rw [withInt_eq]; simp [intPow_cast]
            rw [hS_eq]
            refine ⟨by positivity, ?_⟩
            have hle := sqrtSliceVLo_sound' hint.cLo hint.cHi hint.cDen cert.deg hcD_pos cert.pTerms
              hcLo0 hcLo hcHi (Real.sqrt_nonneg (1 - α)) (by rw [hsl])
            rw [hsl] at hle
            dsimp only [modeCoord]
            rw [evalPoly1_polyAdd, evalPoly1_polyScale]
            have hpw : ((Int.ofNat aDen : Int) : ℝ) * evalPoly1 pw (Real.sqrt (1 - α)) ≤
                (aDen : ℝ) * ((hint.cDen : ℝ) ^ cert.deg *
                  evalPolyXY cert.pTerms (Real.sqrt (1 - a)) (Real.sqrt (1 - α))) := by
              simpa using mul_le_mul_of_nonneg_left hle haD_pos.le
            have hw2 : Real.sqrt (1 - α) * Real.sqrt (1 - α) = 1 - α :=
              Real.mul_self_sqrt (by linarith [hα.2])
            have hlin : evalPoly1 [withInt (intPow (Int.ofNat hint.cDen) cert.deg * Int.ofNat cert.pDen * aNum) id,
                0, withInt (-(intPow (Int.ofNat hint.cDen) cert.deg * Int.ofNat cert.pDen * Int.ofNat aDen)) id]
                (Real.sqrt (1 - α)) =
                (aDen : ℝ) * (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * (a + α - 1) := by
              simp only [evalPoly1, withInt_eq, id, mul_zero, add_zero, zero_add, Int.cast_mul,
                Int.cast_neg, Int.cast_zero, Int.ofNat_eq_natCast, Int.cast_natCast, intPow_cast]
              have : Real.sqrt (1 - α) * (Real.sqrt (1 - α) * -((hint.cDen : ℝ) ^ cert.deg *
                  (cert.pDen : ℝ) * (aDen : ℝ))) =
                  -((1 - α) * ((hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * (aDen : ℝ))) := by
                rw [← mul_assoc, hw2]; ring
              rw [this]; dsimp [a]; field_simp [haD_pos.ne']; ring
            rw [hlin]
            have heq : (aDen : ℝ) * ((hint.cDen : ℝ) ^ cert.deg *
                  evalPolyXY cert.pTerms (Real.sqrt (1 - a)) (Real.sqrt (1 - α))) +
                (aDen : ℝ) * (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * (a + α - 1) =
                (aDen : ℝ) * (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) *
                  (a + α - 1 + evalSqrtAB cert.pTerms cert.pDen (1 - a) (1 - α)) := by
              unfold evalSqrtAB; field_simp [hpD_pos.ne']; ring
            refine (add_le_add hpw le_rfl).trans ?_
            rw [heq]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : a + α - 1 + evalSqrtAB cert.pTerms cert.pDen (1 - a) (1 - α) ≤
                dualPhi (sqrtPhiKron cert) a α :=
              (add_le_add le_rfl (le_max_left _ _)).trans (le_max_right _ _)
            exact (h1.trans ((le_max_left _ _).trans (le_max_right _ _))).trans
              (sqrtCert_sym4_le_envelopePhi hg a α)
    | sqrtDualSwap idx =>
      rw [hat] at hok; dsimp only at hok
      cases mode with
      | linAlpha => simp at hok
      | sqrtAlpha => simp at hok
      | sqrtOneSub =>
        dsimp only at hok
        cases hg : getOpt sqrtCerts idx with
        | none => rw [hg] at hok; simp at hok
        | some cert =>
          rw [hg] at hok; dsimp only at hok
          split_ifs at hok with hchk hokS
          · simp at hok
          · simp at hok
          have hchk' : PolySOSEval.band (Nat.blt 0 cert.pDen)
              (checkSqrtEnc (Int.ofNat aDen - aNum) aDen hint.cLo hint.cHi hint.cDen) = true := by
            cases h0 : PolySOSEval.band (Nat.blt 0 cert.pDen) _ <;> simp_all
          obtain ⟨hpD, henc⟩ := (band_eq_true_iff _ _).mp hchk'
          have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD
          obtain ⟨_, hcD_pos, hcLo0, hcLo, hcHi⟩ := checkSqrtEnc_sound henc
          have h1ma : ((Int.ofNat aDen - aNum : Int) : ℝ) / (aDen : ℝ) = 1 - a := by
            simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, a]; field_simp [haD_pos.ne']
          rw [h1ma] at hcLo hcHi
          rcases hsl : sqrtSliceVLo hint.cLo hint.cHi hint.cDen cert.deg (swapPTerms cert.pTerms) with ⟨pw, okS⟩
          rw [hsl] at hok hokS
          cases okS with
          | false => simp at hokS
          | true =>
            injection hok with hp hrest; injection hrest with hS _
            subst hp; subst hS
            have hS_eq : ((withInt (Int.ofNat aDen * intPow (Int.ofNat hint.cDen) cert.deg *
                Int.ofNat cert.pDen) id : Int) : ℝ) =
                (aDen : ℝ) * (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) := by
              rw [withInt_eq]; simp [intPow_cast]
            rw [hS_eq]
            refine ⟨by positivity, ?_⟩
            have hle := sqrtSliceVLo_sound' hint.cLo hint.cHi hint.cDen cert.deg hcD_pos
              (swapPTerms cert.pTerms) hcLo0 hcLo hcHi (Real.sqrt_nonneg (1 - α)) (by rw [hsl])
            rw [hsl, evalPolyXY_swapPTerms] at hle
            dsimp only [modeCoord]
            rw [evalPoly1_polyAdd, evalPoly1_polyScale]
            have hpw : ((Int.ofNat aDen : Int) : ℝ) * evalPoly1 pw (Real.sqrt (1 - α)) ≤
                (aDen : ℝ) * ((hint.cDen : ℝ) ^ cert.deg *
                  evalPolyXY cert.pTerms (Real.sqrt (1 - α)) (Real.sqrt (1 - a))) := by
              simpa using mul_le_mul_of_nonneg_left hle haD_pos.le
            have hw2 : Real.sqrt (1 - α) * Real.sqrt (1 - α) = 1 - α :=
              Real.mul_self_sqrt (by linarith [hα.2])
            have hlin : evalPoly1 [withInt (intPow (Int.ofNat hint.cDen) cert.deg * Int.ofNat cert.pDen * aNum) id,
                0, withInt (-(intPow (Int.ofNat hint.cDen) cert.deg * Int.ofNat cert.pDen * Int.ofNat aDen)) id]
                (Real.sqrt (1 - α)) =
                (aDen : ℝ) * (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * (α + a - 1) := by
              simp only [evalPoly1, withInt_eq, id, mul_zero, add_zero, zero_add, Int.cast_mul,
                Int.cast_neg, Int.cast_zero, Int.ofNat_eq_natCast, Int.cast_natCast, intPow_cast]
              have : Real.sqrt (1 - α) * (Real.sqrt (1 - α) * -((hint.cDen : ℝ) ^ cert.deg *
                  (cert.pDen : ℝ) * (aDen : ℝ))) =
                  -((1 - α) * ((hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * (aDen : ℝ))) := by
                rw [← mul_assoc, hw2]; ring
              rw [this]; dsimp [a]; field_simp [haD_pos.ne']; ring
            rw [hlin]
            have heq : (aDen : ℝ) * ((hint.cDen : ℝ) ^ cert.deg *
                  evalPolyXY cert.pTerms (Real.sqrt (1 - α)) (Real.sqrt (1 - a))) +
                (aDen : ℝ) * (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) * (α + a - 1) =
                (aDen : ℝ) * (hint.cDen : ℝ) ^ cert.deg * (cert.pDen : ℝ) *
                  (α + a - 1 + evalSqrtAB cert.pTerms cert.pDen (1 - α) (1 - a)) := by
              unfold evalSqrtAB; field_simp [hpD_pos.ne']; ring
            refine (add_le_add hpw le_rfl).trans ?_
            rw [heq]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : α + a - 1 + evalSqrtAB cert.pTerms cert.pDen (1 - α) (1 - a) ≤
                dualPhi (sqrtPhiKron cert) α a :=
              (add_le_add le_rfl (le_max_left _ _)).trans (le_max_right _ _)
            exact (h1.trans ((le_max_right _ _).trans (le_max_right _ _))).trans
              (sqrtCert_sym4_le_envelopePhi hg a α)
  · simp [haD] at hok

private lemma resolveVarInterval_sound {aLo aHi : Int} {segDen : Nat} {mode : VarMode}
    {tLo tHi : Int} {tDen : Nat} {lo hi : Int} {den : Nat}
    (h : resolveVarInterval aLo aHi segDen mode tLo tHi tDen = (lo, hi, den, true)) :
    (0 : ℝ) < (segDen : ℝ) ∧ (0 : ℝ) ≤ (aLo : ℝ) / (segDen : ℝ) ∧
    (aHi : ℝ) / (segDen : ℝ) ≤ 1 ∧ lo ≤ hi ∧ (0 : ℝ) < (den : ℝ) ∧
    ∀ α ∈ Icc ((aLo : ℝ) / (segDen : ℝ)) ((aHi : ℝ) / (segDen : ℝ)),
      α ∈ Icc (0 : ℝ) 1 ∧ modeCoord mode α ∈ Icc ((lo : ℝ) / (den : ℝ)) ((hi : ℝ) / (den : ℝ)) := by
  unfold resolveVarInterval at h
  dsimp only at h
  split_ifs at h with hokA
  · simp at h
  have hokA' : PolySOSEval.band (Nat.blt 0 segDen)
      (PolySOSEval.band (intNonneg aLo)
        (PolySOSEval.band (intLt aLo aHi) (intLe aHi (Int.ofNat segDen)))) = true := by
    cases h0 : PolySOSEval.band (Nat.blt 0 segDen) _ <;> simp_all
  obtain ⟨hsD, hokA'⟩ := (band_eq_true_iff _ _).mp hokA'
  obtain ⟨ha0, hokA'⟩ := (band_eq_true_iff _ _).mp hokA'
  obtain ⟨halt, ha1⟩ := (band_eq_true_iff _ _).mp hokA'
  have hsD_pos : (0 : ℝ) < (segDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hsD
  have haLo0 : (0 : ℝ) ≤ (aLo : ℝ) / (segDen : ℝ) := div_nonneg (intNonneg_sound ha0) hsD_pos.le
  have haHi1 : (aHi : ℝ) / (segDen : ℝ) ≤ 1 := by
    rw [div_le_one hsD_pos]; simpa using intLe_sound ha1
  have halt_i : aLo < aHi := by exact_mod_cast intLt_sound halt
  cases mode with
  | linAlpha =>
    dsimp only at h
    injection h with h1 hr1; injection hr1 with h2 hr2; injection hr2 with h3 _
    subst h1 h2 h3
    exact ⟨hsD_pos, haLo0, haHi1, le_of_lt halt_i, hsD_pos, fun α hα =>
      ⟨⟨le_trans haLo0 hα.1, le_trans hα.2 haHi1⟩, hα⟩⟩
  | sqrtAlpha =>
    dsimp only at h
    injection h with h1 hr1; injection hr1 with h2 hr2; injection hr2 with h3 henc
    subst h1 h2 h3
    obtain ⟨_, hvD_pos, _, hvlt, hmem⟩ := checkSqrtIccEnc_sound henc
    exact ⟨hsD_pos, haLo0, haHi1, le_of_lt hvlt, hvD_pos, fun α hα =>
      ⟨⟨le_trans haLo0 hα.1, le_trans hα.2 haHi1⟩, hmem α hα⟩⟩
  | sqrtOneSub =>
    dsimp only at h
    injection h with h1 hr1; injection hr1 with h2 hr2; injection hr2 with h3 henc
    subst h1 h2 h3
    obtain ⟨_, hvD_pos, _, hvlt, hmem⟩ := checkSqrtIccEnc_sound henc
    refine ⟨hsD_pos, haLo0, haHi1, le_of_lt hvlt, hvD_pos, fun α hα => ?_⟩
    refine ⟨⟨le_trans haLo0 hα.1, le_trans hα.2 haHi1⟩, hmem (1 - α) ?_⟩
    have e1 : ((Int.ofNat segDen - aHi : Int) : ℝ) / (segDen : ℝ) = 1 - (aHi : ℝ) / (segDen : ℝ) := by
      simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp [hsD_pos.ne']
    have e2 : ((Int.ofNat segDen - aLo : Int) : ℝ) / (segDen : ℝ) = 1 - (aLo : ℝ) / (segDen : ℝ) := by
      simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp [hsD_pos.ne']
    rw [e1, e2]; exact ⟨by linarith [hα.2], by linarith [hα.1]⟩

private lemma checkSegU1D_sound {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {mu tau uBound : QVal} {seg : SegU1D}
    (hmu : qValid mu = true) (htau : qValid tau = true) (huB : qValid uBound = true)
    (hseg : checkSegU1D polyCerts sqrtCerts mu tau uBound seg = true) :
    qValid ⟨seg.aLo, seg.segDen⟩ = true ∧ qValid ⟨seg.aHi, seg.segDen⟩ = true ∧
    ∀ α ∈ Icc (evalQVal ⟨seg.aLo, seg.segDen⟩) (evalQVal ⟨seg.aHi, seg.segDen⟩),
      lorenzObj (envelopePhi polyCerts sqrtCerts) (evalQVal tau) (evalQVal mu) α ≤ evalQVal uBound := by
  unfold checkSegU1D at hseg
  rcases hrv : resolveVarInterval seg.aLo seg.aHi seg.segDen seg.mode seg.tLo seg.tHi seg.tDen with
    ⟨tLo, tHi, tDen, okV⟩
  rw [hrv] at hseg
  cases okV with
  | false => simp at hseg
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hseg
    obtain ⟨hsD_pos, _, _, htle, _, htmem⟩ := resolveVarInterval_sound hrv
    rcases hat : atomLowerPoly1D polyCerts sqrtCerts (Int.ofNat mu.den - mu.num) mu.den seg.mode seg.hint with
      ⟨pA, sA, okA⟩
    rw [hat] at hseg
    cases okA with
    | false => simp at hseg
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hseg
      have hsD_v : qValid ⟨seg.aLo, seg.segDen⟩ = true := (blt_eq_true_iff _ _).mpr (by exact_mod_cast hsD_pos)
      refine ⟨hsD_v, hsD_v, fun α hα => ?_⟩
      obtain ⟨hα01, ht_mem⟩ := htmem α hα
      obtain ⟨hsA_pos, hA_le⟩ := atomLowerPoly1D_sound hat hα01
      rw [checkPolyNonnegIccS_eq] at hseg
      have hpoly := checkPolyNonnegIcc_sound hseg htle (modeCoord seg.mode α) ht_mem
      rw [evalPoly1_polyAdd, evalPoly1_polyScale, evalPoly1_polyToMode seg.mode _ hα01] at hpoly
      simp only [evalPoly1, withInt_eq, id, mul_zero, add_zero, Int.cast_mul, Int.cast_neg,
        Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast] at hpoly
      have hmuD_pos := qValid_pos hmu
      have htauD_pos := qValid_pos htau
      have huD_pos := qValid_pos huB
      have h1mu : ((Int.ofNat mu.den - mu.num : Int) : ℝ) / (mu.den : ℝ) = 1 - evalQVal mu := by
        unfold evalQVal; simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp [hmuD_pos.ne']
      rw [h1mu] at hA_le
      have hcomb : 0 ≤ (tau.den : ℝ) * (uBound.den : ℝ) *
          ((sA : ℝ) * envelopePhi polyCerts sqrtCerts (1 - evalQVal mu) α) +
          ((sA : ℝ) * (tau.den : ℝ) * (uBound.num : ℝ) +
            α * -((sA : ℝ) * ((tau.den : ℝ) - (tau.num : ℝ)) * (uBound.den : ℝ))) :=
        hpoly.trans (add_le_add (mul_le_mul_of_nonneg_left hA_le (mul_nonneg htauD_pos.le huD_pos.le)) le_rfl)
      have hfact : (sA : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) *
          (evalQVal uBound - lorenzObj (envelopePhi polyCerts sqrtCerts) (evalQVal tau) (evalQVal mu) α) =
          (tau.den : ℝ) * (uBound.den : ℝ) *
            ((sA : ℝ) * envelopePhi polyCerts sqrtCerts (1 - evalQVal mu) α) +
          ((sA : ℝ) * (tau.den : ℝ) * (uBound.num : ℝ) +
            α * -((sA : ℝ) * ((tau.den : ℝ) - (tau.num : ℝ)) * (uBound.den : ℝ))) := by
        unfold lorenzObj evalQVal; field_simp [htauD_pos.ne', huD_pos.ne']; ring
      have hpos : (0 : ℝ) < (sA : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) := by positivity
      linarith [nonneg_of_mul_nonneg_right (by rw [hfact]; exact hcomb) hpos]

private lemma checkSegsU1DFrom_sound {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {mu tau uBound : QVal} (hmu : qValid mu = true) (htau : qValid tau = true) (huB : qValid uBound = true)
    (cur : QVal) (segs : List SegU1D)
    (h : checkSegsU1DFrom polyCerts sqrtCerts mu tau uBound cur segs = true)
    (hne : segs ≠ []) :
    ∀ α ∈ Icc (evalQVal cur) 1,
      lorenzObj (envelopePhi polyCerts sqrtCerts) (evalQVal tau) (evalQVal mu) α ≤ evalQVal uBound := by
  induction segs generalizing cur with
  | nil => exact absurd rfl hne
  | cons seg rest ih =>
    unfold checkSegsU1DFrom at h
    obtain ⟨heq, hrest⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hseg, htail⟩ := (band_eq_true_iff _ _).mp hrest
    have hcur_eq : evalQVal cur = evalQVal ⟨seg.aLo, seg.segDen⟩ := (qEq_sound heq).2.2
    obtain ⟨_, _, hseg_le⟩ := checkSegU1D_sound hmu htau huB hseg
    intro α hα
    by_cases hle : α ≤ evalQVal ⟨seg.aHi, seg.segDen⟩
    · exact hseg_le α ⟨by linarith [hα.1, hcur_eq], hle⟩
    · cases rest with
      | nil =>
        unfold checkSegsU1DFrom at htail
        have h1 : evalQVal ⟨seg.aHi, seg.segDen⟩ = 1 := by
          simpa [evalQVal] using (qEq_sound htail).2.2
        linarith [hα.2]
      | cons seg2 rest2 =>
        exact ih ⟨seg.aHi, seg.segDen⟩ htail (List.cons_ne_nil _ _) α ⟨le_of_not_ge hle, hα.2⟩

/-- **Soundness of Multi-Atom Piecewise 1D Verifier (`U_Phi_le_of_checkU1DEnv`):** -/
theorem U_Phi_le_of_checkU1DEnv {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {cert : U1DEnvCert} (h : checkU1DEnv polyCerts sqrtCerts cert = true) :
    U_Phi (envelopePhi polyCerts sqrtCerts) (evalQVal cert.tau) (evalQVal cert.mu) ≤
      evalQVal cert.uBound := by
  unfold checkU1DEnv at h
  obtain ⟨hokP, hsegs⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hmu_nn, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨htau_v, huB_v⟩ := (band_eq_true_iff _ _).mp hokP
  have hne : cert.segs ≠ [] := by
    intro hemp; rw [hemp] at hsegs; unfold checkSegsU1DFrom at hsegs
    have h01 := (qEq_sound hsegs).2.2; simp [evalQVal] at h01
  have hpt := checkSegsU1DFrom_sound (qNonneg_sound hmu_nn).1 htau_v huB_v ⟨0, 1⟩ cert.segs hsegs hne
  have h0 : evalQVal ⟨0, 1⟩ = 0 := by simp [evalQVal]
  rw [h0] at hpt
  unfold U_Phi
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  exact hpt α hα

/-! ## 4. Soundness of `β`-Sliced Multi-Atom Branch Verifier (`checkBranchSliced`) -/

private lemma checkSegBranch1D_sound {r : ℝ}
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    (hEnv : TwoPointValid r (envelopePhi polyCerts sqrtCerts))
    {bLo bHi : Int} {bDen : Nat} {wa wb tau uBound : QVal} {seg : SegBranch1D}
    (hbD : (0 : ℝ) < (bDen : ℝ))
    (hb1 : -1 ≤ (bLo : ℝ) / (bDen : ℝ)) (hb2 : (bHi : ℝ) / (bDen : ℝ) ≤ 1)
    (hwa : qNonneg wa = true) (hwb : qNonneg wb = true)
    (htau : qValid tau = true) (huB : qValid uBound = true)
    (hseg : checkSegBranch1D polyCerts sqrtCerts bLo bHi bDen wa wb tau uBound seg = true) :
    ∀ β ∈ Icc ((bLo : ℝ) / (bDen : ℝ)) ((bHi : ℝ) / (bDen : ℝ)),
    ∀ α ∈ Icc (evalQVal ⟨seg.aLo, seg.segDen⟩) (evalQVal ⟨seg.aHi, seg.segDen⟩),
      lorenzBranchG (evalQVal wa) (evalQVal wb) (envelopePhi polyCerts sqrtCerts)
        (evalQVal tau) β α ≤ evalQVal uBound := by
  unfold checkSegBranch1D at hseg
  rcases hrv : resolveVarInterval seg.aLo seg.aHi seg.segDen seg.mode seg.tLo seg.tHi seg.tDen with
    ⟨tLo, tHi, tDen, okV⟩
  rw [hrv] at hseg
  cases okV with
  | false => simp at hseg
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hseg
    obtain ⟨_, _, _, htle, _, htmem⟩ := resolveVarInterval_sound hrv
    rcases hatP : atomLowerPoly1D polyCerts sqrtCerts (Int.ofNat bDen + bLo) (2 * bDen) seg.mode seg.hintP with
      ⟨pP, sP, okP⟩
    rcases hatM : atomLowerPoly1D polyCerts sqrtCerts (Int.ofNat bDen - bHi) (2 * bDen) seg.mode seg.hintM with
      ⟨pM, sM, okM⟩
    rw [hatP, hatM] at hseg
    dsimp only at hseg
    split_ifs at hseg with hokPM
    have hokPM' : PolySOSEval.band okP okM = true := by cases h0 : PolySOSEval.band okP okM <;> simp_all
    obtain ⟨rfl, rfl⟩ := (band_eq_true_iff _ _).mp hokPM'
    intro β hβ α hα
    obtain ⟨hα01, ht_mem⟩ := htmem α hα
    obtain ⟨hsP_pos, hP_le⟩ := atomLowerPoly1D_sound hatP hα01
    obtain ⟨hsM_pos, hM_le⟩ := atomLowerPoly1D_sound hatM hα01
    rw [checkPolyNonnegIccS_eq] at hseg
    have hpoly := checkPolyNonnegIcc_sound hseg htle (modeCoord seg.mode α) ht_mem
    rw [evalPoly1_polyAdd, evalPoly1_polyAdd, evalPoly1_polyScale, evalPoly1_polyScale,
        evalPoly1_polyToMode seg.mode _ hα01] at hpoly
    simp only [evalPoly1, withInt_eq, id, mul_zero, add_zero, Int.cast_mul, Int.cast_neg,
      Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_ofNat] at hpoly
    -- Rewrite endpoints `(bDen + bLo) / (2 * bDen) = (1 + bLo/bDen)/2` and `(bDen - bHi)/(2 * bDen) = (1 - bHi/bDen)/2`
    have hap_eq : ((Int.ofNat bDen + bLo : Int) : ℝ) / ((2 * bDen : Nat) : ℝ) =
        (1 + (bLo : ℝ) / (bDen : ℝ)) / 2 := by
      simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hbD.ne']
    have ham_eq : ((Int.ofNat bDen - bHi : Int) : ℝ) / ((2 * bDen : Nat) : ℝ) =
        (1 - (bHi : ℝ) / (bDen : ℝ)) / 2 := by
      simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hbD.ne']
    rw [hap_eq] at hP_le
    rw [ham_eq] at hM_le
    -- Apply coordinatewise monotonicity of `envelopePhi` in its first argument!
    have hP_mono : envelopePhi polyCerts sqrtCerts ((1 + (bLo : ℝ) / (bDen : ℝ)) / 2) α ≤
        envelopePhi polyCerts sqrtCerts ((1 + β) / 2) α :=
      hEnv.monotoneOn_left hα01
        ⟨by linarith [hb1], by linarith [hβ.1, hβ.2, hb2]⟩
        ⟨by linarith [hb1, hβ.1], by linarith [hβ.2, hb2]⟩
        (by linarith [hβ.1])
    have hM_mono : envelopePhi polyCerts sqrtCerts ((1 - (bHi : ℝ) / (bDen : ℝ)) / 2) α ≤
        envelopePhi polyCerts sqrtCerts ((1 - β) / 2) α :=
      hEnv.monotoneOn_left hα01
        ⟨by linarith [hb2], by linarith [hb1, hβ.1, hβ.2]⟩
        ⟨by linarith [hβ.2, hb2], by linarith [hb1, hβ.1]⟩
        (by linarith [hβ.2])
    have hP_tot := hP_le.trans (mul_le_mul_of_nonneg_left hP_mono hsP_pos.le)
    have hM_tot := hM_le.trans (mul_le_mul_of_nonneg_left hM_mono hsM_pos.le)
    obtain ⟨hwa_v, hwa_nn⟩ := qNonneg_sound hwa
    obtain ⟨hwb_v, hwb_nn⟩ := qNonneg_sound hwb
    have hwaD_pos := qValid_pos hwa_v
    have hwbD_pos := qValid_pos hwb_v
    have htauD_pos := qValid_pos htau
    have huD_pos := qValid_pos huB
    have hwaN_nn : (0 : ℝ) ≤ (wa.num : ℝ) := by
      have := mul_nonneg hwa_nn hwaD_pos.le; unfold evalQVal at this
      rwa [div_mul_cancel₀ _ hwaD_pos.ne'] at this
    have hwbN_nn : (0 : ℝ) ≤ (wb.num : ℝ) := by
      have := mul_nonneg hwb_nn hwbD_pos.le; unfold evalQVal at this
      rwa [div_mul_cancel₀ _ hwbD_pos.ne'] at this
    have hkP_nn : (0 : ℝ) ≤ 2 * (wa.num : ℝ) * (wb.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sM : ℝ) := by
      positivity
    have hkM_nn : (0 : ℝ) ≤ 2 * (wb.num : ℝ) * (wa.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sP : ℝ) := by
      positivity
    have hcomb : 0 ≤
        (2 * (wa.num : ℝ) * (wb.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sM : ℝ)) *
          ((sP : ℝ) * envelopePhi polyCerts sqrtCerts ((1 + β) / 2) α) +
        (2 * (wb.num : ℝ) * (wa.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sP : ℝ)) *
          ((sM : ℝ) * envelopePhi polyCerts sqrtCerts ((1 - β) / 2) α) +
        (2 * ((wa.den : ℝ) * (wb.den : ℝ) * (sP : ℝ) * (sM : ℝ)) * (tau.den : ℝ) * (uBound.num : ℝ) +
          α * -(((wa.den : ℝ) * (wb.den : ℝ) * (sP : ℝ) * (sM : ℝ)) *
            ((tau.den : ℝ) - (tau.num : ℝ)) * (uBound.den : ℝ))) :=
      hpoly.trans (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hP_tot hkP_nn)
                    (mul_le_mul_of_nonneg_left hM_tot hkM_nn)) le_rfl)
    have hS_pos : (0 : ℝ) < 2 * (wa.den : ℝ) * (wb.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) *
        (sP : ℝ) * (sM : ℝ) := by positivity
    have hfact : 2 * (wa.den : ℝ) * (wb.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sP : ℝ) * (sM : ℝ) *
        (evalQVal uBound - lorenzBranchG (evalQVal wa) (evalQVal wb)
          (envelopePhi polyCerts sqrtCerts) (evalQVal tau) β α) =
        (2 * (wa.num : ℝ) * (wb.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sM : ℝ)) *
          ((sP : ℝ) * envelopePhi polyCerts sqrtCerts ((1 + β) / 2) α) +
        (2 * (wb.num : ℝ) * (wa.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sP : ℝ)) *
          ((sM : ℝ) * envelopePhi polyCerts sqrtCerts ((1 - β) / 2) α) +
        (2 * ((wa.den : ℝ) * (wb.den : ℝ) * (sP : ℝ) * (sM : ℝ)) * (tau.den : ℝ) * (uBound.num : ℝ) +
          α * -(((wa.den : ℝ) * (wb.den : ℝ) * (sP : ℝ) * (sM : ℝ)) *
            ((tau.den : ℝ) - (tau.num : ℝ)) * (uBound.den : ℝ))) := by
      unfold lorenzBranchG evalQVal
      field_simp [hwaD_pos.ne', hwbD_pos.ne', htauD_pos.ne', huD_pos.ne']
      ring
    linarith [nonneg_of_mul_nonneg_right (by rw [hfact]; exact hcomb) hS_pos]

private lemma checkSegsBranchFrom_sound {r : ℝ}
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    (hEnv : TwoPointValid r (envelopePhi polyCerts sqrtCerts))
    {bLo bHi : Int} {bDen : Nat} {wa wb tau uBound : QVal}
    (hbD : (0 : ℝ) < (bDen : ℝ))
    (hb1 : -1 ≤ (bLo : ℝ) / (bDen : ℝ)) (hb2 : (bHi : ℝ) / (bDen : ℝ) ≤ 1)
    (hwa : qNonneg wa = true) (hwb : qNonneg wb = true)
    (htau : qValid tau = true) (huB : qValid uBound = true)
    (cur : QVal) (segs : List SegBranch1D)
    (h : checkSegsBranchFrom polyCerts sqrtCerts bLo bHi bDen wa wb tau uBound cur segs = true)
    (hne : segs ≠ []) :
    ∀ β ∈ Icc ((bLo : ℝ) / (bDen : ℝ)) ((bHi : ℝ) / (bDen : ℝ)),
    ∀ α ∈ Icc (evalQVal cur) 1,
      lorenzBranchG (evalQVal wa) (evalQVal wb) (envelopePhi polyCerts sqrtCerts)
        (evalQVal tau) β α ≤ evalQVal uBound := by
  induction segs generalizing cur with
  | nil => exact absurd rfl hne
  | cons seg rest ih =>
    unfold checkSegsBranchFrom at h
    obtain ⟨heq, hrest⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hseg, htail⟩ := (band_eq_true_iff _ _).mp hrest
    have hcur_eq : evalQVal cur = evalQVal ⟨seg.aLo, seg.segDen⟩ := (qEq_sound heq).2.2
    have hseg_le := checkSegBranch1D_sound hEnv hbD hb1 hb2 hwa hwb htau huB hseg
    intro β hβ α hα
    by_cases hle : α ≤ evalQVal ⟨seg.aHi, seg.segDen⟩
    · exact hseg_le β hβ α ⟨by linarith [hα.1, hcur_eq], hle⟩
    · cases rest with
      | nil =>
        unfold checkSegsBranchFrom at htail
        have h1 : evalQVal ⟨seg.aHi, seg.segDen⟩ = 1 := by
          simpa [evalQVal] using (qEq_sound htail).2.2
        linarith [hα.2]
      | cons seg2 rest2 =>
        exact ih ⟨seg.aHi, seg.segDen⟩ htail (List.cons_ne_nil _ _) β hβ α ⟨le_of_not_ge hle, hα.2⟩

private lemma checkSlicesBetaFrom_sound {r : ℝ}
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    (hEnv : TwoPointValid r (envelopePhi polyCerts sqrtCerts))
    {wa wb tau uBound : QVal}
    (hwa : qNonneg wa = true) (hwb : qNonneg wb = true)
    (htau : qValid tau = true) (huB : qValid uBound = true)
    (cur target : QVal) (slices : List SliceBeta1D)
    (h : checkSlicesBetaFrom polyCerts sqrtCerts wa wb tau uBound cur target slices = true)
    (hne : slices ≠ []) :
    ∀ β ∈ Icc (evalQVal cur) (evalQVal target),
      U_branch (evalQVal wa) (evalQVal wb) (envelopePhi polyCerts sqrtCerts) (evalQVal tau) β ≤
        evalQVal uBound := by
  induction slices generalizing cur with
  | nil => exact absurd rfl hne
  | cons sl rest ih =>
    unfold checkSlicesBetaFrom at h
    obtain ⟨hokSl, hrest⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨heq, hrest⟩ := (band_eq_true_iff _ _).mp hrest
    obtain ⟨hsegs, htail⟩ := (band_eq_true_iff _ _).mp hrest
    obtain ⟨hbD_b, hokSl⟩ := (band_eq_true_iff _ _).mp hokSl
    obtain ⟨hb1_b, hokSl⟩ := (band_eq_true_iff _ _).mp hokSl
    obtain ⟨_, hb2_b⟩ := (band_eq_true_iff _ _).mp hokSl
    have hbD_pos : (0 : ℝ) < (sl.bDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hbD_b
    have hb1 : -1 ≤ (sl.bLo : ℝ) / (sl.bDen : ℝ) := by
      rw [le_div_iff₀ hbD_pos]; have := intLe_sound hb1_b; simp at this; linarith
    have hb2 : (sl.bHi : ℝ) / (sl.bDen : ℝ) ≤ 1 := by
      rw [div_le_one hbD_pos]; simpa using intLe_sound hb2_b
    have hcur_eq : evalQVal cur = (sl.bLo : ℝ) / (sl.bDen : ℝ) := (qEq_sound heq).2.2
    have hsegs_ne : sl.segs ≠ [] := by
      intro hemp; rw [hemp] at hsegs; unfold checkSegsBranchFrom at hsegs
      have h01 := (qEq_sound hsegs).2.2; simp [evalQVal] at h01
    have hpt := checkSegsBranchFrom_sound hEnv hbD_pos hb1 hb2 hwa hwb htau huB ⟨0, 1⟩ sl.segs hsegs hsegs_ne
    have h0 : evalQVal ⟨0, 1⟩ = 0 := by simp [evalQVal]
    rw [h0] at hpt
    intro β hβ
    by_cases hle : β ≤ (sl.bHi : ℝ) / (sl.bDen : ℝ)
    · unfold U_branch
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨α, hα, rfl⟩
      exact hpt β ⟨by linarith [hβ.1, hcur_eq], hle⟩ α hα
    · cases rest with
      | nil =>
        unfold checkSlicesBetaFrom at htail
        have ht_eq : (sl.bHi : ℝ) / (sl.bDen : ℝ) = evalQVal target := (qEq_sound htail).2.2
        linarith [hβ.2]
      | cons sl2 rest2 =>
        exact ih ⟨sl.bHi, sl.bDen⟩ htail (List.cons_ne_nil _ _) β ⟨le_of_not_ge hle, hβ.2⟩

/-- **Soundness of Universal `β`-Sliced Multi-Atom Branch Verifier (`U_branch_le_of_checkBranchSliced`):** -/
theorem U_branch_le_of_checkBranchSliced {r : ℝ}
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    (hEnv : TwoPointValid r (envelopePhi polyCerts sqrtCerts))
    {cert : BranchSlicedCert}
    (h : checkBranchSliced polyCerts sqrtCerts cert = true)
    (hne : cert.slices ≠ []) :
    ∀ β ∈ Icc (evalQVal cert.bLo) (evalQVal cert.bHi),
      U_branch (evalQVal cert.wa) (evalQVal cert.wb) (envelopePhi polyCerts sqrtCerts)
        (evalQVal cert.tau) β ≤ evalQVal cert.uBound := by
  unfold checkBranchSliced at h
  obtain ⟨hokP, hsl⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hwa, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hwb, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨htau, huB⟩ := (band_eq_true_iff _ _).mp hokP
  exact checkSlicesBetaFrom_sound hEnv hwa hwb htau huB cert.bLo cert.bHi cert.slices hsl hne

/-! ## 5. Exact 2D de Casteljau Bernstein Soundness (`checkPoly2DNonnegIcc_sound`) -/

section Bern2DSound

/-- Evaluate a bivariate polynomial table `rows` (outer index = `x`-degree, inner = `y`-degree). -/
def evalPoly2D : List (List Int) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: rs, x, y => evalPoly1 r y + x * evalPoly2D rs x y

/-- Extract column `j` of a 2D integer table (padding missing entries with `0`). -/
def colAt (rows : List (List Int)) (j : Nat) : List Int :=
  rows.map fun r => r.getD j 0

/-- 2D Bernstein evaluation via Fubini column sum:
`∑ j < ny, C(ny - 1, j) * v^j * (1 - v)^(ny - 1 - j) * evalBernList (colAt rows j) u`. -/
def evalBern2D (ny : Nat) (rows : List (List Int)) (u v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range ny,
    (Nat.choose (ny - 1) j : ℝ) * v ^ j * (1 - v) ^ (ny - 1 - j) * evalBernList (colAt rows j) u

/-- Uniform row-width predicate `∀ r ∈ rows, r.length = ny`. -/
def UniformWidth (ny : Nat) (rows : List (List Int)) : Prop :=
  ∀ r ∈ rows, r.length = ny

private lemma getD_polyAdd (a b : List Int) (j : Nat) :
    (polyAdd a b).getD j 0 = a.getD j 0 + b.getD j 0 := by
  induction a generalizing b j with
  | nil => simp [polyAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp [polyAdd]
    | cons y ys =>
      cases j with
      | zero => simp [polyAdd, withInt_eq]
      | succ k => simp only [polyAdd, withInt_eq, List.getD_cons_succ, ih]

private lemma getD_polyScale (c : Int) (a : List Int) (j : Nat) :
    (polyScale c a).getD j 0 = c * a.getD j 0 := by
  induction a generalizing j with
  | nil => simp [polyScale]
  | cons x xs ih =>
    cases j with
    | zero => simp [polyScale, withInt_eq]
    | succ k => simp only [polyScale, withInt_eq, List.getD_cons_succ, ih]

private lemma length_polyAdd_eq {a b : List Int} {n : Nat} (ha : a.length = n) (hb : b.length = n) :
    (polyAdd a b).length = n := by
  induction a generalizing b n with
  | nil => cases b <;> simp_all [polyAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp at ha hb; omega
    | cons y ys =>
      cases n with
      | zero => simp at ha
      | succ m =>
        simp only [polyAdd, withInt_eq, List.length_cons] at ha hb ⊢
        exact congrArg Nat.succ (ih (Nat.succ.inj ha) (Nat.succ.inj hb))

private lemma length_polyScale (c : Int) (a : List Int) : (polyScale c a).length = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [polyScale, withInt_eq, ih]

private lemma length_polySubAffine (lo span den : Int) (a : List Int) :
    (polySubAffine lo span den a).length = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      unfold polySubAffine polyMulLin
      have hlen : (polySubAffine lo span den (y :: ys)).length = ys.length + 1 := ih
      have h1 : (polyScale lo (polySubAffine lo span den (y :: ys))).length = ys.length + 1 := by
        rw [length_polyScale, hlen]
      have h2 : (0 :: polyScale span (polySubAffine lo span den (y :: ys))).length = ys.length + 2 := by
        simp [length_polyScale, hlen]
      -- `polyAdd` of lengths `k+1` and `k+2` has length `k+2`, then `polyAdd [c']` of length `1` preserves length `k+2`
      have hadd_len : ∀ (u v : List Int), (polyAdd u v).length = max u.length v.length := by
        intro u; induction u with
        | nil => intro v; simp [polyAdd]
        | cons a1 as1 ihu =>
          intro v; cases v with
          | nil => simp [polyAdd]
          | cons b1 bs1 =>
            simp only [polyAdd, withInt_eq, List.length_cons, ihu]
            omega
      rw [hadd_len, hadd_len, h1, h2]
      simp

private lemma length_monToBern (a : List Int) : (monToBern a).length = a.length := by
  cases a with
  | nil => rfl
  | cons x xs =>
    unfold monToBern
    dsimp only
    have hlen : ∀ (w : List Int) (j n : Nat), (monToBernRows w j n).length = n := by
      intro w j n; induction n generalizing j with
      | zero => rfl
      | succ m ihm => simp [monToBernRows, ihm]
    exact hlen _ 0 (xs.length + 1)

private lemma length_dcStep (b : List Int) : (dcStep b).length = b.length - 1 := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [dcStep, withInt_eq, List.length_cons] at ih ⊢
      omega

private lemma length_dcLeftGo (k : Nat) (b : List Int) (hb : b.length = k + 1) :
    (dcLeftGo k b).length = k + 1 := by
  induction k generalizing b with
  | zero =>
    cases b with
    | nil => simp at hb
    | cons x xs => rfl
  | succ m ih =>
    cases b with
    | nil => simp at hb
    | cons x xs =>
      simp only [dcLeftGo, withInt_eq, List.length_cons]
      exact congrArg Nat.succ (ih (dcStep (x :: xs)) (by rw [length_dcStep, hb]; omega))

private lemma length_dcLeft (b : List Int) : (dcLeft b).length = b.length := by
  cases b with
  | nil => rfl
  | cons x xs => exact length_dcLeftGo xs.length (x :: xs) rfl

private lemma length_dcRight (b : List Int) : (dcRight b).length = b.length := by
  unfold dcRight; rw [List.length_reverse, length_dcLeft, List.length_reverse]

private lemma evalBernList_eq_sum (b : List Int) (t : ℝ) :
    evalBernList b t =
      ∑ j ∈ Finset.range b.length,
        (b.getD j 0 : ℝ) * (Nat.choose (b.length - 1) j : ℝ) * t ^ j * (1 - t) ^ (b.length - 1 - j) := by
  cases b with
  | nil => simp [evalBernList]
  | cons x xs => simp [evalBernList]

private lemma evalBern2D_eq_row_sum {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) (u v : ℝ) :
    evalBern2D ny rows u v =
      ∑ i ∈ Finset.range rows.length,
        (Nat.choose (rows.length - 1) i : ℝ) * u ^ i * (1 - u) ^ (rows.length - 1 - i) *
          evalBernList (rows.getD i []) v := by
  unfold evalBern2D
  have hcol_len : ∀ j, (colAt rows j).length = rows.length := fun j => List.length_map _
  simp_rw [evalBernList_eq_sum, hcol_len]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < rows.length := Finset.mem_range.mp hi
  have hri_len : (rows.getD i []).length = ny := by
    have hmem : rows.getD i [] ∈ rows := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      exact List.getElem_mem hi'
    exact huw _ hmem
  rw [hri_len]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hget : (colAt rows j).getD i 0 = (rows.getD i []).getD j 0 := by
    unfold colAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  rw [hget]; ring

private lemma colAt_dcStepRows (rows : List (List Int)) (j : Nat) :
    colAt (dcStepRows rows) j = dcStep (colAt rows j) := by
  induction rows with
  | nil => rfl
  | cons r1 rs ih =>
    cases rs with
    | nil => rfl
    | cons r2 rest =>
      simp only [dcStepRows, colAt, List.map_cons, dcStep, withInt_eq, getD_polyAdd]
      exact congrArg _ ih

private lemma colAt_dcLeftRowsGo (k : Nat) (rows : List (List Int)) (j : Nat) :
    colAt (dcLeftRowsGo k rows) j = dcLeftGo k (colAt rows j) := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => rfl
    | cons r rs => rfl
  | succ m ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      have hstep := colAt_dcStepRows (r :: rs) j
      have hih := ih (dcStepRows (r :: rs))
      unfold colAt at hstep hih ⊢
      simp only [dcLeftRowsGo, withRows_eq, List.map_cons, dcLeftGo, withInt_eq, getD_polyScale]
      rw [hih, hstep]; rfl

private lemma colAt_dcLeftX (rows : List (List Int)) (j : Nat) :
    colAt (dcLeftX rows) j = dcLeft (colAt rows j) := by
  cases rows with
  | nil => rfl
  | cons r rs =>
    simp only [dcLeftX, colAt, List.map_cons, dcLeft, List.length_map]
    exact colAt_dcLeftRowsGo rs.length (r :: rs) j

private lemma colAt_dcRightX (rows : List (List Int)) (j : Nat) :
    colAt (dcRightX rows) j = dcRight (colAt rows j) := by
  have h := colAt_dcLeftX rows.reverse j
  unfold colAt at h
  unfold dcRightX dcRight colAt
  rw [List.map_reverse, h, List.map_reverse]

private lemma uniformWidth_dcStepRows {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) : UniformWidth ny (dcStepRows rows) := by
  induction rows with
  | nil => intro r hr; cases hr
  | cons r1 rs ih =>
    cases rs with
    | nil => intro r hr; cases hr
    | cons r2 rest =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | h'
      · exact length_polyAdd_eq (huw r1 (List.mem_cons_self ..))
          (huw r2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · exact ih (fun x hx => huw x (List.mem_cons_of_mem _ hx)) r h'

private lemma uniformWidth_dcLeftRowsGo {ny : Nat} (k : Nat) {rows : List (List Int)}
    (huw : UniformWidth ny rows) : UniformWidth ny (dcLeftRowsGo k rows) := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => intro r hr; cases hr
    | cons r rs =>
      intro x hx; simp only [dcLeftRowsGo, List.mem_singleton] at hx; subst hx
      exact huw x (List.mem_cons_self ..)
  | succ m ih =>
    cases rows with
    | nil => intro r hr; cases hr
    | cons r rs =>
      intro x hx
      simp only [dcLeftRowsGo, withRows_eq] at hx
      rcases List.mem_cons.mp hx with rfl | h'
      · rw [length_polyScale]; exact huw r (List.mem_cons_self ..)
      · exact ih (uniformWidth_dcStepRows huw) x h'

private lemma uniformWidth_dcLeftX {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) : UniformWidth ny (dcLeftX rows) := by
  cases rows with
  | nil => intro r hr; cases hr
  | cons r rs => exact uniformWidth_dcLeftRowsGo rs.length huw

private lemma uniformWidth_dcRightX {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) : UniformWidth ny (dcRightX rows) := by
  intro r hr
  have hr' : r ∈ dcLeftX rows.reverse := List.mem_reverse.mp hr
  exact uniformWidth_dcLeftX (fun x hx => huw x (List.mem_reverse.mp hx)) r hr'

private lemma uniformWidth_dcLeftY {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) : UniformWidth ny (dcLeftY rows) := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
  rw [dcLeftS_eq, length_dcLeft, huw r0 hr0]

private lemma uniformWidth_dcRightY {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) : UniformWidth ny (dcRightY rows) := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
  rw [dcRightS_eq, length_dcRight, huw r0 hr0]

private lemma evalBern2D_dcLeftX (ny : Nat) (rows : List (List Int)) (u v : ℝ) :
    evalBern2D ny (dcLeftX rows) u v = (2 : ℝ) ^ (rows.length - 1) * evalBern2D ny rows (u / 2) v := by
  unfold evalBern2D
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [colAt_dcLeftX, evalBernList_dcLeft]
  simp only [colAt, List.length_map]
  ring

private lemma evalBern2D_dcRightX (ny : Nat) (rows : List (List Int)) (u v : ℝ) :
    evalBern2D ny (dcRightX rows) u v = (2 : ℝ) ^ (rows.length - 1) * evalBern2D ny rows ((1 + u) / 2) v := by
  unfold evalBern2D
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [colAt_dcRightX, evalBernList_dcRight]
  simp only [colAt, List.length_map]
  ring

private lemma evalBern2D_dcLeftY {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) (u v : ℝ) :
    evalBern2D ny (dcLeftY rows) u v = (2 : ℝ) ^ (ny - 1) * evalBern2D ny rows u (v / 2) := by
  rw [evalBern2D_eq_row_sum (uniformWidth_dcLeftY huw), evalBern2D_eq_row_sum huw, Finset.mul_sum]
  simp only [dcLeftY, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < rows.length := Finset.mem_range.mp hi
  have hget : (rows.map dcLeftS).getD i [] = dcLeft (rows.getD i []) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hi']
    exact dcLeftS_eq _
  have hlen : (rows.getD i []).length = ny := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact huw _ (List.getElem_mem hi')
  rw [hget, evalBernList_dcLeft, hlen]; ring

private lemma evalBern2D_dcRightY {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) (u v : ℝ) :
    evalBern2D ny (dcRightY rows) u v = (2 : ℝ) ^ (ny - 1) * evalBern2D ny rows u ((1 + v) / 2) := by
  rw [evalBern2D_eq_row_sum (uniformWidth_dcRightY huw), evalBern2D_eq_row_sum huw, Finset.mul_sum]
  simp only [dcRightY, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < rows.length := Finset.mem_range.mp hi
  have hget : (rows.map dcRightS).getD i [] = dcRight (rows.getD i []) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hi']
    exact dcRightS_eq _
  have hlen : (rows.getD i []).length = ny := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact huw _ (List.getElem_mem hi')
  rw [hget, evalBernList_dcRight, hlen]; ring

private lemma allRowsNonneg_evalBern2D {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) (h : allRowsNonneg rows = true)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 ≤ evalBern2D ny rows u v := by
  rw [evalBern2D_eq_row_sum huw]
  refine Finset.sum_nonneg fun i hi => ?_
  have hi' : i < rows.length := Finset.mem_range.mp hi
  have hall_row : ∀ r ∈ rows, allIntNonneg r = true := by
    clear huw hi hi'
    induction rows with
    | nil => intro _ hr; cases hr
    | cons r rs ih =>
      unfold allRowsNonneg at h
      obtain ⟨hr0, hrs⟩ := (band_eq_true_iff _ _).mp h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h'
      · exact hr0
      · exact ih hrs x h'
  have hmem : rows.getD i [] ∈ rows := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact List.getElem_mem hi'
  have hbn := allIntNonneg_evalBernList (hall_row _ hmem) hv
  have h1 : 0 ≤ (Nat.choose (rows.length - 1) i : ℝ) * u ^ i * (1 - u) ^ (rows.length - 1 - i) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 _)) (pow_nonneg (by linarith [hu.2]) _)
  exact mul_nonneg h1 hbn

theorem checkBTree2D_sound (tr : BTree2D) {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) (h : checkBTree2D tr rows = true)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 ≤ evalBern2D ny rows u v := by
  induction tr generalizing rows u v with
  | leaf => exact allRowsNonneg_evalBern2D huw h hu hv
  | splitX l r ihl ihr =>
    unfold checkBTree2D at h
    rw [withRows_eq] at h
    by_cases hcl : checkBTree2D l (dcLeftX rows) = true
    · simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, withRows_eq] at h
      by_cases hu2 : u ≤ 1 / 2
      · have hpos : (0 : ℝ) < (2 : ℝ) ^ (rows.length - 1) := by positivity
        have hsub := ihl (uniformWidth_dcLeftX huw) hcl (u := 2 * u) ⟨by linarith [hu.1], by linarith⟩ hv
        rw [evalBern2D_dcLeftX] at hsub
        have hu_eq : 2 * u / 2 = u := by ring
        rw [hu_eq] at hsub
        exact nonneg_of_mul_nonneg_right hsub hpos
      · have hpos : (0 : ℝ) < (2 : ℝ) ^ (rows.length - 1) := by positivity
        have hsub := ihr (uniformWidth_dcRightX huw) h (u := 2 * u - 1) ⟨by linarith, by linarith [hu.2]⟩ hv
        rw [evalBern2D_dcRightX] at hsub
        have hu_eq : (1 + (2 * u - 1)) / 2 = u := by ring
        rw [hu_eq] at hsub
        exact nonneg_of_mul_nonneg_right hsub hpos
    · simp [hcl] at h
  | splitY l r ihl ihr =>
    unfold checkBTree2D at h
    rw [withRows_eq] at h
    by_cases hcl : checkBTree2D l (dcLeftY rows) = true
    · simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, withRows_eq] at h
      by_cases hv2 : v ≤ 1 / 2
      · have hpos : (0 : ℝ) < (2 : ℝ) ^ (ny - 1) := by positivity
        have hsub := ihl (uniformWidth_dcLeftY huw) hcl hu (v := 2 * v) ⟨by linarith [hv.1], by linarith⟩
        rw [evalBern2D_dcLeftY huw] at hsub
        have hv_eq : 2 * v / 2 = v := by ring
        rw [hv_eq] at hsub
        exact nonneg_of_mul_nonneg_right hsub hpos
      · have hpos : (0 : ℝ) < (2 : ℝ) ^ (ny - 1) := by positivity
        have hsub := ihr (uniformWidth_dcRightY huw) h hu (v := 2 * v - 1) ⟨by linarith, by linarith [hv.2]⟩
        rw [evalBern2D_dcRightY huw] at hsub
        have hv_eq : (1 + (2 * v - 1)) / 2 = v := by ring
        rw [hv_eq] at hsub
        exact nonneg_of_mul_nonneg_right hsub hpos
    · simp [hcl] at h

private lemma getD_bernRowEntryAux (j k : Nat) (w : List (List Int)) (acc : List Int) (col : Nat) :
    (bernRowEntryAux j k w acc).getD col 0 = bernEntryAux j k (colAt w col) (acc.getD col 0) := by
  induction w generalizing k acc with
  | nil => rfl
  | cons wk rest ih =>
    unfold bernRowEntryAux bernEntryAux colAt
    simp only [List.map_cons]
    split_ifs
    · rfl
    · rw [withIntList_eq, ih, getD_polyAdd, getD_polyScale, withInt_eq]; rfl

private lemma colAt_scaleRowsForBern (d L k : Nat) (rows : List (List Int)) (col : Nat) :
    colAt (scaleRowsForBern d L k rows) col = scaleMonForBern d L k (colAt rows col) := by
  induction rows generalizing k with
  | nil => rfl
  | cons r rs ih =>
    simp only [scaleRowsForBern, colAt, List.map_cons, scaleMonForBern, withInt_eq, getD_polyScale]
    exact congrArg _ (ih (k + 1))

private lemma colAt_monToBernRowList (w : List (List Int)) (j n col : Nat) :
    colAt (monToBernRowList w j n) col = monToBernRows (colAt w col) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ m ih =>
    simp only [monToBernRowList, colAt, List.map_cons, monToBernRows]
    rw [getD_bernRowEntryAux]
    simp only [List.getD_nil]
    exact congrArg _ (ih (j + 1))

private lemma colAt_monToBernX (rows : List (List Int)) (col : Nat) :
    colAt (monToBernX rows) col = monToBern (colAt rows col) := by
  cases rows with
  | nil => rfl
  | cons r rs =>
    unfold monToBernX
    dsimp only
    rw [withRows_eq, colAt_monToBernRowList, colAt_scaleRowsForBern]
    unfold colAt monToBern
    simp only [List.map_cons, List.length_map]

private lemma evalPoly1_colAt_sum {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) (u v : ℝ) :
    evalBern2D ny (mon2DToBern rows) u v =
      (lcmChoose (rows.length - 1) : ℝ) * (lcmChoose (ny - 1) : ℝ) * evalPoly2D rows u v := by
  unfold mon2DToBern evalBern2D
  rw [withRows_eq, show rows.map monToBernS = rows.map monToBern from List.map_congr_left fun _ _ => monToBernS_eq _]
  have hmap_len : (rows.map monToBern).length = rows.length := List.length_map _
  have hcol_len : ∀ j, (colAt (rows.map monToBern) j).length = rows.length := fun j => by
    simp [colAt]
  have hstep1 : ∀ j, evalBernList (colAt (monToBernX (rows.map monToBern)) j) u =
      (lcmChoose (rows.length - 1) : ℝ) * evalPoly1 (colAt (rows.map monToBern) j) u := by
    intro j
    rw [colAt_monToBernX, evalBernList_monToBern, hcol_len]
  simp_rw [hstep1]
  have hpull : ∑ j ∈ Finset.range ny,
      (Nat.choose (ny - 1) j : ℝ) * v ^ j * (1 - v) ^ (ny - 1 - j) *
        ((lcmChoose (rows.length - 1) : ℝ) * evalPoly1 (colAt (rows.map monToBern) j) u) =
      (lcmChoose (rows.length - 1) : ℝ) * ∑ j ∈ Finset.range ny,
        (Nat.choose (ny - 1) j : ℝ) * v ^ j * (1 - v) ^ (ny - 1 - j) *
          evalPoly1 (colAt (rows.map monToBern) j) u := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hpull]
  have hinner : ∑ j ∈ Finset.range ny,
        (Nat.choose (ny - 1) j : ℝ) * v ^ j * (1 - v) ^ (ny - 1 - j) *
          evalPoly1 (colAt (rows.map monToBern) j) u =
      (lcmChoose (ny - 1) : ℝ) * evalPoly2D rows u v := by
    have hpoly_eq : ∀ j, evalPoly1 (colAt (rows.map monToBern) j) u =
        ∑ i ∈ Finset.range rows.length, ((rows.map monToBern).getD i []).getD j 0 * u ^ i := by
      intro j
      rw [evalPoly1_eq_sum, hcol_len]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < rows.length := Finset.mem_range.mp hi
      have hget : (colAt (rows.map monToBern) j).getD i 0 = ((rows.map monToBern).getD i []).getD j 0 := by
        unfold colAt
        have hi_m : i < (rows.map monToBern).length := by rw [hmap_len]; exact hi'
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi_m]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_m]
      rw [hget]
    simp_rw [hpoly_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hev2D : evalPoly2D rows u v =
        ∑ i ∈ Finset.range rows.length, evalPoly1 (rows.getD i []) v * u ^ i := by
      clear huw hmap_len hcol_len hstep1 hpull hpoly_eq
      induction rows with
      | nil => simp [evalPoly2D]
      | cons r rs ih =>
        rw [evalPoly2D, ih, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ',
          Finset.mul_sum]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
    rw [hev2D, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < rows.length := Finset.mem_range.mp hi
    have hri_eq : (rows.map monToBern).getD i [] = monToBern (rows.getD i []) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hi']
      rfl
    have hri_len : (rows.getD i []).length = ny := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      exact huw _ (List.getElem_mem hi')
    have hbern := evalBernList_monToBern (rows.getD i []) v
    rw [hri_len] at hbern
    have hsum_eq : ∑ j ∈ Finset.range ny,
          (Nat.choose (ny - 1) j : ℝ) * v ^ j * (1 - v) ^ (ny - 1 - j) *
            (((rows.map monToBern).getD i []).getD j 0 * u ^ i) =
        evalBernList (monToBern (rows.getD i [])) v * u ^ i := by
      rw [hri_eq, evalBernList_eq_sum, length_monToBern, hri_len, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq, hbern]; ring
  rw [hinner]; ring

private lemma uniformWidth_monToBernX {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) : UniformWidth ny (monToBernX rows) := by
  cases rows with
  | nil => intro r hr; cases hr
  | cons r0 rs =>
    unfold monToBernX
    dsimp only
    have hsc : UniformWidth ny (scaleRowsForBern rs.length (lcmChoose rs.length) 0 (r0 :: rs)) := by
      have hgo : ∀ (k : Nat) (l : List (List Int)), UniformWidth ny l →
          UniformWidth ny (scaleRowsForBern rs.length (lcmChoose rs.length) k l) := by
        intro k l hl; induction l generalizing k with
        | nil => intro x hx; cases hx
        | cons a as iha =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | h'
          · rw [length_polyScale]; exact hl a (List.mem_cons_self ..)
          · exact iha (k + 1) (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x h'
      exact hgo 0 (r0 :: rs) huw
    have hentry : ∀ (j k : Nat) (w : List (List Int)) (acc : List Int),
        UniformWidth ny w → (acc = [] ∨ acc.length = ny) →
        (∃ a ∈ w, k ≤ j) ∨ acc.length = ny →
        (bernRowEntryAux j k w acc).length = ny := by
      intro j k w acc hw hacc hne
      induction w generalizing k acc with
      | nil =>
        rcases hne with ⟨_, hm, _⟩ | hlen
        · cases hm
        · exact hlen
      | cons wk rest ihw =>
        unfold bernRowEntryAux
        by_cases hlt : Nat.blt j k = true
        · rw [if_pos hlt]
          have hjk : j < k := (blt_eq_true_iff _ _).mp hlt
          rcases hne with ⟨_, _, hle⟩ | hlen
          · omega
          · exact hlen
        · rw [if_neg hlt]
          have hwk_len : wk.length = ny := hw wk (List.mem_cons_self ..)
          have hacc'_len : (polyAdd acc (polyScale (Int.ofNat (chooseNat j k)) wk)).length = ny := by
            rcases hacc with rfl | hlen
            · simp [polyAdd, length_polyScale, hwk_len]
            · exact length_polyAdd_eq hlen (by rw [length_polyScale, hwk_len])
          rw [withIntList_eq]
          exact ihw (k + 1) _ (fun y hy => hw y (List.mem_cons_of_mem _ hy))
            (Or.inr hacc'_len) (Or.inr hacc'_len)
    have hlist : ∀ (j n : Nat),
        UniformWidth ny (monToBernRowList (scaleRowsForBern rs.length (lcmChoose rs.length) 0 (r0 :: rs)) j n) := by
      intro j n; induction n generalizing j with
      | zero => intro x hx; cases hx
      | succ m ihm =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h'
        · exact hentry j 0 _ [] hsc (Or.inl rfl) (Or.inl ⟨_, List.mem_cons_self .., Nat.zero_le j⟩)
        · exact ihm (j + 1) x h'
    rw [withRows_eq]
    exact hlist 0 (rs.length + 1)

private lemma uniformWidth_mon2DToBern {ny : Nat} {rows : List (List Int)}
    (huw : UniformWidth ny rows) : UniformWidth ny (mon2DToBern rows) := by
  unfold mon2DToBern; rw [withRows_eq]
  refine uniformWidth_monToBernX fun r hr => ?_
  rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
  rw [monToBernS_eq, length_monToBern, huw r0 hr0]

private lemma evalPoly2D_poly2DAdd (a b : List (List Int)) (x y : ℝ) :
    evalPoly2D (poly2DAdd a b) x y = evalPoly2D a x y + evalPoly2D b x y := by
  induction a generalizing b with
  | nil => simp [poly2DAdd, evalPoly2D]
  | cons r1 rs1 ih =>
    cases b with
    | nil => simp [poly2DAdd, evalPoly2D]
    | cons r2 rs2 =>
      simp only [poly2DAdd, evalPoly2D, evalPoly1_polyAdd, ih]; ring

private lemma evalPoly2D_poly2DScale (c : Int) (rows : List (List Int)) (x y : ℝ) :
    evalPoly2D (poly2DScale c rows) x y = (c : ℝ) * evalPoly2D rows x y := by
  induction rows with
  | nil => simp [poly2DScale, evalPoly2D]
  | cons r rs ih =>
    simp only [poly2DScale, List.map_cons, evalPoly2D, evalPoly1_polyScale] at ih ⊢
    rw [ih]; ring

private lemma evalPoly2D_poly2DMulLinX (c0 c1 : Int) (rows : List (List Int)) (x y : ℝ) :
    evalPoly2D (poly2DMulLinX c0 c1 rows) x y = ((c0 : ℝ) + (c1 : ℝ) * x) * evalPoly2D rows x y := by
  unfold poly2DMulLinX
  rw [evalPoly2D_poly2DAdd, evalPoly2D_poly2DScale]
  simp only [evalPoly2D, evalPoly1, zero_add, evalPoly2D_poly2DScale]; ring

private lemma evalPoly2D_padRect (nx ny : Nat) (rows : List (List Int)) (x y : ℝ) :
    evalPoly2D (padRect nx ny rows) x y = evalPoly2D rows x y := by
  have hpadRow : ∀ r : List Int, evalPoly1 (padRow ny r) y = evalPoly1 r y := by
    intro r; unfold padRow
    have happ : ∀ u v : List Int, evalPoly1 (u ++ v) y = evalPoly1 u y + y ^ u.length * evalPoly1 v y := by
      intro u; induction u with
      | nil => intro v; simp [evalPoly1]
      | cons a as ihu =>
        intro v; simp only [List.cons_append, evalPoly1, List.length_cons, ihu, pow_succ']; ring
    rw [happ, evalPoly1_zerosList, mul_zero, add_zero]
  have happ2 : ∀ u v : List (List Int),
      evalPoly2D (u ++ v) x y = evalPoly2D u x y + x ^ u.length * evalPoly2D v x y := by
    intro u; induction u with
    | nil => intro v; simp [evalPoly2D]
    | cons r rs ihu =>
      intro v; simp only [List.cons_append, evalPoly2D, List.length_cons, ihu, pow_succ']; ring
  have hrep : ∀ k : Nat, evalPoly2D (List.replicate k (zerosList ny)) x y = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ m ihm => simp [List.replicate_succ, evalPoly2D, evalPoly1_zerosList, ihm]
  unfold padRect
  rw [happ2, hrep, mul_zero, add_zero]
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [evalPoly2D, hpadRow, ih]

private lemma uniformWidth_padRect {nx ny : Nat} {rows : List (List Int)}
    (hny : ∀ r ∈ rows, r.length ≤ ny) : UniformWidth ny (padRect nx ny rows) := by
  intro r hr
  unfold padRect at hr
  rcases List.mem_append.mp hr with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨r0, hr0, rfl⟩
    unfold padRow; rw [List.length_append, length_zerosList]; have := hny r0 hr0; omega
  · have := List.eq_of_mem_replicate h2; subst this; exact length_zerosList ny

private lemma evalPoly2D_poly2DSubY {ny : Nat} (yLo ySpan yDen : Int) (hyD : (yDen : ℝ) ≠ 0)
    {rows : List (List Int)} (huw : UniformWidth ny rows) (x t : ℝ) :
    evalPoly2D (poly2DSubY yLo ySpan yDen rows) x t =
      (yDen : ℝ) ^ (ny - 1) * evalPoly2D rows x (((yLo : ℝ) + (ySpan : ℝ) * t) / (yDen : ℝ)) := by
  induction rows with
  | nil => simp [poly2DSubY, evalPoly2D]
  | cons r rs ih =>
    simp only [poly2DSubY, List.map_cons, evalPoly2D] at ih ⊢
    have hrlen : r.length = ny := huw r (List.mem_cons_self ..)
    rw [polySubAffineS_eq, evalPoly1_polySubAffine yLo ySpan yDen (hden := hyD), hrlen,
        ih (fun q hq => huw q (List.mem_cons_of_mem _ hq))]
    ring

private lemma evalPoly2D_poly2DSubX (xLo xSpan xDen : Int) (hxD : (xDen : ℝ) ≠ 0)
    (rows : List (List Int)) (u y : ℝ) :
    evalPoly2D (poly2DSubX xLo xSpan xDen rows) u y =
      (xDen : ℝ) ^ (rows.length - 1) * evalPoly2D rows (((xLo : ℝ) + (xSpan : ℝ) * u) / (xDen : ℝ)) y := by
  induction rows with
  | nil => simp [poly2DSubX, evalPoly2D]
  | cons r rs ih =>
    cases rs with
    | nil => simp [poly2DSubX, evalPoly2D]
    | cons r2 rest =>
      simp only [poly2DSubX, withRows_eq, List.length_cons] at ih ⊢
      rw [evalPoly2D_poly2DAdd, evalPoly2D_poly2DMulLinX, ih]
      simp only [evalPoly2D, mul_zero, add_zero, evalPoly1_polyScale, intPow_cast,
        Nat.add_sub_cancel]
      have hpow : (xDen : ℝ) ^ (rest.length + 1) = (xDen : ℝ) * (xDen : ℝ) ^ rest.length := by
        rw [pow_succ']
      have hdiv : ((xLo : ℝ) + (xSpan : ℝ) * u) * (xDen : ℝ) ^ rest.length =
          (xDen : ℝ) ^ (rest.length + 1) * (((xLo : ℝ) + (xSpan : ℝ) * u) / (xDen : ℝ)) := by
        rw [hpow]; field_simp [hxD]
      rw [← mul_assoc ((xLo : ℝ) + (xSpan : ℝ) * u), hdiv]
      ring

private lemma uniformWidth_poly2DSubY {ny : Nat} (yLo ySpan yDen : Int) {rows : List (List Int)}
    (huw : UniformWidth ny rows) : UniformWidth ny (poly2DSubY yLo ySpan yDen rows) := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
  rw [polySubAffineS_eq, length_polySubAffine, huw r0 hr0]

private lemma uniformWidth_poly2DSubX {ny : Nat} (xLo xSpan xDen : Int) {rows : List (List Int)}
    (huw : UniformWidth ny rows) : UniformWidth ny (poly2DSubX xLo xSpan xDen rows) := by
  have hadd : ∀ {a b : List (List Int)}, UniformWidth ny a → UniformWidth ny b →
      UniformWidth ny (poly2DAdd a b) := by
    intro a; induction a with
    | nil => intro b _ hb; exact hb
    | cons r1 rs1 iha =>
      intro b ha hb
      cases b with
      | nil => exact ha
      | cons r2 rs2 =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h'
        · exact length_polyAdd_eq (ha r1 (List.mem_cons_self ..)) (hb r2 (List.mem_cons_self ..))
        · exact iha (fun q hq => ha q (List.mem_cons_of_mem _ hq))
            (fun q hq => hb q (List.mem_cons_of_mem _ hq)) x h'
  have hsc : ∀ (c : Int) {a : List (List Int)}, UniformWidth ny a → UniformWidth ny (poly2DScale c a) := by
    intro c a ha x hx
    rcases List.mem_map.mp hx with ⟨r0, hr0, rfl⟩
    rw [length_polyScale, ha r0 hr0]
  have hmul : ∀ {a : List (List Int)}, a ≠ [] → UniformWidth ny a →
      UniformWidth ny (poly2DMulLinX xLo xSpan a) := by
    intro a hne ha
    cases a with
    | nil => exact absurd rfl hne
    | cons r0 rs0 =>
      unfold poly2DMulLinX
      simp only [poly2DScale, List.map_cons, poly2DAdd]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h'
      · have hnil : polyAdd (polyScale xLo r0) [] = polyScale xLo r0 := by
          cases polyScale xLo r0 <;> rfl
        rw [hnil, length_polyScale]; exact ha r0 (List.mem_cons_self ..)
      · exact hadd (hsc xLo fun q hq => ha q (List.mem_cons_of_mem _ hq))
          (hsc xSpan ha) x h'
  have hne_sub : ∀ {a : List (List Int)}, a ≠ [] → poly2DSubX xLo xSpan xDen a ≠ [] := by
    intro a hne
    cases a with
    | nil => exact absurd rfl hne
    | cons r rs =>
      cases rs with
      | nil => simp [poly2DSubX]
      | cons r2 rest =>
        unfold poly2DSubX; rw [withRows_eq]
        cases poly2DMulLinX xLo xSpan (poly2DSubX xLo xSpan xDen (r2 :: rest)) <;> simp [poly2DAdd]
  induction rows with
  | nil => intro x hx; cases hx
  | cons r rs ih =>
    cases rs with
    | nil => exact huw
    | cons r2 rest =>
      unfold poly2DSubX; rw [withRows_eq]
      refine hadd (fun x hx => ?_) (hmul (hne_sub (List.cons_ne_nil _ _))
        (ih fun q hq => huw q (List.mem_cons_of_mem _ hq)))
      simp only [List.mem_singleton] at hx; subst hx
      rw [length_polyScale]; exact huw r (List.mem_cons_self ..)

/-- **Soundness of Exact 2D de Casteljau Bernstein Nonnegativity (`checkPoly2DNonnegIcc_sound`):** -/
theorem checkPoly2DNonnegIcc_sound {nx ny : Nat} {xLo xHi : Int} {xDen : Nat}
    {yLo yHi : Int} {yDen : Nat} {rows : List (List Int)} {tr : BTree2D}
    (h : checkPoly2DNonnegIcc nx ny xLo xHi xDen yLo yHi yDen rows tr = true)
    (hny : ∀ r ∈ rows, r.length ≤ ny) :
    ∀ x ∈ Icc ((xLo : ℝ) / (xDen : ℝ)) ((xHi : ℝ) / (xDen : ℝ)),
    ∀ y ∈ Icc ((yLo : ℝ) / (yDen : ℝ)) ((yHi : ℝ) / (yDen : ℝ)),
      0 ≤ evalPoly2D rows x y := by
  unfold checkPoly2DNonnegIcc at h
  dsimp only at h
  split_ifs at h with hokP
  have hokP' : PolySOSEval.band (Nat.blt 0 nx)
      (PolySOSEval.band (Nat.blt 0 ny)
        (PolySOSEval.band (Nat.blt 0 xDen)
          (PolySOSEval.band (Nat.blt 0 yDen)
            (PolySOSEval.band (intLe xLo xHi) (intLe yLo yHi))))) = true := by
    cases h0 : PolySOSEval.band (Nat.blt 0 nx) _ <;> simp_all
  obtain ⟨_, hokP'⟩ := (band_eq_true_iff _ _).mp hokP'
  obtain ⟨_, hokP'⟩ := (band_eq_true_iff _ _).mp hokP'
  obtain ⟨hxD, hokP'⟩ := (band_eq_true_iff _ _).mp hokP'
  obtain ⟨hyD, hokP'⟩ := (band_eq_true_iff _ _).mp hokP'
  obtain ⟨hxle, hyle⟩ := (band_eq_true_iff _ _).mp hokP'
  have hxD_pos : (0 : ℝ) < (xDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hxD
  have hyD_pos : (0 : ℝ) < (yDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hyD
  have hxle' : (xLo : ℝ) ≤ (xHi : ℝ) := intLe_sound hxle
  have hyle' : (yLo : ℝ) ≤ (yHi : ℝ) := intLe_sound hyle
  set rect := padRect nx ny rows
  set subY := poly2DSubY yLo (yHi - yLo) (Int.ofNat yDen) rect
  set subXY := poly2DSubX xLo (xHi - xLo) (Int.ofNat xDen) subY
  have huw_rect : UniformWidth ny rect := uniformWidth_padRect hny
  have huw_subY : UniformWidth ny subY := uniformWidth_poly2DSubY _ _ _ huw_rect
  have huw_subXY : UniformWidth ny subXY := uniformWidth_poly2DSubX _ _ _ huw_subY
  intro x hx y hy
  -- Pick `u, v ∈ [0, 1]` representing `x, y`
  have hu_ex : ∃ u ∈ Icc (0 : ℝ) 1, ((xLo : ℝ) + ((xHi - xLo : Int) : ℝ) * u) / (xDen : ℝ) = x := by
    by_cases hxeq : (xLo : ℝ) = (xHi : ℝ)
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hx_eq : x = (xLo : ℝ) / (xDen : ℝ) := le_antisymm (by rw [← hxeq] at hx; exact hx.2) hx.1
      simp [hx_eq]
    · have hxlt : (xLo : ℝ) < (xHi : ℝ) := lt_of_le_of_ne hxle' hxeq
      have hspan_pos : (0 : ℝ) < (xHi : ℝ) - (xLo : ℝ) := by linarith
      refine ⟨(x * (xDen : ℝ) - (xLo : ℝ)) / ((xHi : ℝ) - (xLo : ℝ)), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by have := (div_le_iff₀ hxD_pos).mp hx.1; linarith) hspan_pos.le
      · rw [div_le_one hspan_pos]; have := (le_div_iff₀ hxD_pos).mp hx.2; linarith
      · simp only [Int.cast_sub]; field_simp [hxD_pos.ne', hspan_pos.ne']; ring
  have hv_ex : ∃ v ∈ Icc (0 : ℝ) 1, ((yLo : ℝ) + ((yHi - yLo : Int) : ℝ) * v) / (yDen : ℝ) = y := by
    by_cases hyeq : (yLo : ℝ) = (yHi : ℝ)
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hy_eq : y = (yLo : ℝ) / (yDen : ℝ) := le_antisymm (by rw [← hyeq] at hy; exact hy.2) hy.1
      simp [hy_eq]
    · have hylt : (yLo : ℝ) < (yHi : ℝ) := lt_of_le_of_ne hyle' hyeq
      have hspan_pos : (0 : ℝ) < (yHi : ℝ) - (yLo : ℝ) := by linarith
      refine ⟨(y * (yDen : ℝ) - (yLo : ℝ)) / ((yHi : ℝ) - (yLo : ℝ)), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by have := (div_le_iff₀ hyD_pos).mp hy.1; linarith) hspan_pos.le
      · rw [div_le_one hspan_pos]; have := (le_div_iff₀ hyD_pos).mp hy.2; linarith
      · simp only [Int.cast_sub]; field_simp [hyD_pos.ne', hspan_pos.ne']; ring
  obtain ⟨u, hu, hux⟩ := hu_ex
  obtain ⟨v, hv, hvy⟩ := hv_ex
  simp only [withRows_eq] at h
  have hbn := checkBTree2D_sound tr (uniformWidth_mon2DToBern huw_subXY) h hu hv
  rw [evalPoly1_colAt_sum huw_subXY,
      evalPoly2D_poly2DSubX xLo (xHi - xLo) (Int.ofNat xDen) (by simpa using hxD_pos.ne'),
      evalPoly2D_poly2DSubY yLo (yHi - yLo) (Int.ofNat yDen) (by simpa using hyD_pos.ne') huw_rect,
      evalPoly2D_padRect] at hbn
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hbn
  rw [hux, hvy] at hbn
  have hL1 : (0 : ℝ) < (lcmChoose (subXY.length - 1) : ℝ) := by exact_mod_cast lcmChoose_pos _
  have hL2 : (0 : ℝ) < (lcmChoose (ny - 1) : ℝ) := by exact_mod_cast lcmChoose_pos _
  have hS_pos : (0 : ℝ) < (lcmChoose (subXY.length - 1) : ℝ) * (lcmChoose (ny - 1) : ℝ) *
      ((xDen : ℝ) ^ (subY.length - 1) * (yDen : ℝ) ^ (ny - 1)) := by positivity
  have hmul : (lcmChoose (subXY.length - 1) : ℝ) * (lcmChoose (ny - 1) : ℝ) *
      ((xDen : ℝ) ^ (subY.length - 1) * (yDen : ℝ) ^ (ny - 1)) * evalPoly2D rows x y =
      (lcmChoose (subXY.length - 1) : ℝ) * (lcmChoose (ny - 1) : ℝ) *
        ((xDen : ℝ) ^ (subY.length - 1) * ((yDen : ℝ) ^ (ny - 1) * evalPoly2D rows x y)) := by ring
  exact nonneg_of_mul_nonneg_right (by rw [hmul]; exact hbn) hS_pos

private lemma evalPoly2D_addAt2D {i j : Nat} {val : Int} {rows : List (List Int)}
    (hi : i < rows.length) (hj : ∀ r ∈ rows, j < r.length) (x y : ℝ) :
    evalPoly2D (addAt2D i j val rows) x y = evalPoly2D rows x y + (val : ℝ) * x ^ i * y ^ j := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [addAt2D, evalPoly2D, pow_zero, mul_one]
      rw [evalPoly1_addAtList j val r (hj r (List.mem_cons_self ..)) y]; ring
    | succ k =>
      simp only [addAt2D, evalPoly2D, List.length_cons] at hi ⊢
      rw [ih (Nat.lt_of_succ_lt_succ hi) (fun q hq => hj q (List.mem_cons_of_mem _ hq)), pow_succ']
      ring

private lemma length_addAt2D (i j : Nat) (val : Int) (rows : List (List Int)) :
    (addAt2D i j val rows).length = rows.length := by
  induction rows generalizing i with
  | nil => cases i <;> rfl
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [addAt2D, ih]

private lemma uniformWidth_addAt2D {ny : Nat} (i j : Nat) (val : Int) {rows : List (List Int)}
    (huw : UniformWidth ny rows) : UniformWidth ny (addAt2D i j val rows) := by
  induction rows generalizing i with
  | nil => cases i <;> (intro x hx; cases hx)
  | cons r rs ih =>
    cases i with
    | zero =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h'
      · rw [length_addAtList]; exact huw r (List.mem_cons_self ..)
      · exact huw x (List.mem_cons_of_mem _ h')
    | succ k =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h'
      · exact huw x (List.mem_cons_self ..)
      · exact ih k (fun q hq => huw q (List.mem_cons_of_mem _ hq)) x h'

private lemma polyTermsTo2D_sound (deg : Nat) (sgnX : Int) (pTerms : List (Nat × Nat × Int))
    (hok : (polyTermsTo2D deg sgnX pTerms).2 = true) :
    UniformWidth (deg + 1) (polyTermsTo2D deg sgnX pTerms).1 ∧
    ∀ β y : ℝ, evalPoly2D (polyTermsTo2D deg sgnX pTerms).1 β y =
      evalPolyXY pTerms ((sgnX : ℝ) * β) y := by
  unfold polyTermsTo2D evalPolyXY
  suffices h : ∀ (ts : List (Nat × Nat × Int)) (acc : List (List Int)) (ok : Bool) (accR : ℝ → ℝ → ℝ),
      acc.length = deg + 1 → UniformWidth (deg + 1) acc →
      (∀ β y, evalPoly2D acc β y = accR β y) →
      (ts.foldl (fun (st : List (List Int) × Bool) (t : Nat × Nat × Int) =>
        if !st.2 then (st.1, false)
        else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
        else
          let w := withInt (t.2.2 * intPow sgnX t.1) id
          (addAt2D t.1 t.2.1 w st.1, true)) (acc, ok)).2 = true →
      UniformWidth (deg + 1) (ts.foldl (fun (st : List (List Int) × Bool) (t : Nat × Nat × Int) =>
        if !st.2 then (st.1, false)
        else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
        else
          let w := withInt (t.2.2 * intPow sgnX t.1) id
          (addAt2D t.1 t.2.1 w st.1, true)) (acc, ok)).1 ∧
      ∀ β y, evalPoly2D (ts.foldl (fun (st : List (List Int) × Bool) (t : Nat × Nat × Int) =>
        if !st.2 then (st.1, false)
        else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
        else
          let w := withInt (t.2.2 * intPow sgnX t.1) id
          (addAt2D t.1 t.2.1 w st.1, true)) (acc, ok)).1 β y =
        ts.foldl (fun a (i, j, c) => a + (c : ℝ) * ((sgnX : ℝ) * β) ^ i * y ^ j) (accR β y) by
    refine h pTerms (List.replicate (deg + 1) (zerosList (deg + 1))) true (fun _ _ => 0)
      (List.length_replicate)
      (fun r hr => by have := List.eq_of_mem_replicate hr; subst this; exact length_zerosList _)
      (fun β y => by
        have hz : ∀ m : Nat, evalPoly2D (List.replicate m (zerosList (deg + 1))) β y = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ k ihk => simp [List.replicate_succ, evalPoly2D, evalPoly1_zerosList, ihk]
        exact hz (deg + 1))
      hok
  intro ts
  induction ts with
  | nil => intro acc _ accR _ huw hev _; exact ⟨huw, hev⟩
  | cons t rest ih =>
    intro acc ok accR hlen huw hev hres
    rcases t with ⟨i, j, c⟩
    simp only [List.foldl_cons] at hres ⊢
    cases ok with
    | false =>
      have hfalse : ∀ (xs : List (Nat × Nat × Int)) (a : List (List Int)),
          (xs.foldl (fun (st : List (List Int) × Bool) (t : Nat × Nat × Int) =>
            if !st.2 then (st.1, false)
            else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
            else
              let w := withInt (t.2.2 * intPow sgnX t.1) id
              (addAt2D t.1 t.2.1 w st.1, true)) (a, false)).2 = false := by
        intro xs; induction xs with
        | nil => intro a; rfl
        | cons _ rs ihr => intro a; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ihr _
      simp only [Bool.not_false, ↓reduceIte] at hres
      rw [hfalse] at hres; cases hres
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢
      by_cases hbd : (Nat.blt deg i || Nat.blt deg j) = true
      · rw [if_pos hbd] at hres
        have hfalse : ∀ (xs : List (Nat × Nat × Int)) (a : List (List Int)),
            (xs.foldl (fun (st : List (List Int) × Bool) (t : Nat × Nat × Int) =>
              if !st.2 then (st.1, false)
              else if Nat.blt deg t.1 || Nat.blt deg t.2.1 then (st.1, false)
              else
                let w := withInt (t.2.2 * intPow sgnX t.1) id
                (addAt2D t.1 t.2.1 w st.1, true)) (a, false)).2 = false := by
          intro xs; induction xs with
          | nil => intro a; rfl
          | cons _ rs ihr => intro a; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ihr _
        rw [hfalse] at hres; cases hres
      · rw [if_neg hbd] at hres ⊢
        have hi : i < acc.length := by
          have : Nat.blt deg i = false := by cases h1 : Nat.blt deg i <;> simp_all
          have hnot : ¬ deg < i := by intro hlt; rw [(blt_eq_true_iff _ _).mpr hlt] at this; cases this
          omega
        have hj : j < deg + 1 := by
          have : Nat.blt deg j = false := by cases h1 : Nat.blt deg j <;> simp_all
          have hnot : ¬ deg < j := by intro hlt; rw [(blt_eq_true_iff _ _).mpr hlt] at this; cases this
          omega
        refine ih _ true (fun β y => accR β y + (c : ℝ) * ((sgnX : ℝ) * β) ^ i * y ^ j)
          (by rw [length_addAt2D, hlen]) (uniformWidth_addAt2D i j _ huw) (fun β y => ?_) hres
        rw [evalPoly2D_addAt2D hi (fun r hr => by rw [huw r hr]; exact hj), hev, withInt_eq]
        simp only [id, Int.cast_mul, intPow_cast, mul_pow]; ring

private lemma polyAtom2D_sound {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {sgn : Int} (_hsgn : sgn = 1 ∨ sgn = -1) {atom : AtomRef}
    {tbl : List (List Int)} {S : Int}
    (hok : polyAtom2D polyCerts sgn atom = (tbl, S, true)) :
    (0 : ℝ) < (S : ℝ) ∧
    ∀ β α : ℝ, evalPoly2D tbl β α ≤
      (S : ℝ) * envelopePhi polyCerts sqrtCerts ((1 + (sgn : ℝ) * β) / 2) α := by
  unfold polyAtom2D at hok
  cases atom with
  | zero =>
    dsimp only at hok
    injection hok with h1 hrest; injection hrest with h2 _; subst h1 h2
    refine ⟨by norm_num, fun β α => ?_⟩
    simp only [evalPoly2D, evalPoly1, Int.cast_zero, Int.cast_one, one_mul, mul_zero, add_zero]
    exact (le_max_left 0 _).trans (frechetPhi_le_envelopePhi polyCerts sqrtCerts _ α)
  | frechet =>
    dsimp only at hok
    injection hok with h1 hrest; injection hrest with h2 _; subst h1 h2
    refine ⟨by norm_num, fun β α => ?_⟩
    simp only [evalPoly2D, evalPoly1, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      mul_zero, add_zero]
    have hlin : -1 + α * 2 + β * (sgn : ℝ) = 2 * ((1 + (sgn : ℝ) * β) / 2 + α - 1) := by ring
    rw [hlin]
    exact mul_le_mul_of_nonneg_left
      ((le_max_right 0 _).trans (frechetPhi_le_envelopePhi polyCerts sqrtCerts _ α)) (by norm_num)
  | polyOrig idx =>
    dsimp only at hok
    cases hg : getOpt polyCerts idx with
    | none => rw [hg] at hok; simp at hok
    | some cert =>
      rw [hg] at hok; dsimp only at hok
      split_ifs at hok with hpD hok0
      · simp at hok
      · simp at hok
      have hpD' : Nat.blt 0 cert.pDen = true := by cases h0 : Nat.blt 0 cert.pDen <;> simp_all
      have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD'
      rcases hpt : polyTermsTo2D cert.deg sgn cert.pTerms with ⟨t0, ok0⟩
      rw [hpt] at hok hok0
      cases ok0 with
      | false => simp at hok0
      | true =>
        injection hok with h1 hrest; injection hrest with h2 _; subst h1 h2
        refine ⟨by rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact hpD_pos, fun β α => ?_⟩
        obtain ⟨huw0, hev0⟩ := polyTermsTo2D_sound cert.deg sgn cert.pTerms (by rw [hpt])
        rw [hpt] at huw0 hev0
        rw [withRows_eq, evalPoly2D_poly2DSubY (-1) 2 1 (by norm_num) huw0, hev0]
        simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.ofNat_eq_natCast, Int.cast_natCast,
          one_pow, one_mul, div_one]
        have heq : evalPolyXY cert.pTerms ((sgn : ℝ) * β) (-1 + 2 * α) =
            (cert.pDen : ℝ) * evalPolyAB cert.pTerms cert.pDen ((1 + (sgn : ℝ) * β) / 2) α := by
          unfold evalPolyAB
          rw [show 2 * ((1 + (sgn : ℝ) * β) / 2) - 1 = (sgn : ℝ) * β by ring,
              show (-1 : ℝ) + 2 * α = 2 * α - 1 by ring]
          field_simp [hpD_pos.ne']
        rw [heq]
        refine mul_le_mul_of_nonneg_left ?_ hpD_pos.le
        exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans
          (polyCert_sym4_le_envelopePhi hg _ α)
  | polySwap idx =>
    dsimp only at hok
    cases hg : getOpt polyCerts idx with
    | none => rw [hg] at hok; simp at hok
    | some cert =>
      rw [hg] at hok; dsimp only at hok
      split_ifs at hok with hpD hok0
      · simp at hok
      · simp at hok
      have hpD' : Nat.blt 0 cert.pDen = true := by cases h0 : Nat.blt 0 cert.pDen <;> simp_all
      have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD'
      rcases hpt : polyTermsTo2D cert.deg sgn (swapPTerms cert.pTerms) with ⟨t0, ok0⟩
      rw [hpt] at hok hok0
      cases ok0 with
      | false => simp at hok0
      | true =>
        injection hok with h1 hrest; injection hrest with h2 _; subst h1 h2
        refine ⟨by rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact hpD_pos, fun β α => ?_⟩
        obtain ⟨huw0, hev0⟩ := polyTermsTo2D_sound cert.deg sgn (swapPTerms cert.pTerms) (by rw [hpt])
        rw [hpt] at huw0 hev0
        rw [withRows_eq, evalPoly2D_poly2DSubY (-1) 2 1 (by norm_num) huw0, hev0, evalPolyXY_swapPTerms]
        simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.ofNat_eq_natCast, Int.cast_natCast,
          one_pow, one_mul, div_one]
        have heq : evalPolyXY cert.pTerms (-1 + 2 * α) ((sgn : ℝ) * β) =
            (cert.pDen : ℝ) * evalPolyAB cert.pTerms cert.pDen α ((1 + (sgn : ℝ) * β) / 2) := by
          unfold evalPolyAB
          rw [show 2 * ((1 + (sgn : ℝ) * β) / 2) - 1 = (sgn : ℝ) * β by ring,
              show (-1 : ℝ) + 2 * α = 2 * α - 1 by ring]
          field_simp [hpD_pos.ne']
        rw [heq]
        refine mul_le_mul_of_nonneg_left ?_ hpD_pos.le
        exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans
          (polyCert_sym4_le_envelopePhi hg _ α)
  | polyDual idx =>
    dsimp only at hok
    cases hg : getOpt polyCerts idx with
    | none => rw [hg] at hok; simp at hok
    | some cert =>
      rw [hg] at hok; dsimp only at hok
      split_ifs at hok with hpD hok0
      · simp at hok
      · simp at hok
      have hpD' : Nat.blt 0 cert.pDen = true := by cases h0 : Nat.blt 0 cert.pDen <;> simp_all
      have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD'
      rcases hpt : polyTermsTo2D cert.deg (-sgn) cert.pTerms with ⟨t0, ok0⟩
      rw [hpt] at hok hok0
      cases ok0 with
      | false => simp at hok0
      | true =>
        injection hok with h1 hrest; injection hrest with h2 _; subst h1 h2
        have hS_pos : (0 : ℝ) < ((2 * Int.ofNat cert.pDen : Int) : ℝ) := by
          simp only [Int.cast_mul, Int.cast_ofNat, Int.ofNat_eq_natCast, Int.cast_natCast]; positivity
        refine ⟨hS_pos, fun β α => ?_⟩
        obtain ⟨huw0, hev0⟩ := polyTermsTo2D_sound cert.deg (-sgn) cert.pTerms (by rw [hpt])
        rw [hpt] at huw0 hev0
        rw [withRows_eq, withRows_eq, evalPoly2D_poly2DAdd, evalPoly2D_poly2DScale,
            evalPoly2D_poly2DSubY 1 (-2) 1 (by norm_num) huw0, hev0]
        simp only [evalPoly2D, evalPoly1, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
          Int.ofNat_eq_natCast, Int.cast_natCast,
          Int.cast_mul, Int.cast_zero, one_pow, one_mul, div_one, mul_zero, add_zero]
        have hx : -(sgn : ℝ) * β = 2 * (1 - (1 + (sgn : ℝ) * β) / 2) - 1 := by ring
        have hy : 1 + -2 * α = 2 * (1 - α) - 1 := by ring
        rw [hx, hy]
        have heq : 2 * evalPolyXY cert.pTerms (2 * (1 - (1 + (sgn : ℝ) * β) / 2) - 1) (2 * (1 - α) - 1) +
            (-(cert.pDen : ℝ) + α * (2 * (cert.pDen : ℝ)) + β * ((cert.pDen : ℝ) * (sgn : ℝ))) =
            2 * (cert.pDen : ℝ) * ((1 + (sgn : ℝ) * β) / 2 + α - 1 +
              evalPolyAB cert.pTerms cert.pDen (1 - (1 + (sgn : ℝ) * β) / 2) (1 - α)) := by
          unfold evalPolyAB; field_simp [hpD_pos.ne']; ring
        rw [heq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (1 + (sgn : ℝ) * β) / 2 + α - 1 +
            evalPolyAB cert.pTerms cert.pDen (1 - (1 + (sgn : ℝ) * β) / 2) (1 - α) ≤
            dualPhi (polyPhiKron cert) ((1 + (sgn : ℝ) * β) / 2) α :=
          (add_le_add le_rfl (le_max_left _ _)).trans (le_max_right _ _)
        exact (h1.trans ((le_max_left _ _).trans (le_max_right _ _))).trans
          (polyCert_sym4_le_envelopePhi hg _ α)
  | polyDualSwap idx =>
    dsimp only at hok
    cases hg : getOpt polyCerts idx with
    | none => rw [hg] at hok; simp at hok
    | some cert =>
      rw [hg] at hok; dsimp only at hok
      split_ifs at hok with hpD hok0
      · simp at hok
      · simp at hok
      have hpD' : Nat.blt 0 cert.pDen = true := by cases h0 : Nat.blt 0 cert.pDen <;> simp_all
      have hpD_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpD'
      rcases hpt : polyTermsTo2D cert.deg (-sgn) (swapPTerms cert.pTerms) with ⟨t0, ok0⟩
      rw [hpt] at hok hok0
      cases ok0 with
      | false => simp at hok0
      | true =>
        injection hok with h1 hrest; injection hrest with h2 _; subst h1 h2
        have hS_pos : (0 : ℝ) < ((2 * Int.ofNat cert.pDen : Int) : ℝ) := by
          simp only [Int.cast_mul, Int.cast_ofNat, Int.ofNat_eq_natCast, Int.cast_natCast]; positivity
        refine ⟨hS_pos, fun β α => ?_⟩
        obtain ⟨huw0, hev0⟩ := polyTermsTo2D_sound cert.deg (-sgn) (swapPTerms cert.pTerms) (by rw [hpt])
        rw [hpt] at huw0 hev0
        rw [withRows_eq, withRows_eq, evalPoly2D_poly2DAdd, evalPoly2D_poly2DScale,
            evalPoly2D_poly2DSubY 1 (-2) 1 (by norm_num) huw0, hev0, evalPolyXY_swapPTerms]
        simp only [evalPoly2D, evalPoly1, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
          Int.ofNat_eq_natCast, Int.cast_natCast,
          Int.cast_mul, Int.cast_zero, one_pow, one_mul, div_one, mul_zero, add_zero]
        have hx : -(sgn : ℝ) * β = 2 * (1 - (1 + (sgn : ℝ) * β) / 2) - 1 := by ring
        have hy : 1 + -2 * α = 2 * (1 - α) - 1 := by ring
        rw [hx, hy]
        have heq : 2 * evalPolyXY cert.pTerms (2 * (1 - α) - 1) (2 * (1 - (1 + (sgn : ℝ) * β) / 2) - 1) +
            (-(cert.pDen : ℝ) + α * (2 * (cert.pDen : ℝ)) + β * ((cert.pDen : ℝ) * (sgn : ℝ))) =
            2 * (cert.pDen : ℝ) * (α + (1 + (sgn : ℝ) * β) / 2 - 1 +
              evalPolyAB cert.pTerms cert.pDen (1 - α) (1 - (1 + (sgn : ℝ) * β) / 2)) := by
          unfold evalPolyAB; field_simp [hpD_pos.ne']; ring
        rw [heq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : α + (1 + (sgn : ℝ) * β) / 2 - 1 +
            evalPolyAB cert.pTerms cert.pDen (1 - α) (1 - (1 + (sgn : ℝ) * β) / 2) ≤
            dualPhi (polyPhiKron cert) α ((1 + (sgn : ℝ) * β) / 2) :=
          (add_le_add le_rfl (le_max_left _ _)).trans (le_max_right _ _)
        exact (h1.trans ((le_max_right _ _).trans (le_max_right _ _))).trans
          (polyCert_sym4_le_envelopePhi hg _ α)
  | sqrtOrig _ | sqrtSwap _ | sqrtDual _ | sqrtDualSwap _ => simp at hok

private lemma le_maxWidth {rows : List (List Int)} {r : List Int} (hr : r ∈ rows) :
    r.length ≤ maxWidth rows := by
  induction rows with
  | nil => cases hr
  | cons a as ih =>
    rcases List.mem_cons.mp hr with rfl | h'
    · exact Nat.le_max_left _ _
    · exact (ih h').trans (Nat.le_max_right _ _)

private lemma checkBoxBranch2D_sound {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {bLo bHi : Int} {bDen : Nat} {wa wb tau uBound : QVal} {bx : BoxBranch2D}
    (hwa : qNonneg wa = true) (hwb : qNonneg wb = true)
    (htau : qValid tau = true) (huB : qValid uBound = true)
    (hbx : checkBoxBranch2D polyCerts bLo bHi bDen wa wb tau uBound bx = true) :
    ∀ β ∈ Icc ((bLo : ℝ) / (bDen : ℝ)) ((bHi : ℝ) / (bDen : ℝ)),
    ∀ α ∈ Icc (evalQVal ⟨bx.aLo, bx.aDen⟩) (evalQVal ⟨bx.aHi, bx.aDen⟩),
      lorenzBranchG (evalQVal wa) (evalQVal wb) (envelopePhi polyCerts sqrtCerts)
        (evalQVal tau) β α ≤ evalQVal uBound := by
  unfold checkBoxBranch2D at hbx
  dsimp only at hbx
  split_ifs at hbx with hokBox hokPM
  rcases hatP : polyAtom2D polyCerts 1 bx.atomP with ⟨pP, sP, okP⟩
  rcases hatM : polyAtom2D polyCerts (-1) bx.atomM with ⟨pM, sM, okM⟩
  rw [hatP, hatM] at hbx hokPM
  have hokPM' : PolySOSEval.band okP okM = true := by cases h0 : PolySOSEval.band okP okM <;> simp_all
  obtain ⟨rfl, rfl⟩ := (band_eq_true_iff _ _).mp hokPM'
  obtain ⟨hsP_pos, hP_le⟩ := polyAtom2D_sound (sqrtCerts := sqrtCerts) (Or.inl rfl) hatP
  obtain ⟨hsM_pos, hM_le⟩ := polyAtom2D_sound (sqrtCerts := sqrtCerts) (Or.inr rfl) hatM
  rw [withRows_eq] at hbx
  have h2d := checkPoly2DNonnegIcc_sound hbx (fun r hr => (le_maxWidth hr).trans (Nat.le_max_right 1 _))
  intro β hβ α hα
  have hnn := h2d β hβ α hα
  rw [evalPoly2D_poly2DAdd, evalPoly2D_poly2DAdd, evalPoly2D_poly2DScale, evalPoly2D_poly2DScale] at hnn
  simp only [evalPoly2D, evalPoly1, withInt_eq, id, mul_zero, add_zero, Int.cast_mul, Int.cast_neg,
    Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_ofNat] at hnn
  obtain ⟨hwa_v, hwa_nn⟩ := qNonneg_sound hwa
  obtain ⟨hwb_v, hwb_nn⟩ := qNonneg_sound hwb
  have hwaD_pos := qValid_pos hwa_v
  have hwbD_pos := qValid_pos hwb_v
  have htauD_pos := qValid_pos htau
  have huD_pos := qValid_pos huB
  have hwaN_nn : (0 : ℝ) ≤ (wa.num : ℝ) := by
    have := mul_nonneg hwa_nn hwaD_pos.le; unfold evalQVal at this
    rwa [div_mul_cancel₀ _ hwaD_pos.ne'] at this
  have hwbN_nn : (0 : ℝ) ≤ (wb.num : ℝ) := by
    have := mul_nonneg hwb_nn hwbD_pos.le; unfold evalQVal at this
    rwa [div_mul_cancel₀ _ hwbD_pos.ne'] at this
  have hkP_nn : (0 : ℝ) ≤ 2 * (wa.num : ℝ) * (wb.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sM : ℝ) := by
    positivity
  have hkM_nn : (0 : ℝ) ≤ 2 * (wb.num : ℝ) * (wa.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sP : ℝ) := by
    positivity
  have hP' := hP_le β α
  have hM' := hM_le β α
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, ← sub_eq_add_neg] at hP' hM'
  have hcomb : 0 ≤
      (2 * (wa.num : ℝ) * (wb.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sM : ℝ)) *
        ((sP : ℝ) * envelopePhi polyCerts sqrtCerts ((1 + β) / 2) α) +
      (2 * (wb.num : ℝ) * (wa.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sP : ℝ)) *
        ((sM : ℝ) * envelopePhi polyCerts sqrtCerts ((1 - β) / 2) α) +
      (2 * ((wa.den : ℝ) * (wb.den : ℝ) * (sP : ℝ) * (sM : ℝ)) * (tau.den : ℝ) * (uBound.num : ℝ) +
        α * -(((wa.den : ℝ) * (wb.den : ℝ) * (sP : ℝ) * (sM : ℝ)) *
          ((tau.den : ℝ) - (tau.num : ℝ)) * (uBound.den : ℝ))) :=
    hnn.trans (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hP' hkP_nn)
                  (mul_le_mul_of_nonneg_left hM' hkM_nn)) le_rfl)
  have hS_pos : (0 : ℝ) < 2 * (wa.den : ℝ) * (wb.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) *
      (sP : ℝ) * (sM : ℝ) := by positivity
  have hfact : 2 * (wa.den : ℝ) * (wb.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sP : ℝ) * (sM : ℝ) *
      (evalQVal uBound - lorenzBranchG (evalQVal wa) (evalQVal wb)
        (envelopePhi polyCerts sqrtCerts) (evalQVal tau) β α) =
      (2 * (wa.num : ℝ) * (wb.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sM : ℝ)) *
        ((sP : ℝ) * envelopePhi polyCerts sqrtCerts ((1 + β) / 2) α) +
      (2 * (wb.num : ℝ) * (wa.den : ℝ) * (tau.den : ℝ) * (uBound.den : ℝ) * (sP : ℝ)) *
        ((sM : ℝ) * envelopePhi polyCerts sqrtCerts ((1 - β) / 2) α) +
      (2 * ((wa.den : ℝ) * (wb.den : ℝ) * (sP : ℝ) * (sM : ℝ)) * (tau.den : ℝ) * (uBound.num : ℝ) +
        α * -(((wa.den : ℝ) * (wb.den : ℝ) * (sP : ℝ) * (sM : ℝ)) *
          ((tau.den : ℝ) - (tau.num : ℝ)) * (uBound.den : ℝ))) := by
    unfold lorenzBranchG evalQVal
    field_simp [hwaD_pos.ne', hwbD_pos.ne', htauD_pos.ne', huD_pos.ne']
    ring
  linarith [nonneg_of_mul_nonneg_right (by rw [hfact]; exact hcomb) hS_pos]

private lemma checkBoxesBranch2DFrom_sound {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {bLo bHi : Int} {bDen : Nat} {wa wb tau uBound : QVal}
    (hwa : qNonneg wa = true) (hwb : qNonneg wb = true)
    (htau : qValid tau = true) (huB : qValid uBound = true)
    (cur : QVal) (boxes : List BoxBranch2D)
    (h : checkBoxesBranch2DFrom polyCerts bLo bHi bDen wa wb tau uBound cur boxes = true)
    (hne : boxes ≠ []) :
    ∀ β ∈ Icc ((bLo : ℝ) / (bDen : ℝ)) ((bHi : ℝ) / (bDen : ℝ)),
    ∀ α ∈ Icc (evalQVal cur) 1,
      lorenzBranchG (evalQVal wa) (evalQVal wb) (envelopePhi polyCerts sqrtCerts)
        (evalQVal tau) β α ≤ evalQVal uBound := by
  induction boxes generalizing cur with
  | nil => exact absurd rfl hne
  | cons bx rest ih =>
    unfold checkBoxesBranch2DFrom at h
    obtain ⟨heq, hrest⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hbx, htail⟩ := (band_eq_true_iff _ _).mp hrest
    have hcur_eq : evalQVal cur = evalQVal ⟨bx.aLo, bx.aDen⟩ := (qEq_sound heq).2.2
    have hbx_le := checkBoxBranch2D_sound (sqrtCerts := sqrtCerts) hwa hwb htau huB hbx
    intro β hβ α hα
    by_cases hle : α ≤ evalQVal ⟨bx.aHi, bx.aDen⟩
    · exact hbx_le β hβ α ⟨by linarith [hα.1, hcur_eq], hle⟩
    · cases rest with
      | nil =>
        unfold checkBoxesBranch2DFrom at htail
        have h1 : evalQVal ⟨bx.aHi, bx.aDen⟩ = 1 := by simpa [evalQVal] using (qEq_sound htail).2.2
        linarith [hα.2]
      | cons bx2 rest2 =>
        exact ih ⟨bx.aHi, bx.aDen⟩ htail (List.cons_ne_nil _ _) β hβ α ⟨le_of_not_ge hle, hα.2⟩

private lemma checkSlices2DFrom_sound {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {wa wb tau uBound : QVal}
    (hwa : qNonneg wa = true) (hwb : qNonneg wb = true)
    (htau : qValid tau = true) (huB : qValid uBound = true)
    (cur target : QVal) (slices : List SliceBranch2D)
    (h : checkSlices2DFrom polyCerts wa wb tau uBound cur target slices = true)
    (hne : slices ≠ []) :
    ∀ β ∈ Icc (evalQVal cur) (evalQVal target),
      U_branch (evalQVal wa) (evalQVal wb) (envelopePhi polyCerts sqrtCerts) (evalQVal tau) β ≤
        evalQVal uBound := by
  induction slices generalizing cur with
  | nil => exact absurd rfl hne
  | cons sl rest ih =>
    unfold checkSlices2DFrom at h
    obtain ⟨_, hrest⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨heq, hrest⟩ := (band_eq_true_iff _ _).mp hrest
    obtain ⟨hbxs, htail⟩ := (band_eq_true_iff _ _).mp hrest
    have hcur_eq : evalQVal cur = (sl.bLo : ℝ) / (sl.bDen : ℝ) := (qEq_sound heq).2.2
    have hbxs_ne : sl.boxes ≠ [] := by
      intro hemp; rw [hemp] at hbxs; unfold checkBoxesBranch2DFrom at hbxs
      have h01 := (qEq_sound hbxs).2.2; simp [evalQVal] at h01
    have hpt := checkBoxesBranch2DFrom_sound (sqrtCerts := sqrtCerts) hwa hwb htau huB ⟨0, 1⟩ sl.boxes hbxs hbxs_ne
    have h0 : evalQVal ⟨0, 1⟩ = 0 := by simp [evalQVal]
    rw [h0] at hpt
    intro β hβ
    by_cases hle : β ≤ (sl.bHi : ℝ) / (sl.bDen : ℝ)
    · unfold U_branch
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨α, hα, rfl⟩
      exact hpt β ⟨by linarith [hβ.1, hcur_eq], hle⟩ α hα
    · cases rest with
      | nil =>
        unfold checkSlices2DFrom at htail
        have ht_eq : (sl.bHi : ℝ) / (sl.bDen : ℝ) = evalQVal target := (qEq_sound htail).2.2
        linarith [hβ.2]
      | cons sl2 rest2 =>
        exact ih ⟨sl.bHi, sl.bDen⟩ htail (List.cons_ne_nil _ _) β ⟨le_of_not_ge hle, hβ.2⟩

/-- **Soundness of Exact 2D `Poly` Branch Verifier (`U_branch_le_of_checkBranch2DPoly`):** -/
theorem U_branch_le_of_checkBranch2DPoly {polyCerts : List PolySOSCertKron}
    {sqrtCerts : List SqrtSOSCertKron} {cert : Branch2DPolyCert}
    (h : checkBranch2DPoly polyCerts cert = true) (hne : cert.slices ≠ []) :
    ∀ β ∈ Icc (evalQVal cert.bLo) (evalQVal cert.bHi),
      U_branch (evalQVal cert.wa) (evalQVal cert.wb) (envelopePhi polyCerts sqrtCerts)
        (evalQVal cert.tau) β ≤ evalQVal cert.uBound := by
  unfold checkBranch2DPoly at h
  obtain ⟨hokP, hsl⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hwa, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hwb, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨htau, huB⟩ := (band_eq_true_iff _ _).mp hokP
  exact checkSlices2DFrom_sound (sqrtCerts := sqrtCerts) hwa hwb htau huB cert.bLo cert.bHi cert.slices hsl hne

end Bern2DSound

/-! ## 6. Complete 5-Channel Interior Cover Soundness (`b`, `1 - b`, `u`, `v`, `f`) -/

private lemma U_branch_le_of_checkBranchCert {r : ℝ}
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    (hEnv : TwoPointValid r (envelopePhi polyCerts sqrtCerts))
    {bc : BranchCert} (h : checkBranchCert polyCerts sqrtCerts bc = true)
    (hbl_lt : evalQVal bc.bLo < evalQVal bc.bHi ∨
      match bc with | .sliced c => c.slices ≠ [] | .poly2D c => c.slices ≠ []) :
    ∀ β ∈ Icc (evalQVal bc.bLo) (evalQVal bc.bHi),
      U_branch (evalQVal bc.wa) (evalQVal bc.wb) (envelopePhi polyCerts sqrtCerts)
        (evalQVal bc.tau) β ≤ evalQVal bc.uBound := by
  cases bc with
  | sliced c =>
    have hne : c.slices ≠ [] := by
      rcases hbl_lt with hlt | hne
      · intro hemp
        unfold checkBranchCert checkBranchSliced at h
        obtain ⟨_, hsl⟩ := (band_eq_true_iff _ _).mp h
        rw [hemp] at hsl; unfold checkSlicesBetaFrom at hsl
        have heq := (qEq_sound hsl).2.2; dsimp [BranchCert.bLo, BranchCert.bHi] at hlt; linarith
      · exact hne
    exact U_branch_le_of_checkBranchSliced hEnv h hne
  | poly2D c =>
    have hne : c.slices ≠ [] := by
      rcases hbl_lt with hlt | hne
      · intro hemp
        unfold checkBranchCert checkBranch2DPoly at h
        obtain ⟨_, hsl⟩ := (band_eq_true_iff _ _).mp h
        rw [hemp] at hsl; unfold checkSlices2DFrom at hsl
        have heq := (qEq_sound hsl).2.2; dsimp [BranchCert.bLo, BranchCert.bHi] at hlt; linarith
      · exact hne
    exact U_branch_le_of_checkBranch2DPoly h hne

/-- **Soundness of `checkFChannelCert` (`min (U_Phi(τ; 1/2)) (U_{b,1}(r, τ; β)) ≤ uBound`):** -/
theorem fChannel_bound_of_checkFChannelCert
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {rAnc bLo bHi tau uBound : QVal} {fc : FChannelCert}
    (hr0 : 0 ≤ evalQVal rAnc) (hr1 : evalQVal rAnc ≤ 1)
    (hb0 : -1 ≤ evalQVal bLo) (hb1 : evalQVal bHi ≤ 1)
    (hEnv : TwoPointValid (evalQVal rAnc) (envelopePhi polyCerts sqrtCerts))
    (h : checkFChannelCert polyCerts sqrtCerts rAnc bLo bHi tau uBound fc = true)
    (hbl_lt : evalQVal bLo < evalQVal bHi) :
    ∀ β ∈ Icc (evalQVal bLo) (evalQVal bHi),
      min (U_Phi (envelopePhi polyCerts sqrtCerts) (evalQVal tau) (1 / 2))
          (U_b1 (evalQVal rAnc) (envelopePhi polyCerts sqrtCerts) (evalQVal tau) β) ≤
        evalQVal uBound := by
  intro β hβ
  cases fc with
  | plain u =>
    unfold checkFChannelCert at h
    obtain ⟨hmu, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨htau, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hu, hu1d⟩ := (band_eq_true_iff _ _).mp h
    have h1 := U_Phi_le_of_checkU1DEnv hu1d
    have hmu_eq : evalQVal u.mu = 1 / 2 := by simpa [evalQVal] using (qEq_sound hmu).2.2
    have htau_eq : evalQVal u.tau = evalQVal tau := (qEq_sound htau).2.2
    have hu_le : evalQVal u.uBound ≤ evalQVal uBound := (qLe_sound hu).2.2
    rw [hmu_eq, htau_eq] at h1
    exact (min_le_left _ _).trans (h1.trans hu_le)
  | sep br1 br2 uTot =>
    unfold checkFChannelCert at h
    dsimp only at h
    obtain ⟨hrV, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hb1lo, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hb1hi, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hb2lo, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hb2hi, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hwa1, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hwb1, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hwa2, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hwb2, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨htau1, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨htau2, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hsumU, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨huTot, h⟩ := (band_eq_true_iff _ _).mp h
    obtain ⟨hbr1, hbr2⟩ := (band_eq_true_iff _ _).mp h
    have hrD_pos := qValid_pos hrV
    have hw1_eq : evalQVal br1.wa = (1 - evalQVal rAnc) / 4 := by
      have := (qEq_sound hwa1).2.2; unfold evalQVal at this ⊢
      simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] at this
      rw [this]; field_simp [hrD_pos.ne']
    have hw2_eq : evalQVal br1.wb = (1 + evalQVal rAnc) / 4 := by
      have := (qEq_sound hwb1).2.2; unfold evalQVal at this ⊢
      simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] at this
      rw [this]; field_simp [hrD_pos.ne']
    have hw3_eq : evalQVal br2.wa = (1 + evalQVal rAnc) / 4 := by
      have := (qEq_sound hwa2).2.2; unfold evalQVal at this ⊢
      simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] at this
      rw [this]; field_simp [hrD_pos.ne']
    have hw4_eq : evalQVal br2.wb = (1 - evalQVal rAnc) / 4 := by
      have := (qEq_sound hwb2).2.2; unfold evalQVal at this ⊢
      simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] at this
      rw [this]; field_simp [hrD_pos.ne']
    have h1 := U_branch_le_of_checkBranchCert hEnv hbr1
      (Or.inl (by rw [(qEq_sound hb1lo).2.2, (qEq_sound hb1hi).2.2]; exact hbl_lt))
      β ⟨by rw [(qEq_sound hb1lo).2.2]; exact hβ.1, by rw [(qEq_sound hb1hi).2.2]; exact hβ.2⟩
    have h2 := U_branch_le_of_checkBranchCert hEnv hbr2
      (Or.inl (by rw [(qEq_sound hb2lo).2.2, (qEq_sound hb2hi).2.2]; exact hbl_lt))
      β ⟨by rw [(qEq_sound hb2lo).2.2]; exact hβ.1, by rw [(qEq_sound hb2hi).2.2]; exact hβ.2⟩
    rw [hw1_eq, hw2_eq, (qEq_sound htau1).2.2] at h1
    rw [hw3_eq, hw4_eq, (qEq_sound htau2).2.2] at h2
    have hsum_le : evalQVal br1.uBound + evalQVal br2.uBound ≤ evalQVal uTot := by
      obtain ⟨hsum_v, _, hle⟩ := qLe_sound hsumU
      have hprod_pos : (0 : ℝ) < (br1.uBound.den : ℝ) * (br2.uBound.den : ℝ) := by
        have := qValid_pos hsum_v; simpa [Nat.cast_mul] using this
      have hd1 : (0 : ℝ) < (br1.uBound.den : ℝ) := by
        rcases Nat.eq_zero_or_pos br1.uBound.den with h0 | hp
        · simp [h0] at hprod_pos
        · exact_mod_cast hp
      have hd2 : (0 : ℝ) < (br2.uBound.den : ℝ) := by
        rcases Nat.eq_zero_or_pos br2.uBound.den with h0 | hp
        · simp [h0] at hprod_pos
        · exact_mod_cast hp
      have heq : evalQVal ⟨br1.uBound.num * Int.ofNat br2.uBound.den + br2.uBound.num * Int.ofNat br1.uBound.den,
          br1.uBound.den * br2.uBound.den⟩ = evalQVal br1.uBound + evalQVal br2.uBound := by
        unfold evalQVal
        simp only [Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
        field_simp [hd1.ne', hd2.ne']
      rwa [heq] at hle
    have hu_le : evalQVal uTot ≤ evalQVal uBound := (qLe_sound huTot).2.2
    have hr_abs : |evalQVal rAnc| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
    have hβ_mem : β ∈ Icc (-1 : ℝ) 1 := ⟨le_trans hb0 hβ.1, le_trans hβ.2 hb1⟩
    refine (min_le_right _ _).trans ?_
    rw [U_b1_eq_add_branches hr_abs hEnv (evalQVal tau) hβ_mem]
    linarith

private lemma checkChannel_oneFunc_U_le
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {rAnc bLo bHi tau uBound : QVal} {ch : ChannelKind} {u : U1DEnvCert}
    (hEnv : TwoPointValid (evalQVal rAnc) (envelopePhi polyCerts sqrtCerts))
    (h : checkChannelCert polyCerts sqrtCerts rAnc bLo bHi tau uBound (.oneFunc ch u) = true) :
    0 ≤ evalQVal rAnc ∧ evalQVal rAnc ≤ 1 ∧
    0 ≤ evalQVal bLo ∧ evalQVal bLo ≤ evalQVal bHi ∧ evalQVal bHi ≤ 1 ∧
    U_Phi (envelopePhi polyCerts sqrtCerts) (evalQVal tau) (evalQVal (channelMuHi ch bLo bHi)) ≤
      evalQVal uBound := by
  unfold checkChannelCert at h
  dsimp only at h
  split_ifs at h with hdom
  have hdom' : PolySOSEval.band (qNonneg rAnc)
      (PolySOSEval.band (qLe rAnc ⟨1, 1⟩)
        (PolySOSEval.band (qNonneg bLo)
          (PolySOSEval.band (qLe bLo bHi)
            (PolySOSEval.band (qLe bHi ⟨1, 1⟩)
              (PolySOSEval.band (qValid tau) (qValid uBound)))))) = true := by
    cases h0 : PolySOSEval.band (qNonneg rAnc) _ <;> simp_all
  obtain ⟨hr0, hdom'⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨hr1, hdom'⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨hb0, hdom'⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨hble, hdom'⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨hb1, _⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨hmu_le, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨htau_eq, h⟩ := (band_eq_true_iff _ _).mp h
  obtain ⟨hu_le, hu1d⟩ := (band_eq_true_iff _ _).mp h
  have h1 : evalQVal ⟨1, 1⟩ = 1 := by simp [evalQVal]
  have hr1' : evalQVal rAnc ≤ 1 := by simpa [h1] using (qLe_sound hr1).2.2
  have hb0' : 0 ≤ evalQVal bLo := (qNonneg_sound hb0).2
  have hble' : evalQVal bLo ≤ evalQVal bHi := (qLe_sound hble).2.2
  have hb1' : evalQVal bHi ≤ 1 := by simpa [h1] using (qLe_sound hb1).2.2
  have hU := U_Phi_le_of_checkU1DEnv hu1d
  rw [(qEq_sound htau_eq).2.2] at hU
  have hmu_mem : evalQVal u.mu ∈ Icc (0 : ℝ) 1 := by
    unfold checkU1DEnv at hu1d
    obtain ⟨hokP, _⟩ := (band_eq_true_iff _ _).mp hu1d
    obtain ⟨h0, hokP⟩ := (band_eq_true_iff _ _).mp hokP
    obtain ⟨h1u, _⟩ := (band_eq_true_iff _ _).mp hokP
    exact ⟨(qNonneg_sound h0).2, by simpa [h1] using (qLe_sound h1u).2.2⟩
  have htgt_mem : evalQVal (channelMuHi ch bLo bHi) ∈ Icc (0 : ℝ) 1 := by
    have hbl_pos := qValid_pos (qNonneg_sound hb0).1
    have hbh_pos := qValid_pos (qLe_sound hble).2.1
    cases ch with
    | chB => exact ⟨le_trans hb0' hble', hb1'⟩
    | chOneSubB =>
      have : evalQVal (channelMuHi .chOneSubB bLo bHi) = 1 - evalQVal bLo := by
        unfold channelMuHi evalQVal
        simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp [hbl_pos.ne']
      rw [this]; exact ⟨by linarith, by linarith⟩
    | chU =>
      have : evalQVal (channelMuHi .chU bLo bHi) = (1 - evalQVal bLo) / 2 := by
        unfold channelMuHi evalQVal
        simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hbl_pos.ne']
      rw [this]; exact ⟨by linarith, by linarith⟩
    | chV =>
      have : evalQVal (channelMuHi .chV bLo bHi) = (1 + evalQVal bHi) / 2 := by
        unfold channelMuHi evalQVal
        simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hbh_pos.ne']
      rw [this]; exact ⟨by linarith, by linarith⟩
    | chF =>
      have : evalQVal (channelMuHi .chF bLo bHi) = 1 / 2 := by unfold channelMuHi evalQVal; norm_num
      rw [this]; norm_num
  have hmono := monotoneOn_U_Phi hEnv (evalQVal tau) htgt_mem hmu_mem (qLe_sound hmu_le).2.2
  exact ⟨(qNonneg_sound hr0).2, hr1', hb0', hble', hb1', hmono.trans (hU.trans (qLe_sound hu_le).2.2)⟩

private lemma checkChannelCert_dom
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {rAnc bLo bHi tau uBound : QVal} {cc : ChannelCert}
    (hchk : checkChannelCert polyCerts sqrtCerts rAnc bLo bHi tau uBound cc = true) :
    0 ≤ evalQVal rAnc ∧ evalQVal rAnc ≤ 1 ∧ qValid bLo = true ∧ qValid bHi = true := by
  unfold checkChannelCert at hchk; dsimp only at hchk; split_ifs at hchk with hdom
  have hdom' : PolySOSEval.band (qNonneg rAnc)
      (PolySOSEval.band (qLe rAnc ⟨1, 1⟩)
        (PolySOSEval.band (qNonneg bLo)
          (PolySOSEval.band (qLe bLo bHi)
            (PolySOSEval.band (qLe bHi ⟨1, 1⟩)
              (PolySOSEval.band (qValid tau) (qValid uBound)))))) = true := by
    cases h0 : PolySOSEval.band (qNonneg rAnc) _ <;> simp_all
  obtain ⟨h0, hdom'⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨h1, hdom'⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨hb0, hdom'⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨hble, _⟩ := (band_eq_true_iff _ _).mp hdom'
  exact ⟨(qNonneg_sound h0).2, by simpa [evalQVal] using (qLe_sound h1).2.2,
    (qNonneg_sound hb0).1, (qLe_sound hble).2.1⟩

/-- **Interior `b`-Channel Soundness from Multi-Atom 4D SOS Envelope:** -/
theorem lorenz_channel_b_of_SOS {ι : Type*} [Fintype ι] [DecidableEq ι]
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {rAnc bLo bHi tau uBound : QVal} {u : U1DEnvCert}
    (hp : ∀ c ∈ polyCerts, checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal rAnc)
    (hs : ∀ c ∈ sqrtCerts, checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal rAnc)
    (hchk : checkChannelCert polyCerts sqrtCerts rAnc bLo bHi tau uBound (.oneFunc .chB u) = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ evalQVal rAnc)
    {d : (ι → Bool) → ℝ} (hd : ∀ z, d z ∈ Icc (0 : ℝ) 1) (hB_hi : QStab.E d ≤ evalQVal bHi) :
    QStab.E (fun z => max (QStab.T r' d z - evalQVal tau) 0) ≤ evalQVal uBound := by
  obtain ⟨hr0, hr1', _, _⟩ := checkChannelCert_dom hchk
  have hEnv := twoPointValid_envelopePhi (abs_le.mpr ⟨by linarith, hr1'⟩) hp hs
  obtain ⟨_, hr1, _, _, hb1, hU⟩ := checkChannel_oneFunc_U_le hEnv hchk
  exact (lorenz_channel_b hr'0 hrr hr1 hEnv hd hB_hi hb1 (evalQVal tau)).trans hU

/-- **Interior `(1 - b)`-Channel Soundness from Multi-Atom 4D SOS Envelope:** -/
theorem lorenz_channel_one_sub_b_of_SOS {ι : Type*} [Fintype ι] [DecidableEq ι]
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {rAnc bLo bHi tau uBound : QVal} {u : U1DEnvCert}
    (hp : ∀ c ∈ polyCerts, checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal rAnc)
    (hs : ∀ c ∈ sqrtCerts, checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal rAnc)
    (hchk : checkChannelCert polyCerts sqrtCerts rAnc bLo bHi tau uBound (.oneFunc .chOneSubB u) = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ evalQVal rAnc)
    {d : (ι → Bool) → ℝ} (hd : ∀ z, d z ∈ Icc (0 : ℝ) 1) (hB_lo : evalQVal bLo ≤ QStab.E d) :
    QStab.E (fun z => max (1 - QStab.T r' d z - evalQVal tau) 0) ≤ evalQVal uBound := by
  obtain ⟨hr0, hr1', hbLoV, _⟩ := checkChannelCert_dom hchk
  have hEnv := twoPointValid_envelopePhi (abs_le.mpr ⟨by linarith, hr1'⟩) hp hs
  obtain ⟨_, hr1, hb0, _, _, hU⟩ := checkChannel_oneFunc_U_le hEnv hchk
  have hmu : evalQVal (channelMuHi .chOneSubB bLo bHi) = 1 - evalQVal bLo := by
    have hbl_pos := qValid_pos hbLoV
    unfold channelMuHi evalQVal
    simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp [hbl_pos.ne']
  rw [hmu] at hU
  exact (lorenz_channel_one_sub_b hr'0 hrr hr1 hEnv hd hb0 hB_lo (evalQVal tau)).trans hU

/-- **Interior `u`-Channel Soundness from Multi-Atom 4D SOS Envelope:** -/
theorem lorenz_channel_u_of_SOS {ι : Type*} [Fintype ι] [DecidableEq ι]
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {rAnc bLo bHi tau uBound : QVal} {u : U1DEnvCert}
    (hp : ∀ c ∈ polyCerts, checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal rAnc)
    (hs : ∀ c ∈ sqrtCerts, checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal rAnc)
    (hchk : checkChannelCert polyCerts sqrtCerts rAnc bLo bHi tau uBound (.oneFunc .chU u) = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ evalQVal rAnc)
    {c d : (ι → Bool) → ℝ} (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : QStab.E c = 0) (hB_lo : evalQVal bLo ≤ QStab.E d) :
    QStab.E (fun z => (max ((1 - QStab.T r' d z + QStab.T r' c z) / 2 - evalQVal tau) 0 +
                       max ((1 - QStab.T r' d z - QStab.T r' c z) / 2 - evalQVal tau) 0) / 2) ≤
      evalQVal uBound := by
  obtain ⟨hr0, hr1', hbLoV, _⟩ := checkChannelCert_dom hchk
  have hEnv := twoPointValid_envelopePhi (abs_le.mpr ⟨by linarith, hr1'⟩) hp hs
  obtain ⟨_, hr1, hb0, _, _, hU⟩ := checkChannel_oneFunc_U_le hEnv hchk
  have hmu : evalQVal (channelMuHi .chU bLo bHi) = (1 - evalQVal bLo) / 2 := by
    have hbl_pos := qValid_pos hbLoV
    unfold channelMuHi evalQVal
    simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hbl_pos.ne']
  rw [hmu] at hU
  exact (lorenz_channel_u hr'0 hrr hr1 hEnv hcd_abs hd0 hc_bal hb0 hB_lo (evalQVal tau)).trans hU

/-- **Interior `v`-Channel Soundness from Multi-Atom 4D SOS Envelope:** -/
theorem lorenz_channel_v_of_SOS {ι : Type*} [Fintype ι] [DecidableEq ι]
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {rAnc bLo bHi tau uBound : QVal} {u : U1DEnvCert}
    (hp : ∀ c ∈ polyCerts, checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal rAnc)
    (hs : ∀ c ∈ sqrtCerts, checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal rAnc)
    (hchk : checkChannelCert polyCerts sqrtCerts rAnc bLo bHi tau uBound (.oneFunc .chV u) = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ evalQVal rAnc)
    {c d : (ι → Bool) → ℝ} (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : QStab.E c = 0) (hB_hi : QStab.E d ≤ evalQVal bHi) :
    QStab.E (fun z => (max ((1 + QStab.T r' d z + QStab.T r' c z) / 2 - evalQVal tau) 0 +
                       max ((1 + QStab.T r' d z - QStab.T r' c z) / 2 - evalQVal tau) 0) / 2) ≤
      evalQVal uBound := by
  obtain ⟨hr0, hr1', _, hbHiV⟩ := checkChannelCert_dom hchk
  have hEnv := twoPointValid_envelopePhi (abs_le.mpr ⟨by linarith, hr1'⟩) hp hs
  obtain ⟨_, hr1, _, _, hb1, hU⟩ := checkChannel_oneFunc_U_le hEnv hchk
  have hmu : evalQVal (channelMuHi .chV bLo bHi) = (1 + evalQVal bHi) / 2 := by
    have hbh_pos := qValid_pos hbHiV
    unfold channelMuHi evalQVal
    simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hbh_pos.ne']
  rw [hmu] at hU
  exact (lorenz_channel_v hr'0 hrr hr1 hEnv hcd_abs hd0 hc_bal hB_hi hb1 (evalQVal tau)).trans hU

/-- **Interior Quarter-Weighted 4-Hinge `f`-Channel Soundness from Multi-Atom 4D SOS Envelope:**
Connects `checkChannelCert ... (.fChan fc) = true` directly to `YuQ9.Ell.lorenz_f_channel_four_hinge`. -/
theorem lorenz_channel_f_of_SOS {ι : Type*} [Fintype ι] [DecidableEq ι]
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {rAnc bLo bHi tau uBound : QVal} {fc : FChannelCert}
    (hp : ∀ c ∈ polyCerts, checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal rAnc)
    (hs : ∀ c ∈ sqrtCerts, checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal rAnc)
    (hchk : checkChannelCert polyCerts sqrtCerts rAnc bLo bHi tau uBound (.fChan fc) = true)
    (hbl_lt : evalQVal bLo < evalQVal bHi)
    {r' r_box : ℝ} (hr'0 : 0 ≤ r') (hr'box : r' ≤ r_box) (hboxr : r_box ≤ evalQVal rAnc)
    {c d : (ι → Bool) → ℝ} (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : QStab.E c = 0)
    (hB_mem : QStab.E d ∈ Icc (evalQVal bLo) (evalQVal bHi)) :
    let f1 : (ι → Bool) → ℝ := fun z => (1 + QStab.T r' c z + r_box * QStab.T r' d z) / 2
    let f2 : (ι → Bool) → ℝ := fun z => (1 + QStab.T r' c z - r_box * QStab.T r' d z) / 2
    QStab.E (fun z => (max (f1 z - evalQVal tau) 0 + max (1 - f1 z - evalQVal tau) 0 +
                       max (f2 z - evalQVal tau) 0 + max (1 - f2 z - evalQVal tau) 0) / 4) ≤
      evalQVal uBound := by
  unfold checkChannelCert at hchk
  dsimp only at hchk
  split_ifs at hchk with hdom
  have hdom' : PolySOSEval.band (qNonneg rAnc)
      (PolySOSEval.band (qLe rAnc ⟨1, 1⟩)
        (PolySOSEval.band (qNonneg bLo)
          (PolySOSEval.band (qLe bLo bHi)
            (PolySOSEval.band (qLe bHi ⟨1, 1⟩)
              (PolySOSEval.band (qValid tau) (qValid uBound)))))) = true := by
    cases h0 : PolySOSEval.band (qNonneg rAnc) _ <;> simp_all
  obtain ⟨hr0, hdom'⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨hr1, hdom'⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨hb0, hdom'⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨_, hdom'⟩ := (band_eq_true_iff _ _).mp hdom'
  obtain ⟨hb1, _⟩ := (band_eq_true_iff _ _).mp hdom'
  have h1 : evalQVal ⟨1, 1⟩ = 1 := by simp [evalQVal]
  have hr0' : 0 ≤ evalQVal rAnc := (qNonneg_sound hr0).2
  have hr1' : evalQVal rAnc ≤ 1 := by simpa [h1] using (qLe_sound hr1).2.2
  have hb0' : 0 ≤ evalQVal bLo := (qNonneg_sound hb0).2
  have hb1' : evalQVal bHi ≤ 1 := by simpa [h1] using (qLe_sound hb1).2.2
  have hEnv := twoPointValid_envelopePhi (abs_le.mpr ⟨by linarith, hr1'⟩) hp hs
  have hf := lorenz_f_channel_four_hinge hr'0 hr'box hboxr hr1' hEnv hcd_abs hd0 hc_bal (evalQVal tau)
  have hbd := fChannel_bound_of_checkFChannelCert hr0' hr1' (by linarith) hb1' hEnv hchk hbl_lt
    (QStab.E d) hB_mem
  exact hf.trans hbd

end YuQ9.Ell


