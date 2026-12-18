-- Prove2me | Definitions.hex_85.hex_88.Def_OAIQ852BL004
-- name    : OAIQ852BL004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T01:38:56.788756+00:00
-- url     : https://prove2.me/theorems/85883293-4b80-5e97-8bc2-72d7f3fe32e6
-- title:
--   Definitions bundle OAIQ852BL004 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 586 declarations of OpenAI's Lean: 399 definitions, 25 inductive types or structures, 17 instances and 145 theorems. The definitions and types are `OAI.Combinatorics.WeakComposition.fee`, `OAI.NumberTheory.Beal.Angle.sin`, `OAI.NumberTheory.Beal.Calibration.Taper.quad`, `OAI.NumberTheory.Beal.Cyclic.Bridge.Orbit.k`, `OAI.NumberTheory.Beal.Cyclic.Bridge.Orbit.u`, `OAI.NumberTheory.Beal.Cyclic.Bridge.gram`, `OAI.NumberTheory.Beal.Cyclic.Bridge.lift`, `OAI.NumberTheory.Beal.Cyclic.Bridge.orbit`, `OAI.NumberTheory.Beal.Cyclic.Bridge.outer`, `OAI.NumberTheory.Beal.Cyclic.Bridge.scale`, `OAI.NumberTheory.Beal.Cyclic.Fiber.ν`, `OAI.NumberTheory.Beal.Degree.Spread`, `OAI.NumberTheory.Beal.Degree.defect`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_109`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_112`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_117`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_120`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_122`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_147`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_166`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_2`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_24`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_27`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_401`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_45`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_6`, `OAI.NumberTheory.Beal.Edwards.ec21138_6589_1_84`, `OAI.NumberTheory.Beal.Edwards.ec21138_6666_1_59`, `OAI.NumberTheory.Beal.Edwards.ec21138_6666_1_9`, `OAI.NumberTheory.Beal.Edwards.ec21138_6743_1_14`, `OAI.NumberTheory.Beal.Edwards.ec21138_6743_1_77`, `OAI.NumberTheory.Beal.Edwards.ec21138_7043_1_14`, `OAI.NumberTheory.Beal.Edwards.ec21138_7043_1_17`, `OAI.NumberTheory.Beal.Edwards.ec21138_7043_1_19`, `OAI.NumberTheory.Beal.Edwards.ec21138_7043_1_20`, `OAI.NumberTheory.Beal.Edwards.ec21138_7043_1_26`, `OAI.NumberTheory.Beal.Edwards.ec21138_7043_1_30`, `OAI.NumberTheory.Beal.Edwards.ec21138_7043_1_40`, `OAI.NumberTheory.Beal.Edwards.ec21138_7043_1_42`, `OAI.NumberTheory.Beal.Edwards.ec21138_7043_1_48` and 384 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: `Beal_Angle_Small`, `Beal_Bose_Regular`, `Beal_Bose_Slot`, `Beal_Calibration_TaperRamp`, `Beal_Cyclic_BridgeCyclicFrame`, `Beal_Cyclic_BridgeFrame`, `Beal_Cyclic_Rational`, `Beal_Degree_Interpolation`, `Beal_Degree_Multinomial`, `Beal_Edwards_Klein`, `Beal_Eisenstein_Descent334`, `Beal_Gauss_Extend`, `Beal_Klein_GeometryChart`, `Beal_Klein_GeometryLocalBound`, `Beal_Klein_PhysicalBounds`, `Beal_Klein_PhysicalCovariance`, `Beal_Klein_PhysicalFrames`, `Beal_Klein_PhysicalPackPositive`, `Beal_Mean_Refine`, `Beal_NeutralSubstitution_Periods`, `Beal_NeutralSubstitution_Tile`, `Beal_Pair_Divisibility`, `Beal_Pair_FifthSplit`, `Beal_PrimeEstimate_Inversion`, `Beal_QuarticCube_Descent`, `Beal_QuarticCube_Progression`, `Beal_SectorTap_SweepPrice`, `Beal_Segre_Content`, `Beal_Tactic_PackedRingCore`, `Beal_Width_Shape`, `Beal_Width_Sphere`, `Transcendence_Arith_Galois`, `Transcendence_Arith_Geometry_Transference`, `Transcendence_Basic`, `Transcendence_Schanuel_TensorHeight_Powers`, `Transcendence_Shared_Compound`, `Transcendence_Tensor_Diagonal_DSLGrid`, `Transcendence_Tensor_Diagonal_DSLRealize`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_Jobs`, `Transcendence_Tensor_Diagonal_PatchCut`, `Transcendence_Tensor_Diagonal_PatchInitial`, `Transcendence_Tensor_Diagonal_PatchPolygon`, `Transcendence_Tensor_Diagonal_PatchStraighten`, `Transcendence_Tensor_Diagonal_PatchUncross`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SoupFast`, `Transcendence_Tensor_Dual_Separation`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_Grid`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Table`, `Transcendence_Tensor_Robust_TablePush`, `Transcendence_Tensor_Tropical_Crossing`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Separation`, `Transcendence_Tensor_Tropical_Simulation`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_Realize`, `WeakComposition`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ852BL008` and `OAIQ852BL009`; the statements `OAI_NumberTheory_Beal_Calibration_Taper_Aux_radical`, `OAI_NumberTheory_Beal_Cyclic_degreeSix_of_global`, `OAI_NumberTheory_Beal_Cyclic_rationalBounds`, `OAI_NumberTheory_Beal_Degree_segreTheory`, `OAI_NumberTheory_Beal_Jets_jets`, `OAI_NumberTheory_Beal_NeutralSubstitution_tapped_conj`, `OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_decouple`, `OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_left`, `OAI_NumberTheory_Beal_ProbeCalculus_World_HasTapMod_sub`, `OAI_NumberTheory_Beal_ProbeCalculus_World_sees_left`, `OAI_NumberTheory_Beal_ProbeCalculus_World_sees_right`, `OAI_NumberTheory_Beal_ScaledModel_RealizesProfile_congr`, `OAI_NumberTheory_Beal_ScaledModel_RealizesProfile_sub`, `OAI_NumberTheory_Beal_ScaledModel_RealizesProfile_up_of_exact`, `OAI_NumberTheory_Beal_WindowPrice_Tap_sees_read` and `OAI_NumberTheory_Beal_profiles`; the proofs of `OAI_NumberTheory_Beal_Calibration_State_Regular_q_pos`, `OAI_NumberTheory_Beal_Calibration_State_Regular_top_pos`, `OAI_NumberTheory_Beal_Calibration_Taper_Aux_radical`, `OAI_NumberTheory_Beal_Cyclic_degreeSix_of_global`, `OAI_NumberTheory_Beal_Cyclic_rationalBounds`, `OAI_NumberTheory_Beal_NeutralSubstitution_tapped_conj`, `OAI_NumberTheory_Beal_ProbeCalculus_Read_UB_sup_left`, `OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_decouple`, `OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_left`, `OAI_NumberTheory_Beal_ProbeCalculus_World_HasTapMod_sub`, `OAI_NumberTheory_Beal_ProbeCalculus_World_sees_left`, `OAI_NumberTheory_Beal_ProbeCalculus_World_sees_right`, `OAI_NumberTheory_Beal_Rate_Ladder_Fits_home`, `OAI_NumberTheory_Beal_ScaledModel_RealizesProfile_congr`, `OAI_NumberTheory_Beal_ScaledModel_RealizesProfile_sub`, `OAI_NumberTheory_Beal_ScaledModel_RealizesProfile_up_of_exact`, `OAI_NumberTheory_Beal_WindowPrice_Tap_sees_read`, `OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep_q852` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.exists_soup_q852`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Swap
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
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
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
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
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
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.WithTop

section
-- module Solutions.OAIQ852BL.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- Mathlib d13f23b's `YoungDiagram.card_transpose`. -/
@[simp]
theorem _root_.YoungDiagram.card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  unfold YoungDiagram.card
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    have : c ∈ μ.transpose := hc
    rw [YoungDiagram.mem_transpose] at this
    exact this
  · intro a _ b _ h
    simpa using h
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    show b.swap ∈ μ.transpose
    rw [YoungDiagram.mem_transpose]
    simpa using hb
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
/-- `simp` closes `2 ≤ ∞` in `WithTop ℕ∞` (the smoothness order) in Mathlib d13f23b; ours has the
lemma only for `1` and casts (AffineBernstein, `isSymmSndFDerivAt (by simp)`, 2026-10-26). -/
@[simp]
theorem ofNat_le_infty (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ENat.LEInfty.out
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y

/-- The underlying ⋆-subalgebra of a von Neumann algebra is norm closed, found by instance search in
d13f23b (Kadison similarity, oaiq-075). -/
instance vonNeumannToStarSubalgebraIsClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  have := Set.isClosed_centralizer (Set.centralizer (P.carrier))
  rw [P.centralizer_centralizer'] at this
  exact this
/-- A closed non-unital ⋆-subalgebra of a C⋆-algebra is star ordered (d13f23b's `Subtype.starOrderedRing` is an
instance for every closed non-unital ⋆-subalgebra class; OpenAI's projection corners rely on it, q360). -/
instance nonUnitalStarSubalgebraStarOrderedRing {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] : StarOrderedRing S := by
  refine StarOrderedRing.of_nonneg_iff' (fun {a b} h c => ?_) (fun {s} => ?_)
  · show ((c : A) + (a : A)) ≤ (c : A) + (b : A)
    exact add_le_add le_rfl (show (a : A) ≤ (b : A) from h)
  · constructor
    · intro hs
      have hs' : (0 : A) ≤ (s : A) := hs
      have hmem : CFC.sqrt (s : A) ∈ S := by
        rw [CFC.sqrt_eq_real_sqrt _ hs']
        exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := S) _ s.property
      refine ⟨⟨CFC.sqrt (s : A), hmem⟩, Subtype.ext ?_⟩
      show (s : A) = star (CFC.sqrt (s : A)) * CFC.sqrt (s : A)
      rw [CFC.sqrt_nonneg _ |>.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hs']
    · rintro ⟨t, rfl⟩
      show (0 : A) ≤ star (t : A) * (t : A)
      exact star_mul_self_nonneg _
/-- A closed commutative ⋆-subalgebra of a C⋆-algebra is a commutative C⋆-algebra, found by instance search
in d13f23b (Kadison similarity, oaiq-075). A def, made a local instance by the port only in modules naming
`CommCStarAlgebra` or `IsMulCommutative` (`oaiport.comm_cstar_line`): as a global instance it made `whnf` time out in
FactorGeneration modules with their own `CStarAlgebra` instances on a subalgebra (oaiq-122). -/
@[reducible]
noncomputable def starSubalgebraCommCStarAlgebra {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] [IsMulCommutative A] : CommCStarAlgebra A :=
  { StarSubalgebra.cstarAlgebra A with
    mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
section OAIVecLookup
variable {α : Type _}
@[simp] theorem vecCons3_one (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] theorem vecCons3_two (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
@[simp] theorem vecCons4_one (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
@[simp] theorem vecCons4_two (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
@[simp] theorem vecCons4_three (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
end OAIVecLookup
section OAIVecTail
variable {α : Type _}
@[simp] theorem vecConsTail1_1 (x : α) (f : Fin 1 → α) : (Matrix.vecCons x f : Fin 2 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_1 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_2 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_1 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail3_2 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_3 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_1 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail4_2 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail4_3 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_4 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 4 = f 3 := rfl
end OAIVecTail
@[simp] theorem fin3_mk_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
@[simp] theorem fin3_mk_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
@[simp] theorem fin3_mk_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[simp] theorem fin4_mk_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] theorem fin4_mk_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] theorem fin4_mk_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] theorem fin4_mk_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
@[simp] theorem fin5_mk_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
@[simp] theorem fin5_mk_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
@[simp] theorem fin5_mk_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
@[simp] theorem fin5_mk_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
@[simp] theorem fin5_mk_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_2_1 : ((2 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_1 : ((0 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_2 : ((0 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_0_3 : ((0 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_1_0 : ((1 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_1_2 : ((1 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_1_3 : ((1 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_2_0 : ((2 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_2_1 : ((2 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_2_3 : ((2 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_3_0 : ((3 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_3_1 : ((3 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_3_2 : ((3 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_1 : ((0 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_0_2 : ((0 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_3 : ((0 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_0_4 : ((0 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_1_0 : ((1 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_1_2 : ((1 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_1_3 : ((1 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_1_4 : ((1 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_2_0 : ((2 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_2_1 : ((2 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_2_3 : ((2 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_2_4 : ((2 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_3_0 : ((3 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_3_1 : ((3 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_3_2 : ((3 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_3_4 : ((3 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_4_0 : ((4 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_4_1 : ((4 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_4_2 : ((4 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_4_3 : ((4 : Fin 5) = 3) ↔ False := by decide
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Layout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layouts for finite tensors

Our tensors are arrays `X → K` where `X` is typically built from products,
dependent function types, etc. The layout describes how to interpret `X` as
a product over sites, while retaining convenient indices.

For example the same matrix `T : A × B → K` can live at sites `s,t` with
layout `(Layout.atom s A).prod (Layout.atom t B)`, including when the
sites coincide. `L.rel s x y` says `x,y` agree at site `s`; these tests are
usually easy by simp. Thus we can move, regroup, tensor, etc., without
depending on heterogeneous equalities.

For nonempty `X` the conditions mean `X` is exactly a product over sites:
the map into the product of the site quotients is bijective. We permit empty
tensor formats even on the empty site set (where this description need not
hold). We permit infinite site sets; a finite tensor format then has finite
layout support.

This file gives the definitions including restrictions and some basic API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z I K : Type}

/-! ## Tensor products -/

/-! ## Shared labels -/

open Classical

def triple (X K : Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Angle_Small
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Making small equal-mass sectors

Continuation of `OAI.NumberTheory.Beal.Angle`. Establish the equalities by solving for
the three endpoint pairs separately by continuity. Keep all three near 0.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Angle

def sin (u : ℝ) := u / Real.sqrt (1+u^2)

end OAI.NumberTheory.Beal.Angle
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Regular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Set Filter Real
open scoped Topology

variable {F G : ℝ → ℝ} {x : ℝ}

def q (x : ℝ) := exp (-x⁻¹)
def d (x : ℝ) := - log (1 - q x) + q x / (x * (1 - q x))

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Flat_Profile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor-price profiles

We need the full family of ordinary flat prices for transfer in
EP (e and π). As an intermediate object, we use profiles that
needn't pay full price for wires. They transparently allow compactness
arguments.

Here we prove scaling and spectral-type addition laws: on any fixed
finite set `s` of sites, there is a sharp overhead per summation bit;
and if positive we get exact direct sum additivity in an appropriate
normalization. As in `Price/Sums` we expand a powered sum and group
by word type, relying on the weak sum hypothesis only once, to combine
type classes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

namespace Profile

variable {X Y : Type}
  [Finite X]
  [Nonempty X]
  [Finite Y]
  [Nonempty Y]
  {T : X → ℂ}
  {U : Y → ℂ}

/-! ### Selector scaling -/

/-! ### Sharp sum bounds -/

variable {I : Type} [Fintype I] {n : ℕ}

lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : ℝ) :
    (x ^ p) ^ n = (x ^ n) ^ p := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]

/-! ### Direct sum -/

end Profile

/-! ### Dropping labels -/

namespace Profile

/-! ### TP upper bound -/

variable {v}
  {X : Type}
  [Finite X]
  [Nonempty X]
  {T : X → ℂ}
  {p : ℝ}

lemma le_exp_of_forall {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ 2 ^ (p+ε)) : x ≤ 2 ^ p := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans (by positivity)
  simp only [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx] at h ⊢
  exact le_of_forall_pos_le_add h

/-! ### FlatTest : exactly the tight profiles -/

end Profile

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Slot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Real Topology

variable {h s : ℝ}
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)

section Bit

variable {m : ℕ} [NeZero m]

def bit (z : Fin m) : Bool := decide (z = 0)

def fee_p1 (m : ℕ) (b : Bool) : ℝ :=
  if b then log m else 1 / ((m : ℝ) - 1)

open Finset

end Bit

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TaperRamp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

variable {q : ℕ}

variable {H : ℝ}

variable {i j k : Fin q}

def quad (H M z : ℝ) : ℝ :=
  z * (H-z) / 2 + max (M-z) 0 ^ 2

end OAI.NumberTheory.Beal.Calibration.Taper
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_BridgeFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open NumberField
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

variable {s}

variable {ι : Type} [Fintype ι]

def lift (x : Fin 2 → 𝓞 K) : Fin 2 → K :=
  fun i ↦ x i

def orbit (v : ι → Fin 2 → 𝓞 K) (i : ι) : Prop :=
  ∀ τ : Gal(K/ℚ), ∃ j, ∀ k, (v j k : K) = τ (v i k)

def outer (σ : K →+* ℂ) (y : Fin 2 → K) (r t : Fin 2) : ℂ :=
  conj (σ (y r)) * σ (y t)

def gram (σ : K →+* ℂ) (v : ι → Fin 2 → 𝓞 K) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + Matrix.of (fun r t ↦ ∑ j, outer σ (lift (v j)) r t)

def scale (L : ℝ) (n : ℕ) := L⁻¹ * ((n:ℝ)^2)⁻¹

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_BridgeCyclicFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open NumberField
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

namespace Orbit

variable {w : K}
  {Z : Finset K}

def k (z : ℂ) : ℂ := (1 + (‖z‖:ℂ)^2)⁻¹

def u (w : ℂ) : Fin 2 → ℂ := ![1, w]

end Orbit

end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Rational
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

namespace Fiber

variable {T U V m u v : ℕ}
  {r j : ℝ}

def ν (p : Nat.Primes) (U : ℕ) : ℝ := U.factorization p.val

end Fiber

end OAI.NumberTheory.Beal.Cyclic
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Interpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real Finset
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {S : Subring K}

def Spread (v : AbsoluteValue K ℝ) (q : ℝ) (s : Finset K) : Prop :=
  ∀ x ∈ s, q ≤ ∏ y ∈ s.erase x, v (x-y)

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Multinomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real

variable {p : ℕ}

def defect (p m : ℕ) : ℝ := (m:ℝ) / (p-1) - padicValNat p m.factorial

open Finset

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Tactic_PackedRingCore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed polynomial identity check: soundness

Our packed-ring tactic verifies a commutative-ring identity by Kronecker substitution.
We reduce it to a single kernel integer equality test: substitute widely-separated
powers into LHS - RHS. To pack more tightly for (multi)homogeneous inputs the checker
accepts linear relations on exponents; it verifies them by weighted degree bounds.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Tactic.PackedRing
variable {n : ℕ}

open MvPolynomial

def Dominated (p : MvPolynomial (Fin n) ℤ) (q : MvPolynomial (Fin n) ℕ) : Prop :=
  ∀ d, (p.coeff d).natAbs ≤ q.coeff d

/-- Exponent dot a weight-vector, used over ℤ for width metadata
and over ℕ for the packing map. -/
def linear {R : Type*} [CommSemiring R] (w : Fin n → R) (d : Fin n →₀ ℕ) : R :=
  ∑ i, w i * (d i : R)

def Below (w : Fin n → ℤ) (p : MvPolynomial (Fin n) ℤ)
    (b : WithBot ℤ) : Prop := ∀ d ∈ p.support, ↑(linear w d) ≤ b

end OAI.NumberTheory.Beal.Tactic.PackedRing
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Klein
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Icosahedral identities

See Form for context/credits. We use the classical icosahedral binary forms
(Klein), here scaled to allow easy calculations over the reals. We include
explicit polar and transformation formulas.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards
noncomputable section

/-! ## Polar coefficients of the degree-twelve Klein form

In `Z (u P + v Q)` the coefficient of `u^(12-i) v^i` is the polar
coefficient times `choose(12,i)`, divided by seven when `i = 6`.
This is the basis of `Form`. Swapping `P` and `Q` gives the opposite slot.
-/

@[reducible] noncomputable def ec21138_6589_1_2 :
    Real → List.{0} Real → List.{0} Real :=
  fun (a : Real) ↦ @List.cons.{0} Real a

@[reducible] noncomputable def ec21138_6589_1_6 :
    List.{0} Int → Option.{0} (List.{0} Int) :=
  @Option.some.{0} (List.{0} Int)

@[reducible] noncomputable def ec21138_6589_1_24 :
    Option.{0} (List.{0} Int) → List.{0} (Option.{0} (List.{0} Int)) → List.{0} (Option.{0} (List.{0} Int)) :=
  @List.cons.{0} (Option.{0} (List.{0} Int))

@[reducible] noncomputable def ec21138_6589_1_27 :
    List.{0} (Option.{0} (List.{0} Int)) :=
  @List.nil.{0} (Option.{0} (List.{0} Int))

@[reducible] noncomputable def ec21138_6589_1_45 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))

@[reducible] noncomputable def ec21138_6589_1_84 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))

@[reducible] noncomputable def ec21138_6589_1_109 :
    List.{0} (Option.{0} (List.{0} Int)) → List.{0} (Option.{0} (List.{0} Int)) :=
  ec21138_6589_1_24 (@Option.none.{0} (List.{0} Int))

@[reducible] noncomputable def ec21138_6589_1_112 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec21138_6589_1_45

@[reducible] noncomputable def ec21138_6589_1_117 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec21138_6589_1_84

@[reducible] noncomputable def ec21138_6589_1_120 :
    List.{0} Int :=
  ec21138_6589_1_117 (@List.nil.{0} Int)

@[reducible] noncomputable def ec21138_6589_1_122 :
    List.{0} Int :=
  ec21138_6589_1_112 (@List.nil.{0} Int)

@[reducible] noncomputable def ec21138_6589_1_147 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int (@Neg.neg.{0} Int Int.instNegInt ec21138_6589_1_84)

@[reducible] noncomputable def ec21138_6589_1_166 :
    List.{0} Int :=
  ec21138_6589_1_112 ec21138_6589_1_120

@[reducible] noncomputable def ec21138_6589_1_401 :
    List.{0} Int :=
  ec21138_6589_1_117 (ec21138_6589_1_117 (ec21138_6589_1_117 ec21138_6589_1_122))

@[reducible] noncomputable def ec21138_6666_1_9 :
    Option.{0} (List.{0} Int) → List.{0} (Option.{0} (List.{0} Int)) → List.{0} (Option.{0} (List.{0} Int)) :=
  @List.cons.{0} (Option.{0} (List.{0} Int))

@[reducible] noncomputable def ec21138_6666_1_59 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1)))

@[reducible] noncomputable def ec21138_6743_1_14 :
    Option.{0} (List.{0} Int) → List.{0} (Option.{0} (List.{0} Int)) → List.{0} (Option.{0} (List.{0} Int)) :=
  @List.cons.{0} (Option.{0} (List.{0} Int))

@[reducible] noncomputable def ec21138_6743_1_77 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1)))

@[reducible] noncomputable def ec21138_7043_1_9 :
    List.{0} Int → Option.{0} (List.{0} Int) :=
  @Option.some.{0} (List.{0} Int)

@[reducible] noncomputable def ec21138_7043_1_14 :
    Option.{0} (List.{0} Int) → List.{0} (Option.{0} (List.{0} Int)) → List.{0} (Option.{0} (List.{0} Int)) :=
  @List.cons.{0} (Option.{0} (List.{0} Int))

@[reducible] noncomputable def ec21138_7043_1_17 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))

@[reducible] noncomputable def ec21138_7043_1_19 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec21138_7043_1_20 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec21138_7043_1_26 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))

@[reducible] noncomputable def ec21138_7043_1_30 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec21138_7043_1_40 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))

@[reducible] noncomputable def ec21138_7043_1_42 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec21138_7043_1_48 :
    (x : Nat) → OfNat.{0} (Fin ec21138_7043_1_19) x → Fin ec21138_7043_1_19 :=
  @OfNat.ofNat.{0} (Fin ec21138_7043_1_19)

@[reducible] noncomputable def ec21138_7043_1_49 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec21138_7043_1_17

@[reducible] noncomputable def ec21138_7043_1_51 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec21138_7043_1_52 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec21138_7043_1_40

@[reducible] noncomputable def ec21138_7043_1_54 :
    List.{0} (Option.{0} (List.{0} Int)) → List.{0} (Option.{0} (List.{0} Int)) :=
  ec21138_7043_1_14 (@Option.none.{0} (List.{0} Int))

@[reducible] noncomputable def ec21138_7043_1_56 :
    List.{0} Int :=
  ec21138_7043_1_52 (@List.nil.{0} Int)

@[reducible] noncomputable def ec21138_7043_1_57 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int (@Neg.neg.{0} Int Int.instNegInt ec21138_7043_1_17)

@[reducible] noncomputable def ec21138_7043_1_58 :
    {i : Nat} → OfNat.{0} (Fin ec21138_7043_1_19) i :=
  @Fin.instOfNat ec21138_7043_1_19 (@Nat.instNeZeroSucc ec21138_7043_1_42)

@[reducible] noncomputable def ec21138_7043_1_61 :
    Real → Nat → Real :=
  fun (m : Real) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@NPow.ofPow.{0} Real (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))))) m

@[reducible] noncomputable def ec21138_7043_1g1_8 :
    List.{0} Int → Option.{0} (List.{0} Int) :=
  @Option.some.{0} (List.{0} Int)

@[reducible] noncomputable def ec21138_7043_1g1_10 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec21138_7043_1g1_14 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

@[reducible] noncomputable def ec21138_7043_1g1_15 :
    Option.{0} (List.{0} Int) → List.{0} (Option.{0} (List.{0} Int)) → List.{0} (Option.{0} (List.{0} Int)) :=
  @List.cons.{0} (Option.{0} (List.{0} Int))

@[reducible] noncomputable def ec21138_7043_1g1_28 :
    Pow.{0, 0} Real Nat :=
  @NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)

@[reducible] noncomputable def ec21138_7043_1g1_30 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))

@[reducible] noncomputable def ec21138_7043_1g1_33 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec21138_7043_1g1_36 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))

@[reducible] noncomputable def ec21138_7043_1g1_38 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec21138_7043_1g1_39 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec21138_7043_1g1_43 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))

@[reducible] noncomputable def ec21138_7043_1g1_50 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec21138_7043_1g1_52 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec21138_7043_1g1_54 :
    (x : Nat) → OfNat.{0} (Fin ec21138_7043_1g1_50) x → Fin ec21138_7043_1g1_50 :=
  @OfNat.ofNat.{0} (Fin ec21138_7043_1g1_50)

@[reducible] noncomputable def ec21138_7043_1g1_55 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec21138_7043_1g1_43

@[reducible] noncomputable def ec21138_7043_1g1_57 :
    List.{0} (Option.{0} (List.{0} Int)) → List.{0} (Option.{0} (List.{0} Int)) :=
  ec21138_7043_1g1_15 (@Option.none.{0} (List.{0} Int))

@[reducible] noncomputable def ec21138_7043_1g1_58 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec21138_7043_1g1_30

@[reducible] noncomputable def ec21138_7043_1g1_60 :
    {i : Nat} → OfNat.{0} (Fin ec21138_7043_1g1_50) i :=
  @Fin.instOfNat ec21138_7043_1g1_50 (@Nat.instNeZeroSucc ec21138_7043_1g1_39)

@[reducible] noncomputable def ec21138_7043_1g1_62 :
    Real → Nat → Real :=
  ec21138_7043_1g1_14 (ec21138_7043_1g1_10 (@NPow.toPow.{0} Real (@NPow.ofPow.{0} Real ec21138_7043_1g1_28)))

@[reducible] noncomputable def ec21138_7043_1g1_64 :
    List.{0} Int :=
  ec21138_7043_1g1_55 (ec21138_7043_1g1_55 (@List.nil.{0} Int))

@[reducible] noncomputable def ec21138_7043_1g1_65 :
    Real → Nat → Real :=
  fun (m : Real) ↦ ec21138_7043_1g1_62 m

end
end OAI.NumberTheory.Beal.Edwards
end
end

section
-- module Solutions.OAIQ852BL.Beal_Eisenstein_Descent334
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An elementary descent for the (3,3,4) case

The trick (for `3 ∣ z` in `x^3+y^3=z^4`) is to descend on primitive pairs `X,Y`
whose sum is a square and product has shape `±4^k * 243 * b^8`.

* Orient so `3 ∤ X`. Then `X = 4^j * a^8`, sign fixed by squares mod 3.
* Looking mod 32 forces the sum odd and `8 ∤ X`. Hence `j ≤ 1`.
* Factor `-Y` as `(r+w)(r-w)` where `r^2 = X` and `w^2 = X+Y`.
  Divide both factors by 2 if both even.
  This produces a new primitive pair with square sum and **strictly**
  smaller absolute product of the same shape.
-/

namespace OAI.NumberTheory.Beal.Eisenstein.Descent334

variable {x y c : ℤ}

def Shape (c x : ℤ) : Prop :=
  ∃ k : ℕ, ∃ t : ℤ, Associated x (4^k * (c * t^8))

variable {w : ℤ}

structure Pair (x y : ℤ) : Prop where
  ne : x*y ≠ 0
  cop : IsCoprime (x+y) (x*y)
  shape : Shape 243 (x*y)
  sum_sq : ∃ w : ℤ, x+y = w^2

end OAI.NumberTheory.Beal.Eisenstein.Descent334
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Extend
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology OAI.NumberTheory.Transcendence.Tensor

variable {ν A B : Type} [Field A] [Field B]

open MvPolynomial

abbrev Vars := ℝ × ℕ

def radius : Vars → ℝ := fun j => -j.1

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Chart expansions

Part of the finite exclusion of (3,4,7).

The vector `(1,bz³,z)` and `e = 1+b+b³z⁷` work both in lifting the
putative solution to physical space and in the local arguments for
the canonical lattice `Gamma`.

Our treatment at 7 is uniform with the other primes: rescale here,
over any ring with a cube root P of 7. The rescaled polynomials have
a unit Bézout identity along E = 0.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

variable {R : Type} [CommRing R]

def bezH (P r : R) :=
  444*P^2*r^7 - 79563*P^2*r^4 + 9120*P^2*r - 148606*P*r^5
  + 20942*P*r^2 - 95563*r^6 - 90861*r^3 + 6077
def bezS (P r : R) :=
  124*P^2 + 683*P*r + 444*r^2

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryLocalBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Local bound for physical coordinates

Part of the finite exclusion of (3,4,7).

Let P³ = 7. Integral data (K,h,T) implies integrality of P
times the coordinates. Indeed otherwise taking a rescaled vector
we can assume coordinates integral and primitive, with data
after scaling the vector by 1/P reducing to zero. Thus data
itself reduces to zero, forcing unit coordinates. Normalize the
first to one and use the chart. Then E and both Hbar and Sbar
have to be small; impossible by Bézout.

This works at all valuations: P is a unit or small.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

def root : ℝ := (7:ℝ) ^ ((↑(3:ℕ):ℝ))⁻¹

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalPackPositive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Pack

open Multiset

/-! ### Digit lemmas -/

def digit (B x k : ℕ) := x / B ^ k % B

/-! ### Unsigned polynomials -/

abbrev Mono := Multiset ℕ

def wt (w : ℕ → ℕ) (m : Mono) := (m.map w).sum

/-! ### Packing steps -/

def Agree (k : ℕ) (x y : Mono) : Prop := ∀ i < k, x.count i = y.count i

/-! ### Soundness of the comparison -/

end OAI.NumberTheory.Beal.Klein.Pack
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on physical invariants on the sphere

We check all inequalities in homogeneous form. Using cyclic symmetry
and overall sign change, it's enough to check two simplicial cones.
Subdivide recursively until the polynomial has nonnegative coefficients
in cone coordinates (for the disjunction: at least one of the polynomials).

-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Phys

open Pack

/-! ### Target polynomials with denominators cleared -/

inductive Dir
| kp | kn | hp | hn | tp | tn

-- Check upper bound in given signed direction; check disjunction of lower bounds if none.
abbrev Task := Option Dir

/-! ### Cone certificate -/

inductive Cert
| leaf (d : Dir)
| cycle (c : Cert)
| fork (a b : Cert)

/-! ### Two fundamental cones -/

/-- Small trees (found by nonnegative-coefficient testing with subdivisions
against the longest spherical edge). A, B, C split, respectively, on xy,
zx, yz; B and C include a cyclic reordering before splitting. -/
def trees (t : Task) : Cert × Cert :=
  let A := Cert.fork
  let B := fun x y => Cert.cycle (A x y)
  let C := fun x y => Cert.cycle (B x y)
  let Kp := Cert.leaf .kp
  let Kn := Cert.leaf .kn
  let Hp := Cert.leaf .hp
  let Hn := Cert.leaf .hn
  let Tn := Cert.leaf .tn
  let U := Kp -- label doesn't matter
  match t with
  | some .kp =>
    ((A (B (B (B U U) U) (C U (C U U))) U),
     (A (B U (B (B U U) U)) U))
  | some .kn =>
    (U,
     (A (B (B U (A U (C U U))) U) (B (B (B (B (B U U) U) (C U (C U U))) U) U)))
  | some .hp =>
    (U,
     (A (B (B (B (B U (C U U)) U) (A (B U U) U)) (B U (C (B U U) U))) (B (B U (C (B U U) U)) U)))
  | some .hn =>
    ((A U (C (B U U) U)),
     (A U (B U (B (B U U) U))))
  | some .tp =>
    ((A U (C (B U U) U)),
     (A (B (B (B U U) U) (B U U)) (B (B U U) U)))
  | some .tn =>
    ((A U U),
     (A (B (B U (A U U)) U) (B (B U (C U U)) U)))
  | none =>
    ((A (B Kp (C (B Kp (C (B Kp Tn) Kp)) Kp))
        (C (B (B (B Hn Kp) Hn) (C (B Hn (C Tn Hn)) (C Kp Hn))) Kp)),
     (A (B (B (B Hp Tn) (A Hp (C Tn Kn))) (B Tn (C Hp (C (B Hp Tn) Hp))))
        (B (B (B (B Kn Tn) (C (B Kn (C Tn Kn)) Kn)) (C (B Hp Tn) Hp)) (B Tn Tn))))

end OAI.NumberTheory.Beal.Klein.Phys
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalCovariance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein

open Pack

/-! ### Congruence and dual transformations -/

/-! ### Quartic tensor under basis change -/

/-! ### Specializing to the Klein tensor -/

namespace Phys

@[reducible] noncomputable def ec5179_10969_1_10 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec5179_10969_1_11 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec5179_10969_1_15 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec5179_11427_1_14 :
    Real → Real :=
  @Neg.neg.{0} Real Real.instNeg

@[reducible] noncomputable def ec5179_11427_1_16 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec5179_11427_1_18 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec5179_11427_1_22 :
    Pow.{0, 0} Real Nat :=
  @NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)

@[reducible] noncomputable def ec5179_11427_1_23 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec5179_11427_1_27 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec5179_11427_1_28 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec5179_11427_1_32 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

end Phys
end OAI.NumberTheory.Beal.Klein
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_PhysicalFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frame formulas for the physical model

Polynomial identities by Kronecker packing.

-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Phys

open Pack

@[reducible] noncomputable def ec56534_1331_1_25 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec56534_1331_1_27 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec56534_1331_1_31 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec56534_1331_1_33 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))

@[reducible] noncomputable def ec56534_1331_1_36 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec56534_1331_1_37 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec56534_1469_1_16 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

@[reducible] noncomputable def ec56534_1469_1_17 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec56534_1469_1_22 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec56534_1469_1_23 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec56534_1469_1_24 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

end OAI.NumberTheory.Beal.Klein.Phys
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mean_Refine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Mean
open Filter Topology

section Barrier

variable {I : Type} (U : Ultrafilter I) {X : I → Type}

abbrev Space (B : ∀ i, X i → ℝ) :=
  {x : ∀ i, X i // ∃ c, ∀ᶠ i in U, B i (x i) ≤ c}

end Barrier

end OAI.NumberTheory.Beal.Mean
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Periods
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology

/-- Two phases agree to within `δ`, modulo `L`. -/
def Close (δ L x y : ℝ) : Prop :=
  ∃ n : ℤ, |x - y - n * L| ≤ δ

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Tile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {κ : ℝ}

variable {ι : Type} [Fintype ι]

variable {t : ℝ}
  {n : ℕ}
  [NeZero n]

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_2 :
    LE.{0} Real :=
  @Preorder.toLE.{0} Real Real.instPreorder

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_20 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_27 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @Module.Basis.{0, 0, 0} (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@NumberField.RingOfIntegers.instFreeInt.{0} K ec_h0 ec_h1)) Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @NumberField.RingOfIntegers.basis.{0} K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
theorem ec76338_2286_1_28 :
    ∀ (K : Type) (ec_h0 : Field.{0} K), @NumberField.{0} K ec_h0 → @Module.Free.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @NumberField.RingOfIntegers.instFreeInt.{0} K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_37 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_41 :
    GroupWithZero.{0} Real :=
  @DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_45 :
    Real → Real :=
  @Max.max.{0} Real Real.instMax ec76338_2286_1_37

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_192 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @Module.Basis.{0, 0, 0} (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@NumberField.RingOfIntegers.instFreeInt.{0} K ec_h0 ec_h1)) Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_27 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_213 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @Module.Basis.{0, 0, 0} (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@NumberField.RingOfIntegers.instFreeInt.{0} K ec_h0 ec_h1)) Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_192 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_231 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @Module.Basis.{0, 0, 0} (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@NumberField.RingOfIntegers.instFreeInt.{0} K ec_h0 ec_h1)) Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_213 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_267 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @Module.Basis.{0, 0, 0} (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@NumberField.RingOfIntegers.instFreeInt.{0} K ec_h0 ec_h1)) Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_231 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] in
@[reducible] noncomputable def ec76338_2286_1_282 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @Module.Basis.{0, 0, 0} (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@NumberField.RingOfIntegers.instFreeInt.{0} K ec_h0 ec_h1)) Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_2286_1_267 K ec_h0 ec_h1

variable {X : Type}
  [Finite X]
  [Nonempty X]
  {f : X → 𝓞 K}

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_1 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_5 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_8 :
    @Module.{0, 0} Real Real Real.semiring (@Semiring.toAddCommMonoid.{0} Real Real.semiring) :=
  @Semiring.toModule.{0} Real Real.semiring

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_12 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_13 :
    (K : Type) → Field.{0} K → DivisionRing.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @Field.toDivisionRing.{0} K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_15 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_20 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_26 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_33 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_34 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_38 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_40 :
    (K : Type) → (ec_h0 : Field.{0} K) → CommRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @NumberField.instCommRingRingOfIntegers.{0} K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_43 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_44 :
    {M₃ : Type} → (inst inst_1 : Semiring.{0} Real) → (inst_2 : AddCommMonoid.{0} Real) → (inst_3 : AddCommMonoid.{0} M₃) → (inst_4 : @Module.{0, 0} Real Real inst inst_2) → (inst_5 : @Module.{0, 0} Real M₃ inst_1 inst_3) → {σ : @RingHom.{0, 0} Real Real (@Semiring.toNonAssocSemiring.{0} Real inst) (@Semiring.toNonAssocSemiring.{0} Real inst_1)} → FunLike.{1, 1, 1} (@LinearMap.{0, 0, 0, 0} Real Real inst inst_1 σ Real M₃ inst_2 inst_3 inst_4 inst_5) Real M₃ :=
  @LinearMap.instFunLike.{0, 0, 0, 0} Real Real Real

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_45 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @Module.Basis.{0, 0, 0} (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@NumberField.RingOfIntegers.instFreeInt.{0} K ec_h0 ec_h1)) Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @NumberField.RingOfIntegers.basis.{0} K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_46 :
    ∀ (K : Type) (ec_h0 : Field.{0} K), @NumberField.{0} K ec_h0 → @Module.Free.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) (@AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.instCommRingRingOfIntegers.{0} K ec_h0)))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @NumberField.RingOfIntegers.instFreeInt.{0} K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_48 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_51 :
    HSub.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_52 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec76338_5845_1_15

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_53 :
    ∀ (self : @Subtype.{1} Nat fun (p : Nat) ↦ Nat.Prime p), Nat.Prime (@Subtype.val.{1} Nat (fun (p : Nat) ↦ Nat.Prime p) self) :=
  @Subtype.property.{1} Nat fun (p : Nat) ↦ Nat.Prime p

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_55 :
    Ring.{0} Real :=
  @DivisionRing.toRing.{0} Real (@Field.toDivisionRing.{0} Real Real.instField)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_56 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_57 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec76338_5845_1_38

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_58 :
    DivisionSemiring.{0} Real :=
  @Semifield.toDivisionSemiring.{0} Real ec76338_5845_1_20

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_59 :
    @RingHom.{0, 0} Real Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring) (@Semiring.toNonAssocSemiring.{0} Real Real.semiring) :=
  @RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_60 :
    ∀ {n : Nat}, @Ne.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 0) (@Zero.toOfNat0.{0} Nat ec76338_5845_1_5)) → @NeZero.{0} Nat ec76338_5845_1_5 n :=
  @NeZero.mk.{0} Nat ec76338_5845_1_5

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_61 :
    (@Subtype.{1} Nat fun (p : Nat) ↦ Nat.Prime p) → Nat :=
  @Subtype.val.{1} Nat fun (p : Nat) ↦ Nat.Prime p

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_62 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_65 :
    Real :=
  ec76338_5845_1_12 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_66 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_67 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real ec76338_5845_1_55

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_69 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec76338_5845_1_58

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_72 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K ec_h0))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_73 :
    Real → Real → Real :=
  ec76338_5845_1_43 (@instHMul.{0} Real Real.instMul)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_74 :
    Real → Real → Real :=
  ec76338_5845_1_48 (@instHAdd.{0} Real Real.instAdd)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_75 :
    (K : Type) → (ec_h0 : Field.{0} K) → Ring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @CommRing.toRing.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_5845_1_40 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_78 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec76338_5845_1_69

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_79 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec76338_5845_1_20))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_80 :
    Nat → Real :=
  @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec76338_5845_1_57)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_81 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76338_5845_1_15))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_82 :
    Real :=
  @Int.rawCast.{0} Real ec76338_5845_1_66 (Int.negOfNat (nat_lit 1))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_83 :
    Real :=
  ec76338_5845_1_12 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_84 :
    Real → Real → Real :=
  fun (ε : Real) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ε

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_87 :
    (K : Type) → (ec_h0 : Field.{0} K) → Semiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @CommSemiring.toSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@CommRing.toCommSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_5845_1_40 K ec_h0))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_88 :
    Real → Real → Real :=
  ec76338_5845_1_48 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real Real.instAddMonoid)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_89 :
    Mul.{0} Real :=
  @Distrib.toMul.{0} Real ec76338_5845_1_79

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_90 :
    (K : Type) → (ec_h0 : Field.{0} K) → AddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @Ring.toAddCommGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_5845_1_75 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_91 :
    Real :=
  ec76338_5845_1_12 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec76338_5845_1_1)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_92 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_93 :
    Real :=
  @Nat.rawCast.{0} Real ec76338_5845_1_78 (nat_lit 1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_94 :
    Real :=
  @Nat.rawCast.{0} Real ec76338_5845_1_81 (nat_lit 1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_96 :
    Real :=
  ec76338_5845_1_12 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec76338_5845_1_15)))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_98 :
    Real → Real → Real :=
  ec76338_5845_1_43 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec76338_5845_1_52))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_99 :
    Real → Real → Real :=
  ec76338_5845_1_48 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec76338_5845_1_52))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_102 :
    (K : Type) → (ec_h0 : Field.{0} K) → @Module.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (@AddCommGroup.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_5845_1_90 K ec_h0)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @AddCommGroup.toIntModule.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_5845_1_90 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_109 :
    (K : Type) → (ec_h0 : Field.{0} K) → AddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @Semiring.toAddCommMonoid.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_5845_1_87 K ec_h0)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_110 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec76338_5845_1_15))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_111 :
    Real → Real → Real :=
  ec76338_5845_1_48 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec76338_5845_1_79))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_113 :
    Real → Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec76338_5845_1_20))))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_115 :
    Real → Real → Real :=
  ec76338_5845_1_43 (@instHMul.{0} Real ec76338_5845_1_89)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_118 :
    Real :=
  ec76338_5845_1_26 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real (@inferInstance.{1} (AddMonoidWithOne.{0} Real) (@AddGroupWithOne.toAddMonoidWithOne.{0} Real ec76338_5845_1_67))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_119 :
    Real → Real → Real :=
  ec76338_5845_1_51 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec76338_5845_1_67))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_120 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec76338_5845_1_66))))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_123 :
    Real → Real :=
  ec76338_5845_1_99 ec76338_5845_1_94

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_129 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec76338_5845_1_58))))) ec76338_5845_1_94

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_131 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.RingOfIntegers.{0} K ec_h0 → @NumberField.RingOfIntegers.{0} K ec_h0 → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @HAdd.hAdd.{0, 0, 0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.RingOfIntegers.{0} K ec_h0) (@NumberField.RingOfIntegers.{0} K ec_h0) (@instHAdd.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Distrib.toAdd.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@instDistribOfSemiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_5845_1_87 K ec_h0))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_133 :
    Real → Real :=
  ec76338_5845_1_115 ec76338_5845_1_118

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_134 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_34 (@Module.finrank.{0, 0} Rat K Rat.semiring (@Semiring.toAddCommMonoid.{0} K (ec76338_5845_1_72 K ec_h0)) (@Algebra.toModule.{0, 0} Rat K Rat.commSemiring (ec76338_5845_1_72 K ec_h0) (@DivisionRing.toRatAlgebra.{0} K (ec76338_5845_1_13 K ec_h0) (@NumberField.to_charZero.{0} K ec_h0 ec_h1))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_136 :
    Real → Real :=
  ec76338_5845_1_43 (@instHMul.{0} Real (@inferInstance.{1} (Mul.{0} Real) ec76338_5845_1_89)) ec76338_5845_1_118

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_138 :
    Real → Real → Real :=
  fun (ε : Real) ↦ ec76338_5845_1_98 (ec76338_5845_1_110 ε ec76338_5845_1_92)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_139 :
    Real → Real → Real :=
  fun (t : Real) ↦ ec76338_5845_1_98 (ec76338_5845_1_110 t ec76338_5845_1_92)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_142 :
    Real → Real :=
  fun (ε : Real) ↦ ec76338_5845_1_138 ε ec76338_5845_1_94

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_143 :
    Real → Real :=
  fun (t : Real) ↦ ec76338_5845_1_139 t ec76338_5845_1_94

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_148 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_98 (ec76338_5845_1_110 (ec76338_5845_1_134 K ec_h0 ec_h1) ec76338_5845_1_92)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_149 :
    Real → Real :=
  fun (ε : Real) ↦ ec76338_5845_1_99 (ec76338_5845_1_142 ε) ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_150 :
    Real → Real :=
  fun (t : Real) ↦ ec76338_5845_1_99 (ec76338_5845_1_143 t) ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_151 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_148 K ec_h0 ec_h1 ec76338_5845_1_94

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_153 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_99 (ec76338_5845_1_151 K ec_h0 ec_h1) ec76338_5845_1_96

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
theorem ec76338_5845_1_154 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0), Finite.{1} (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ @Finite.of_fintype.{0} (@Module.Free.ChooseBasisIndex.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1)) (@Module.Free.ChooseBasisIndex.fintype.{0, 0} Int (@NumberField.RingOfIntegers.{0} K ec_h0) Int.instSemiring (ec76338_5845_1_109 K ec_h0) (ec76338_5845_1_102 K ec_h0) (ec76338_5845_1_46 K ec_h0 ec_h1) (@AddMonoid.FG.to_moduleFinite_int.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_5845_1_90 K ec_h0) (@AddMonoid.fg_of_addGroup_fg.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@AddGroupWithOne.toAddGroup.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (@Ring.toAddGroupWithOne.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) (ec76338_5845_1_75 K ec_h0))) (@NumberField.RingOfIntegers.instFG.{0} K ec_h0 ec_h1))))

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_157 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) ↦ ec76338_5845_1_139 t (ec76338_5845_1_151 K ec_h0 ec_h1)

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_169 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_5845_1_72 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_173 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_151 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_175 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_153 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_176 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_148 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_178 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_134 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_182 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) ↦ ec76338_5845_1_157 K ec_h0 ec_h1 t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_192 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_5845_1_169 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_201 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_176 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_202 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_178 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_203 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_173 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_204 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) ↦ ec76338_5845_1_175 K ec_h0 ec_h1

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_206 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (t : Real) ↦ ec76338_5845_1_182 K ec_h0 ec_h1 t

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_447 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_5845_1_72 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_451 :
    (K : Type) → Field.{0} K → Semiring.{0} K :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec76338_5845_1_447 K ec_h0

omit [Field K] [NumberField K] [Fintype ι] [NeZero n] [Finite X] [Nonempty X] in
@[reducible] noncomputable def ec76338_5845_1_455 :
    Nat → Real :=
  fun (x : Nat) ↦ Real.log (ec76338_5845_1_34 x)

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_Divisibility
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local obstruction at other primes

Over `R = ℤ/qℤ`, let `τ^2 = 1-τ` and `r^2 = τ*r-1`. Thus `Φ₅(r)=0`.
Apply `twist`, then take the relative norm to the quadratic algebra
generated by `τ`. This gives the condition

`x² + τ*x*y + y² = (2-τ)^d * (2+τ)^u * a³`.

We apply this with `u=1` and `q=2,9,19`. See `FifthBase.lean` for background.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Pair.Fifth
open QuadraticAlgebra

abbrev Quad (q : ℕ) := QuadraticAlgebra (ZMod q) 1 (-1)

def val {q : ℕ} (d : ℕ) (a c : ZMod q) : Quad q :=
  (2-ω)^d * (2+ω) * (⟨a,c⟩ : Quad q)^3

variable {x y b : ℤ}

/-- Finite check. First match just `(x+y)^2`, then for any survivor
check the product. -/
abbrev Checked (q : ℕ) : Prop :=
  ∀ a c b : ZMod q,
    b^3 = 0 ∨
    (val 0 a c).re + 2*(val 0 a c).im ≠ (b^3)^2 ∨
    ∀ y, (val 0 a c).im ≠ (b^3-y)*y

end OAI.NumberTheory.Beal.Pair.Fifth
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_FifthSplit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local obstruction: split primes

Let `q ≡ 1 mod 15`. In the residue field, we have a choice of
four primitive fifth roots; for each root `r`, the condition `twist`
restricts `x + r*y` by its cubic character computed using
exponent `(q-1)/3`.

One can simultaneously scale `b` by a nonzero scalar and `x, y` by
its cube. Thus, using `sum`, only a one-dimensional search is needed,
over `y` with `b = 0` or `1`. In the applications, there is either no
point (this is for `u = 2`), or `x*y` must vanish (`d = u = 0`), or
`b` must vanish (cases `d+u = 1`).

See `FifthBase.lean` for background and interface.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Pair.Fifth

def target {R : Type*} [CommRing R] (d u : ℕ) (x y b : R) : R :=
  if u = 2 then 1 else if d + u = 0 then x*y else b

def char {q : ℕ} (a : ZMod q) : ZMod q :=
  (a.val ^ ((q-1)/3) : ℕ)

def allResidues (q : ℕ) (f : ZMod q → Bool) : Bool :=
  (List.range (q/32+1)).all fun i =>
    (List.range 32).all fun j => f ((32*i+j : ℕ) : ZMod q)

def wheel : List (ℕ × ℕ) :=
  [(31,2), (61,9), (181,42), (211,55), (241,87), (421,252),
    (571,106), (691,89), (751,80), (1201,105)]

end OAI.NumberTheory.Beal.Pair.Fifth
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Inversion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # smoothed Perron on log scale, via Fourier inversion -/

section
noncomputable section

open MeasureTheory FourierTransform Convolution Complex Filter Set
open scoped Real

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {σ : ℝ}

def weight (f : ℝ → ℝ) (σ : ℝ) : ℝ → ℂ :=
  (Ioi 0).indicator fun x => f x * exp (-(σ : ℂ)*x)

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_QuarticCube_Descent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent for u⁴ − 3v⁴ = w²

Factor u⁴ − w² to get u² = p⁴ + 12q⁴.
Factor u² − p⁴ to get r⁴ − 3s⁴ = p².
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.QuarticCube

def Bad (u : ℤ) : Prop :=
  0 < u ∧ IsCoprime u 3 ∧ ∃ v w : ℤ, 0 < v ∧ IsCoprime u v ∧ u ^ 4 - 3 * v ^ 4 = w ^ 2

end OAI.NumberTheory.Beal.QuarticCube
end

section
-- module Solutions.OAIQ852BL.Beal_QuarticCube_Progression
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A cube progression descent

We use a special case of the classical impossibility of three distinct
cubes in arithmetic progression: take x,y coprime distinct,
x+y ≡ 2 mod 4 and nonzero mod 3. Then if x³+y³ = 2z³, the half sum
t is a cube, and ωx+ω²y = (u+v√−3)³. Hence −t = u(u+3v)(u−3v),
the three factors forming a smaller progression of cubes.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.QuarticCube.AP

open QuadraticAlgebra Eisenstein

def Bad (t : ℤ) : Prop :=
  Odd t ∧ IsCoprime t 3 ∧ ∃ x y z : ℤ, x ≠ y ∧ IsCoprime x y ∧
    x + y = -2 * t ∧ x ^ 3 + y ^ 3 = 2 * z ^ 3

end OAI.NumberTheory.Beal.QuarticCube.AP
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_SweepPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Real
open scoped BigOperators

open Equiv

def charge (s : ℝ) (n : ℤ) : ℝ :=
  s + (intEquivNat n + 1) * exp (-s)

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Content
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Segre

open Submodule

variable {R : Type*} [CommRing R]

noncomputable section
variable {m n : ℕ}

def cont {ι : Type*} (x : ι → R) : Submodule ℤ R :=
  span ℤ (Set.range x)

def conv0 (x : Fin m → R) (y : Fin n → R) (k : ℕ) : R :=
  ∑ i : Fin m, ∑ j : Fin n,
    if (i : ℕ) + (j : ℕ) = k then x i * y j else 0

end
end OAI.NumberTheory.Beal.Segre
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Sphere
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open NumberField Module Matrix Filter MeasureTheory Real
open scoped Topology Pointwise Kronecker

/-! ### Integer vectors counted for a real matrix -/

/-! ### Real domain coordinates on algebraic integers -/

variable (K : Type) [Field K] [NumberField K]
local notation "ΣK" => K →+* ℂ

open scoped ComplexConjugate

def fold (z : ℂ) : ℝ := z.re + z.im

def base : Basis ΣK ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (equivReindex K).symm

def Rmat : Matrix ΣK ΣK ℝ :=
  of fun σ i => fold (σ (base K i))

/-- Turn integer coordinates into a vector of algebraic integers. -/
def pack (n : ℕ) : (Fin n × ΣK → ℤ) ↪ (Fin n → 𝓞 K) where
  toFun a i := (base K).equivFun.symm (fun j => a (i, j))
  inj' _ _ h := funext fun (i,j) =>
    congrFun ((base K).equivFun.symm.injective (congrFun h i)) j

def block (n : ℕ) : Matrix (Fin n × ΣK) (Fin n × ΣK) ℝ :=
  1 ⊗ₖ Rmat K

/-! ### Sharp volume constant -/

def normalizedVol (ε : ℝ) (n : ℕ) : ℝ :=
  (exp (2 * ε - 1) * n) ^ n / n.factorial

/-! ### Conclusion -/

open scoped BigOperators

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Beal_Width_Shape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width

open NumberField Module Real Matrix Filter
open scoped BigOperators

/-! ### Projecting the candidate set -/

section Project
open scoped Classical

section

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]

def miss (p : X → Y) (y : Y) : ℝ := @ite _ (y ∈ Set.range p) (Classical.propDecidable _) 0 1

/-- Centered collision kernel. -/
def ker (x y : Y) : ℝ := (if x = y then (Fintype.card Y : ℝ) else 0) - 1

end

end Project

/-! ### Auxiliary prime -/

/-! ### Candidates -/

/-! ### Shape and existence -/

end OAI.NumberTheory.Beal.Width
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common field -/

namespace OAI.NumberTheory.Transcendence

/-- The algebraic numbers, inside ℂ. Use `↥qbar` or just `qbar` as type. -/
noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

-- Bridge for instance synthesis with the default ℚ-algebra instance (diamond
-- with the IntermediateField instance; defeq at default transparency).
instance instIsAlgClosureRatSubtypeComplexMemIntermediateFieldQbar : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
instance instIsAlgClosedSubtypeComplexMemIntermediateFieldRatQbar : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ

end OAI.NumberTheory.Transcendence
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Galois
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

section Instances

variable {L M : Type*} [Field L] [CharZero L] [Field M] [CharZero M]
  (S T : IntermediateField ℚ L) [NumberField S] [NumberField T]

instance numberField_bot : NumberField (⊥ : IntermediateField ℚ L) :=
  NumberField.of_module_finite ℚ _

instance numberField_sup : NumberField ↥(S ⊔ T) :=
  NumberField.of_module_finite ℚ _

instance numberField_map (i : L →ₐ[ℚ] M) : NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv

end Instances

/-! ### Number fields inside `ℂ` -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Geometry_Transference
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial-loss transference principle, by hyperplane induction

We prove the estimates for Euclidean space and deduce the variant for
a complex matrix via an ellipsoid (image of Euclidean ball). This discharges
the TransferLaws assembly node.

For the Euclidean version we argue by induction on dimension n at scales
h fixed, primal radius n^(3/2)/h, dual radius √n h.

* If the group has a short nonzero vector (length ≤ 2n/h), project
  transversely. Dual tests for the projection are tests for the original;
  rounding along the segment contributes squared error ≤ (n/h)^2.
* If the group doesn't span, pass to a hyperplane after noting the target
  can have at most a small error in the transverse direction by the tests.
* Otherwise it's a lattice and Blichfeldt implies the existence of a short
  **dual** vector w (length ≤ h), made primitive. Translate the target by
  a lattice point to make its pairing with w small; by testing multiples of
  w it's even very small (≤ ‖w‖/h). Now intersect with the kernel of w,
  projecting the target into this hyperplane. A dual test here can be
  interpolated between two lifts differing by w that show up in the original
  test, establishing the induction hypothesis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical


open scoped RealInnerProductSpace

namespace TransferProof
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def Dual (Γ : Submodule ℤ E) (y : E) : Prop :=
  ∀ z ∈ Γ, ∃ n : ℤ, ⟪y, z⟫ = n

open Submodule

def Near (r : ℝ) := ∃ n : ℤ, |r-n| ≤ 1/8
def Hyp (n : ℕ) (h : ℝ) (Γ : Submodule ℤ E) (x : E) :=
  ∀ y, Dual Γ y → ‖y‖^2 ≤ n * h^2 → Near ⟪y, x⟫

def Claim (h : ℝ) (n : ℕ) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F], finrank ℝ F = n →
  ∀ (Λ : Submodule ℤ F) (u : F), Hyp n h Λ u →
  ∃ z ∈ Λ, ‖u-z‖^2 * h^2 ≤ (n:ℝ)^3

open WithLp

open Matrix

end TransferProof

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Schanuel_TensorHeight_Powers
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Span bounds for restrictions of tensor powers
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

def act (d : X × Y → ℤ) (v : X → K) (y : Y) : K :=
  ∑ x, v x * d (x, y)

/-! ### Bonds and their liquidity -/

universe u

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_Compound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

/- Begin excerpt. -/

section

open Set (powersetCard)

variable {m n p R S : Type*} {k l : ℕ}

namespace OAI.NumberTheory.Transcendence

/-- Fixed enumeration, as an equivalence with the subtype. -/
def enumSubEquiv (I : powersetCard m k) : Fin k ≃ (I.val : Finset m) :=
  Fintype.equivOfCardEq (by simp)

/-- Fixed enumeration. -/
def enumSub (I : powersetCard m k) : Fin k ↪ m :=
  (enumSubEquiv I).toEmbedding.trans (Function.Embedding.subtype _)

@[simp]
theorem coe_enumSubEquiv (I : powersetCard m k) (i : Fin k) :
    (enumSubEquiv I i : m) = enumSub I i :=
  rfl

@[to_additive]
theorem prod_enumSub {M : Type*} [CommMonoid M] (I : powersetCard m k) (f : m → M) :
    ∏ i, f (enumSub I i) = ∏ x ∈ I.val, f x := by
  exact ((enumSubEquiv I).prod_comp (fun x => f x.val)).trans (Finset.prod_coe_sort _ _)

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DSLRealize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: exposing bounded local equations

To turn the witness bits into a graph, expose a derivation as a finite
family of (possibly wide) local constraints with unique solution at
each given input.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {w k l m : ℕ}

variable {J : Type}

namespace WirePlan

/-- A constant, an input, or an auxiliary bit. -/
abbrev Ref (I : Type) (k : ℕ) := Bool ⊕ I ⊕ Fin k

def read (u : I → Bool) (t : Fin k → Bool) : Ref I k → Bool :=
  Sum.elim id (Sum.elim u t)

end WirePlan

open WirePlan (Ref read)

/-- Explicit shape of bit constraints, with trace (values of all the
auxiliary bits). -/
structure WirePlan (I J : Type) (w k : ℕ) where
  arg : Fin k → Fin (max 4 w) → Ref I k
  op : Fin k → (Fin (max 4 w) → Bool) → Bool
  out : J → Ref I k
  trace : (I → Bool) → Fin k → Bool
  trace_iff (u : I → Bool) (t : Fin k → Bool) :
    t = trace u ↔ ∀ i, t i = op i (fun j => read u t (arg i j))

namespace WirePlan

def eval (P : WirePlan I J w k) (u : I → Bool) (j : J) : Bool :=
  read u (P.trace u) (P.out j)

def fromIn (k : ℕ) : Bool ⊕ I → Ref I k := Sum.map id Sum.inl

def extend (b : Bool) (u : I → Bool) : Option I → Bool :=
  (·.elim b u)

def shift : Ref (Option I) k → Ref I (k+1)
  | .inl b => .inl b
  | .inr (.inl none) => .inr (.inr 0)
  | .inr (.inl (some i)) => .inr (.inl i)
  | .inr (.inr g) => .inr (.inr g.succ)

end WirePlan

/-! ### Grid constraints

For the Slab construction we turn the finite system of constraints into
a horizontal/vertical word system, still with unique trace. Each row carries
one bit (like the horizontal lines of a crossover grid), and each column,
a word. Consistency tests can happen at every intersection.

Compare `OAI/LinearAlgebra/SpectralBooks/GridPin`, e.g. GridPinTables,
for crossings carrying bits and implementing bipartite constraints/relations
for independent sets. We use the same layout with wider alphabets, and split
off this description layer from geometry.
-/

variable {b n : ℕ}

/-- Horizontal line bits parametrize the witnesses injectively. Vertical
lines carry words so that the intersection conditions suffice to enforce
everything. The weight can be read on any vertical line and the jth label
bit on the jth vertical line. -/
structure RealizationLoom {α : Type} {b : ℕ} (lab : α → Fin b → Bool)
    (wt : α → ℤ) (n m : ℕ) where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin (n+1) → Fin (m+1) → Bool → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Bool
  col : α → Fin (m+1) → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) (col a j)
  onto : ∀ u v, (∀ i j, ok i j (u i) (v j)) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (Fin.castLE le j)) = lab a j

attribute [instance] RealizationLoom.finite

namespace WirePlan

abbrev Slot (w : ℕ) :=
  Option (Fin 2 ⊕ Unit ⊕ Unit ⊕ Fin (max 4 w))
abbrev Word (w : ℕ) := Slot w → Bool

variable (P : WirePlan I (Option (Fin 2 ⊕ Fin b)) w (m+1))

abbrev smallQ (i : Fin 2) : Slot w := some (.inl i)
abbrev bitQ : Slot w := some (.inr (.inl ()))
abbrev rowQ : Slot w := some (.inr (.inr (.inl ())))
abbrev argQ (i : Fin (max 4 w)) : Slot w := some (.inr (.inr (.inr i)))

def query (j : Fin (m+1)) : Slot w → Ref I (m+1)
  | none => P.out none
  | some (.inl i) => P.out (some (.inl i))
  | some (.inr (.inl _)) =>
      if h : j.val < b then P.out (some (.inr ⟨j,h⟩)) else .inl false
  | some (.inr (.inr (.inl _))) => .inr (.inr j)
  | some (.inr (.inr (.inr k))) => P.arg j k

def rows (u : I → Bool) : Ref I (m+1) → Bool := read u (P.trace u)
def cols (u : I → Bool) (j : Fin (m+1)) : Word w :=
  fun s => rows P u (query P j s)

def ok (i : Ref I (m+1)) (j : Fin (m+1)) (h : Bool) (v : Word w) : Prop :=
  (∀ d, i = .inl d → h = d) ∧
  (∀ s, i = query P j s → h = v s) ∧
  v none = true ∧ v rowQ = P.op j (v <| argQ ·)

def score (v : Word w) : ℤ :=
  if v (smallQ 1) then -1 else if v (smallQ 0) then 1 else 0

end WirePlan

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DSLGrid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

namespace LoomGrid

variable {n m b : ℕ}

/-! ### Disk calculation by sweeping rows -/

/-! ### Installing a loom -/

variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)

def name {X : Type} [Finite X] (x : X) : ℕ := Finite.equivFin X x

end LoomGrid

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

section Prefix

variable {n : ℕ}

theorem cycle_induction [NeZero n] {P : Fin n → Prop} (base : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  obtain _|n := n
  · exact Fin.elim0 i
  exact Fin.induction base (fun j => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc) i

theorem potential_exists [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∃ c : Fin n → ℚ, ∀ i, c (i+1) - c i = x i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  let c : Fin (n+1) → ℚ := Fin.induction 0 fun i r => r + x i.castSucc
  have aux (i : Fin n) : c (i.castSucc + 1) - c i.castSucc = x i.castSucc := by
    simp [c, Fin.coeSucc_eq_succ]
  refine ⟨c, Fin.lastCases ?_ aux⟩
  have : ∑ i, (c (i+1) - c i) = ∑ i, x i := by
    rw [Finset.sum_sub_distrib, h]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) c)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc x] at this
  simp only [aux] at this
  exact add_left_cancel this

end Prefix

variable {V : Type}

namespace Net

variable {b : ℕ}

def single {α : Type} (a : α) (i : α) : ℚ :=
  if i = a then 1 else 0

theorem dot_single {α : Type} [Fintype α] (a : α) (w : α → ℚ) :
    ∑ i, w i * single a i = w a := by simp [single]

theorem surj_iff {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (f : U →ₗ[ℚ] W × ℚ) (hi : Injective f) :
    Surjective f ↔ finrank ℚ U = finrank ℚ W + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  exact ⟨fun h => (LinearEquiv.ofBijective f ⟨hi,h⟩).finrank_eq,
   fun h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

structure Runs (D : Type) (M b : ℕ) where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : Injective key
  priority : ∀ d e, mark d ≠ none → mark e = none → key d ≤ key e

namespace Runs

abbrev Label (M b : ℕ) := Fin M × Fin M × Option (Fin b)

variable {D : Type} {M b : ℕ} (r : Runs D M b)

/-- Current label must have matching distance (or be the root);
root-key and end-mark are constant along the run. -/
structure Check (key : Fin M) (mark : Option (Fin b)) (l l' : Label M b) : Prop where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = none ∧ l.2.1.val = l'.2.1.val + 1
  carry : mark = none → l'.1 = l.1 ∧ l'.2.2 = l.2.2

include r in theorem finite : _root_.Finite D := Finite.of_injective _ r.inj

def step (d : D) := if r.mark d = none then r.perm d else d

def orbit (d : D) : Set D := Set.range fun n => r.step^[n] d
theorem orbit_self (d : D) : d ∈ r.orbit d := ⟨0,rfl⟩

theorem best (d : D) :
    ∃ e ∈ r.orbit d, ∀ f ∈ r.orbit d, r.key e ≤ r.key f := by
  have := r.finite
  let := Fintype.ofFinite D
  simpa using Finset.exists_min_image (r.orbit d).toFinset r.key
    ⟨d,Set.mem_toFinset.mpr (r.orbit_self d)⟩

def root (d : D) := (r.best d).choose

theorem mem (d : D) : r.root d ∈ r.orbit d := (r.best d).choose_spec.1

theorem optimal (d e : D) (h : e ∈ r.orbit d) : r.key (r.root d) ≤ r.key e :=
  (r.best d).choose_spec.2 e h

theorem next_le (d : D) : r.key (r.root (r.step d)) ≤ r.key d := by
  have := r.finite
  by_cases hd : r.mark d = none
  swap
  · rw [show r.step d = d by simp [step,hd]]
    exact r.optimal _ _ (r.orbit_self d)
  let S := r.orbit (r.step d)
  by_cases h : ∃ e ∈ S, r.mark e ≠ none
  · obtain ⟨e,hem,he⟩ := h
    exact (r.optimal _ e hem).trans (r.priority e d he hd)
  have closed : Set.MapsTo r.perm S S := by
    intro e he
    have m : r.mark e = none := by_contra fun ne => h ⟨e,he,ne⟩
    rw [show r.perm e = r.step e by simp [step,m]]
    obtain ⟨i,rfl⟩ := he
    exact ⟨i+1, iterate_succ_apply' ..⟩
  let p (e : S) : S := ⟨r.perm e, closed e.property⟩
  have sur : Surjective p := Finite.surjective_of_injective
    fun _ _ eq => Subtype.ext (r.perm.injective (congrArg Subtype.val eq))
  obtain ⟨e,he⟩ := sur ⟨_,r.orbit_self (r.step d)⟩
  have eq : r.perm e = r.step d := congrArg Subtype.val he
  have ed : e.val = d := r.perm.injective (by simpa [step,hd] using eq)
  apply r.optimal
  exact (show d ∈ S from ed ▸ e.property)

theorem root_step (d : D) : r.root (r.step d) = r.root d := by
  apply r.inj
  apply le_antisymm
  · obtain ⟨i,hi⟩ := r.mem d
    cases i with
    | zero =>
      have : d = r.root d := hi
      exact (r.next_le d).trans_eq (congrArg _ this)
    | succ i => exact r.optimal _ _ ⟨i,hi⟩
  · obtain ⟨i,hi⟩ := r.mem (r.step d)
    exact r.optimal _ _ ⟨i+1, hi⟩
theorem root_next (d : D) (hd : r.mark d = none) : r.root (r.perm d) = r.root d := by
  simpa [step,hd] using r.root_step d

theorem root_stop (d : D) (hd : r.mark d ≠ none) : r.root d = d := by
  obtain ⟨i,hi⟩ := r.mem d
  exact hi.symm.trans (iterate_fixed (show r.step d = d by simp [step,hd]) i)

theorem invariant {α : Type} (f : D → α)
    (hf : ∀ d, r.mark d = none → f (r.perm d) = f d) (d : D) :
    f (r.root d) = f d := by
  suffices h : ∀ i, f (r.step^[i] d) = f d by
    obtain ⟨i,hi⟩ := r.mem d
    rw [← hi]; exact h i
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact Eq.trans (show f (r.step _) = f _ by unfold step; split; exact hf _ ‹_›; rfl) ih

theorem root_root (d : D) : r.root (r.root d) = r.root d :=
  r.invariant r.root r.root_next d

theorem reaches (d : D) : ∃ i, r.step^[i] d = r.root d := r.mem d

def distance (d : D) := Nat.find (r.reaches d)

theorem distance_spec (d : D) : r.step^[r.distance d] d = r.root d :=
  Nat.find_spec (r.reaches d)

theorem distance_zero (d : D) (hd : r.root d = d) : r.distance d = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.find_min' (r.reaches d) (by rw [hd]; rfl)

theorem distance_step (d : D) (hd : r.root d ≠ d) :
    r.distance d = r.distance (r.step d) + 1 := by
  apply le_antisymm
  · exact Nat.find_min' (r.reaches d) ((r.distance_spec (r.step d)).trans (r.root_step d))
  · have h := r.distance_spec d
    cases e : r.distance d with
    | zero =>
      rw [e, iterate_zero_apply] at h; exact (hd h.symm).elim
    | succ i =>
      apply Nat.succ_le_succ
      exact Nat.find_min' (r.reaches (r.step d)) (by rw [r.root_step, ← h, e]; rfl)

theorem bounded (d : D) : r.distance d < M := by
  have aux (i : ℕ) : i ≤ r.distance d →
      r.distance (r.step^[i] d) + i = r.distance d := by
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply']
      have := ih (by omega)
      have hn : r.root (r.step^[i] d) ≠ r.step^[i] d :=
        fun he => by have := r.distance_zero _ he; omega
      have := r.distance_step _ hn
      omega
  let f (i : Fin (r.distance d+1)) := r.step^[i.val] d
  have hinj : Injective f := by
    intro i j e
    unfold f at e
    have hi := aux i (by omega)
    have hj := aux j (by omega)
    rw [e] at hi
    exact Fin.ext (by omega)
  rw [Nat.lt_iff_add_one_le]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ (r.inj.comp hinj)

def label (d : D) : Label M b :=
  (r.key (r.root d), ⟨r.distance d,r.bounded d⟩, r.mark (r.root d))
theorem valid (d : D) : Check (r.key d) (r.mark d) (r.label d) (r.label (r.perm d)) := by
  unfold label
  constructor
  · exact r.optimal _ _ (r.orbit_self d)
  · intro e
    have he := r.inj (show r.key (r.root d) = r.key d from e)
    exact ⟨r.distance_zero d he, congrArg _ he⟩
  · intro e
    have he : r.root d ≠ d := fun h => e (congrArg _ h)
    have hm : r.mark d = none := by_contra fun h => he (r.root_stop d h)
    exact ⟨hm, by simpa [step,hm] using r.distance_step d he⟩
  · intro hm; simp [r.root_next d hm]

theorem unique (l : D → Label M b)
    (h : ∀ d, Check (r.key d) (r.mark d) (l d) (l (r.perm d))) :
    l = r.label := by
  let s := r.label
  have hs := r.valid
  have mono (a c : D → Label M b)
      (ha : ∀ d, Check (r.key d) (r.mark d) (a d) (a (r.perm d)))
      (hc : ∀ d, Check (r.key d) (r.mark d) (c d) (c (r.perm d)))
      (d : D) : (c d).1 ≤ (a d).1 := by
    induction d using (measure (fun d => (a d).2.1.val)).wf.induction with
    | h d ih =>
      by_cases e : (a d).1 = r.key d
      · rw [e]; exact (hc d).le
      obtain ⟨m,k⟩ := (ha d).there e
      rw [← ((ha d).carry m).1, ← ((hc d).carry m).1]
      exact ih _ (show (a (r.perm d)).2.1.val < (a d).2.1.val by omega)
  have he (d : D) : (l d).1 = (r.label d).1 :=
    le_antisymm (mono s l hs h d) (mono l s h hs d)
  funext d
  induction d using (measure (fun d => (l d).2.1.val)).wf.induction with
  | h d ih =>
    refine Prod.ext (he d) ?_
    by_cases e : (l d).1 = r.key d
    · obtain ⟨k,f⟩ := (h d).here e
      obtain ⟨k',f'⟩ := (hs d).here (by rwa [← he])
      exact Prod.ext (Fin.ext (k.trans k'.symm)) (f.trans f'.symm)
    · obtain ⟨m,k⟩ := (h d).there e
      have k' := ((hs d).there (by rwa [← he])).2
      have eq := ih (r.perm d) (show (l (r.perm d)).2.1.val < (l d).2.1.val by omega)
      refine Prod.ext (Fin.ext (by rw [k,k',eq])) ?_
      rw [← ((h d).carry m).2, ← ((hs d).carry m).2, eq]

theorem at_root (d : D) : (r.label d).1 = r.key d ↔ r.root d = d :=
  r.inj.eq_iff

variable [NeZero b]

def Ordered : Prop :=
  ∀ d i, r.mark d = some i → (r.label (r.perm d)).2.2 = some (i+1)

theorem Ordered.each {r : Runs D M b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    (i : Fin b) : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let w (i : Fin b) (d : D) : ℕ := if r.mark d = some i then 1 else 0
  have hs (j : Fin b) : (∃! d, r.mark d = some j) ↔ ∑ d, w j d = 1 := by
    simp [w, Finset.card_eq_one, Finset.ext_iff]
    apply exists_congr
    intro d
    change (r.mark d = some j ∧ ∀ d', r.mark d' = some j → d' = d) ↔ _
    exact ⟨fun ⟨hd,hu⟩ d' => ⟨hu d', by rintro rfl; exact hd⟩,
      fun e => ⟨(e d).mpr rfl, fun d' => (e d').mp⟩⟩
  refine cycle_induction (P := fun i => ∃! d, r.mark d = some i) h₀ ?_ i
  intro j hj
  let g d := w (j+1) (r.root d)
  have he (d : D) : w (j+1) d + g (r.perm d) = w j d + g d := by
    cases e : r.mark d with
    | none => simp [g,w,e,r.root_next d e]
    | some k =>
      have next : r.mark (r.root (r.perm d)) = some (k+1) := h d k e
      simp [g,w,e,r.root_stop d (by simp [e]),next,add_comm]
  rw [hs] at hj ⊢
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => he d)
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using sum
end Runs

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

namespace PanelChecker

open scoped Classical
variable {M b : ℕ} {V : Type}

variable [NeZero b]

def root (t : Option (Fin b)) := decide (t = some 0)

section Proof

variable [Fintype V]
  (t : V → Option (Fin b))
  (hr : ∃! v, t v = some 0)

include hr

omit [Fintype V] in
theorem root_unique : ∃! v, (root ∘ t) v = true := by simpa [root] using hr

end Proof

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {V I : Type}

def Skew (x : I → I → ℚ) : Prop := ∀ i j, x j i = -(x i j)
def Balanced (l : I → List I) (x : I → I → ℚ) : Prop :=
  ∀ i, ((l i).map (x i)).sum = 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {I : Type}

def slots (c : I → Fin 3) (i : I) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    slots c i l + if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0

def checks (s : Finset I) (l : I → List I) :
    (I → I → ℚ) →ₗ[ℚ] (↥s → ℚ) where
  toFun x i := ((l i).map (x i)).sum
  map_add' _ _ := funext fun _ => List.sum_map_add
  map_smul' _ _ := funext fun _ => List.sum_map_mul_left ..

open Finset

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_Jobs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grouping multisets into jobs

A job executed in a local state produces rows. The encoding is
injective per job execution; rows are tagged by a key. Thus the
executions of a finite set of jobs at distinct keys can be recovered
from the unordered multiset of rows in the aggregate. We give
decoding and summation lemmas for this situation.

This is used in changing the scale of the cut in the tensor diagonal:
to decompose a Soup (sum over admissible multisets of rows) by a
profile (finite set of jobs) and a product of local state spaces,
while ensuring correctness of multiplicities.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical
open scoped BigOperators

/-! ## Profiles of capsules -/

namespace Recut

/--
A key and its nonempty bounded-length sequence of packets.
In Phase B the profile will be given by capsules, at most one per key.
-/
@[ext] structure Capsule (Key Packet : Type*) (bound : ℕ) where
  key : Key
  index : Fin bound
  packets : Fin (index.val+1) → Packet

namespace Capsule

variable {Key Packet : Type*} {b : ℕ}

abbrev Slots (C : Capsule Key Packet b) := Fin (C.index.val+1)

abbrev length (C : Capsule Key Packet b) := C.index.val+1

abbrev volume (p : Finset (Capsule Key Packet b)) := ∑ j : p, j.val.length

instance instFinite [Finite Key] [Finite Packet] : Finite (Capsule Key Packet b) :=
  Finite.of_injective
    (β := Key × Σ i : Fin b, Fin (i.val+1) → Packet)
    (fun C => (C.key,⟨C.index,C.packets⟩))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)

/--
Encoding into a sparse multiset of rows, as an auxiliary for the
profile cardinality.
-/
def serialize (C : Capsule Key Packet b) : Multiset (Key × Fin b × Packet) :=
  ∑ i : C.Slots, {(C.key,i.castLE C.index.isLt,C.packets i)}

end Capsule

/-! ## Canonical presentation of bounded multisets

A vector of options lets us work with a fixed number of slots; it has
an ordering check. We parameterize by any linear order on symbols
including padding so, e.g., client code can compare encoded symbols.
-/

end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchCut
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed generation on a cut

We use a dissociation argument to produce a small set of
representative inputs generating slices with signed coefficients.
This avoids basis arguments or explicit transition formulas for
interval contractions.

Specifically, consider a cut where the integer target is a sum of
separable pieces of bounded bit length. Slice relations can be tested
componentwise by testing *one* coordinate per piece, giving a
bounded-size summary vector. We take a maximal dissociated subset of
these vectors, working modulo a power of two chosen large enough;
its size is bounded in terms of the number of pieces and the bit
bound.
-/

section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

variable {w s : ℕ}

/-! ## Interval trees of cheap cuts

This is the elementary polygon triangulation idea (see also the
November release's `PlanarPatchTriangulation`); no explicit
triangulation is needed.
-/

def Noncrossing (chord : ℕ → ℕ → Prop) : Prop :=
  ∀ a i b j, a < i → i < b → b < j → chord a b → chord i j → False

/-- The chord (a,b) can coexist with all selected chords. -/
def Allowed (chord : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ i j, chord i j → (¬ (a < i ∧ i < b ∧ b < j)) ∧ (¬ (i < a ∧ a < j ∧ j < b))

variable {chord : ℕ → ℕ → Prop} {a b : ℕ}

/-- Boundary list over [a,b). -/
def interval (s a b : ℕ) : List (Fin s) := ((List.ofFn id).take b).drop a

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchPolygon
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polygon webs

A polygon is a partition function model with local state and strands
between sites (chords carry labels). This is where we will uncross
chords to straighten a patch.

We don't explicitly index local state at every site. Instead our
finite state spaces have a mix operation along every cut, analogous
to how at a cut we splice boundary inputs. Locality of endpoint
readouts, and multiplicativity of the kernel weight, are expressed
entirely via mixing.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

abbrev Slice := ℕ → Bool

structure Space where
  el : Type
  [finite : Fintype el]
  mix : Slice → el → el → el
  mix_mix S x y : mix S (mix S x y) (mix S y x) = x

attribute [instance] Space.finite

def Space.prod (X Y : Space) : Space where
  el := X.el × Y.el
  mix S x y := (X.mix S x.1 y.1, Y.mix S x.2 y.2)
  mix_mix _ _ _ := by simp [Space.mix_mix]

def Space.atom (α : Type) [Fintype α] (i : ℕ) : Space where
  el := α
  mix S x y := if S i then x else y
  mix_mix _ _ _ := by split <;> rfl

def Space.family {V : Type} (pos : V → ℕ) (α : V → Type) [Fintype (∀ v, α v)] : Space where
  el := ∀ v, α v
  mix S x y v := if S (pos v) then x v else y v
  mix_mix _ _ _ := by funext; beta_reduce; split <;> rfl

variable {X Y : Space} {α β : Type}

def Preserves (p : X.el → Y.el) : Prop :=
  ∀ S x y, p (X.mix S x y) = Y.mix S (p x) (p y)

def Local (i : ℕ) (f : X.el → α) : Prop :=
  ∀ S x y, f (X.mix S x y) = if S i then f x else f y

def SeparableAt (S : Slice) (g : X.el → ℤ) : Prop :=
  ∀ x y, g (X.mix S x y) * g (X.mix S y x) = g x * g y

def Separable (g : X.el → ℤ) : Prop := ∀ S, SeparableAt S g

lemma Local.pull {i : ℕ} {f : Y.el → α} (hf : Local i f)
    {p : X.el → Y.el} (hp : Preserves p) :
    Local i (fun x => f (p x)) := fun S x y => by beta_reduce; rw [hp, hf]

/-- Sorted edge. -/
@[ext] structure Edge (N : ℕ) where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N

variable {N : ℕ}

def Edge.code (e : Edge N) : Fin N × Fin N :=
  (⟨_, e.le.trans_lt e.lt⟩, ⟨_,e.lt⟩)

theorem Edge.inj : Function.Injective (@Edge.code N) := by
  intro e f h
  simpa [Edge.code, Edge.ext_iff] using h

instance instFintypeEdge : Fintype (Edge N) := Fintype.ofInjective _ Edge.inj

def Edge.cuts (S : Slice) (e : Edge N) : Bool := S e.src != S e.tgt

variable {e : Edge N}

/-- Incidence weight for load (loops count twice). -/
def inc (i : ℕ) (e : Edge N) : ℕ :=
  (if i = e.src then 1 else 0) + (if i = e.tgt then 1 else 0)

def band (a b : ℕ) : Slice := fun i => decide (a ≤ i ∧ i < b)

/-- Energy per bit on a strand. -/
def potential (e : Edge N) : ℕ :=
  (e.tgt - e.src) * (N - (e.tgt - e.src))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchInitial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initial polygon

A patch gives a polygon, with strands imposing edge matches and
leg signals. Vertex sites may overlap terminal sites; this only helps
locality. We use s ≤ 4K and a polygon of 4K sites.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

variable {N w : ℕ} {X : Space}

def hit (i : ℕ) (p : ℕ) : ℕ := if i = p then 1 else 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchUncross
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uncrossing polygons

Given a polygon that fails fat-noncrossing, we extract the two
fat strands. They are on the diagonals of a square of sites.
Then, for each term of a crossing replacement, we can install
the new strands along sides of the square and update the states
and weight kernel. This gives a new polygon of strictly lower
energy. Load does not increase at any site, though weight and
state bounds might deteriorate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

/-- Four sites in increasing order. -/
structure Quad (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N

variable {N w s k : ℕ}

namespace Quad
variable (q : Quad N)

def e13 : Edge N :=
  ⟨q.a, q.c, (q.ab.trans q.bc).le, q.cd.trans q.bound⟩
def e24 : Edge N :=
  ⟨q.b, q.d, (q.bc.trans q.cd).le, q.bound⟩

def e12 : Edge N :=
  ⟨q.a, q.b, q.ab.le, q.bc.trans (q.cd.trans q.bound)⟩
def e34 : Edge N :=
  ⟨q.c, q.d, q.cd.le, q.bound⟩
def e23 : Edge N :=
  ⟨q.b, q.c, q.bc.le, q.cd.trans q.bound⟩
def e14 : Edge N :=
  ⟨q.a, q.d, (q.ab.trans (q.bc.trans q.cd)).le, q.bound⟩

def cross (f : Edge N → ℕ) := f q.e13 + f q.e24
def horiz (f : Edge N → ℕ) := f q.e12 + f q.e34
def vert (f : Edge N → ℕ) := f q.e23 + f q.e14

end Quad

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PatchStraighten
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straightening

Induct on energy / strand chunk size. Each uncrossing step
calls the crossing rule at a prescribed precision, then applies the
induction at higher precision chosen to absorb both term count and
height. This yields the pre-clipping approximation by narrow pieces,
without exponent bounds.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

/-! ## Precision calculus -/

def Below (k : ℤ) (x : ℝ) := |x| ≤ (2:ℝ)^k
def Above (k : ℤ) (x : ℝ) := ∃ z : ℤ, x = (2:ℝ)^k * z

def Almost (m : ℕ) (x y : ℝ) : Prop :=
  ∃ z, Above m z ∧ Below (-(m:ℤ)) (x-y-z)

open Filter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SoupFast
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit-complexity requirements on a Soup and Phase B specification

These are *local* formats. For example the number of charge coordinates
can be extremely large: we only require that all the *nonzero* charges at
an individual row can be specified together, through a sparse array with
correct sum. We also specify recognizers for the row, key, and coordinate
alphabets. This means the same object can be used:

* by a hypercube Host, where rows are densely packed across processors and
  checking the constraints involves sorting by coordinate;
* to synthesize a planar tensor evaluating a bounded-volume subsum, where
  brute force checks (e.g., visiting a coordinate once for each appearance)
  are also allowed;
* internally, transferring constraints to a new Soup through the recut.

We include the elementary calculus so across these uses the sparsity
and bit costs have the same definitions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

/-- Size of support (for sparse charge vectors). -/
def load {C : Type*} (q : C → ℤ) := Nat.card {a // q a ≠ 0}

/-! ## Emission calculus -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

set_option exponentiation.threshold 6000

abbrev p := (10:ℕ)^1300

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ## Canonical serialization of sparse vectors -/

/-! ## Public summary coordinates -/

/-- Extra public coordinates: cardinality, exponent, negative exponent. -/
abbrev Extra := Option Bool

def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne

/-! ## Encoding budget and profile entropy -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding a compressed job execution by a multiset of rows

At a worker (given by the key and capsule length), we have a kit.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying an individual worker,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of workers, will still have fast
*per-row* descriptions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

namespace Stage

/-! ## Reading fields off terminal records -/

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

def vote (z a : Bool) : ℤ := if z = a then 1 else 0

/-! ## Checking the knitting, on padded colors -/

/-! ## Combining local checks -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Merging parts by heavy arcs

Given a connected partition p (i.e., each part is connected), merge according
to a star forest on the quotient, via an idempotent f on part names. Each
merger must use an arc whose weight (number of parallel edges) is "heavy" for
the source: at least a constant fraction of its load, where

    load = boundary degree + size / Q.

This ensures the loads are controlled (hence sizes are, too). Choose the stars
greedily, in descending load order, each part becoming a center just if no
earlier center has enough parallel edges to it. Then all arcs between distinct
centers are light for *both* endpoints. A layer-cake argument exploits sparsity
of simple minors to bound the total weight of these arcs by a small fraction of
all crossing darts plus error. The incident weight at non-centers is controlled
by progress: charging it to the heavy merging arcs. Thus the cross-edge count
decreases geometrically to a floor.

Here we prove the requisite estimates for one round. To keep everything
integral the `load` definition is scaled by Q throughout.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator

open Finset

variable {V I : Type}

variable [DecidableEq I] [Fintype V]

def vol (p : V → I) (i : I) : ℕ := ∑ v, if p v = i then 1 else 0

variable {n p : V → I}

theorem vol_card (p : V → I) (i) : vol p i = Nat.card {v // p v = i} := by
  simp [vol, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable [Fintype I]

variable {f : I → I} {Q : ℕ}

omit [DecidableEq I] in
theorem layer (m : ℕ) (a : I → ℕ) (ha : ∀ i, a i ≤ m) :
    ∑ i, a i = ∑ t ∈ range m, (univ.filter fun i => t < a i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←card_filter]
  have : (range m).filter (· < a i) = range (a i) := by
    ext
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun e => lt_of_lt_of_le e (ha i))
  rw [this, card_range]

/-! ## Iterating -/

theorem decay (x : ℕ → ℕ) (F b : ℕ)
    (h : ∀ i < 4096 * b, x i + 4096 * x (i+1) ≤ 4096 * x i + F) :
    2^b * (x (4096 * b) - F) ≤ x 0 := by
  let y := fun i => x i - F
  have hy (i) (hi : i < 4096 * b) :
      y i + 4096 * y (i+1) ≤ 4096 * y i := by
    have := h i hi
    dsimp [y]
    omega
  have iter (j i) (hij : j + i ≤ 4096 * b) :
      i * y (j+i) + 4096 * y (j+i) ≤ 4096 * y j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := hy (j+i) (by omega)
      have mono := Nat.mul_le_mul_left i
        (show y (j+i+1) ≤ y (j+i) by omega)
      specialize ih (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      omega
  suffices ∀ b' ≤ b, 2^b' * y (4096*b') ≤ x 0 from this b le_rfl
  intro b' hb'
  induction b' with
  | zero => simp [y]
  | succ b' ih =>
    rw [pow_succ, mul_assoc, Nat.mul_succ]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (ih (by omega))
    have := iter (4096*b') 4096 (by omega)
    omega

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A bounded-arity decision rule

To find a heavy candidate among the neighbors of a block—to decide to
which other block to attach it—we need not record the entire histogram of
neighbor names. Any candidate whose edge weight is more than 1/1024 of
degree appears among just 1024 quantiles. A quantile claim needs just two
additive stats. We'll also count edges to the candidate *that meet the
eligibility condition* (earlier survivor).

The round's decisions are unique by priority-order triangularity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Finset

abbrev Trial := Fin 1024

variable {M : ℕ}

def Hit (fallback : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (below mass : ℕ) : Prop :=
  (d = 0 → x = fallback) ∧
  (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * (below + mass))

section histogram
variable (w : Fin M → ℕ)

def below (x : Fin M) : ℕ := ∑ j, if j < x then w j else 0

theorem below_plus (x : Fin M) :
    below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below, show w x = ∑ j, if j = x then w j else 0 by simp, ←sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> omega

theorem below_lt {x y : Fin M} (h : x < y) : below w x + w x ≤ below w y := by
  rw [below_plus]
  exact sum_le_sum fun j _ => by split_ifs <;> omega

end histogram

def Pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) (x : Fin M) : Prop :=
  ((∀ k, ¬P k) ∧ x = i) ∨
  ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l

theorem pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) :
    ∃! x, Pick i q P x := by
  by_cases h : ∃ k, P k
  · obtain ⟨k, hk, min⟩ := wellFounded_lt.has_min {k | P k} h
    refine ⟨q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp (min l hl)⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
    · exact (no k hk).elim
    · rw [le_antisymm (min' k hk) (not_lt.mp (min l hl))]
  · have := not_exists.mp h
    simp [Pick, this]

/-- Greater load, then lower name first. -/
abbrev Before (i j : Fin M) (h h' : ℕ) := h' < h ∨ (h = h' ∧ i < j)

theorem before_wf (h : Fin M → ℕ) :
    WellFounded (fun i j => Before i j (h i) (h j)) := by
  let r i j := Before i j (h i) (h j)
  have : IsTrans _ r := ⟨by intros; unfold r Before at *; omega⟩
  have : Std.Irrefl r := ⟨by intros; unfold r Before at *; omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Round
open Function Finset

variable {M : ℕ}

/-- Next key, volume, degree and quantiles. -/
abbrev Header (M : ℕ) := Fin M × Fin (M+1) × Fin (4*M+1) × (Trial → Fin M)

def volOf (a : Header M) : ℕ := a.2.1.val
def degOf (a : Header M) : ℕ := a.2.2.1.val
def targetsOf (a : Header M) := a.2.2.2
def loadOf (Q : ℕ) (a : Header M) := Q * degOf a + volOf a

/-- None: degree. Others respectively: strictly below the quantile; equal;
equal and eligible. -/
abbrev DartStat := Option (Trial ⊕ Trial ⊕ Trial)

/-- None: volume. -/
abbrev Stat := Option DartStat

abbrev less (k : Trial) : DartStat := some (.inl k)
abbrev mass (k : Trial) : DartStat := some (.inr (.inl k))
abbrev eligible (k : Trial) : DartStat := some (.inr (.inr k))

def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) :
    DartStat → Prop
  | none => True
  | some (.inl k) => j < targetsOf a k
  | some (.inr (.inl k)) => j = targetsOf a k
  | some (.inr (.inr k)) => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j

def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) : Prop :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  (∀ k, Hit i k (degOf a) (targetsOf a k)
    (z (some (less k))) (z (some (mass k)))) ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 1024 * Q * z (some (eligible k))) a.1

variable {V : Type}
  [Fintype V]
  (p : V → Fin M)
  (Q : ℕ)
  (h : Fin M → Header M)

/-! ## Local certificate -/

variable {G p}

variable {n : V → Fin M}

def expn := 1028 + 30 * 3074

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_SeparatorMeso
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

set_option exponentiation.threshold 6000

namespace Separator.Fast

abbrev base := (10:ℕ)^24

end Separator.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Dual_Separation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The mesh separator

Start in an integral coordinate format with a target `Y` and complex
subspace `S`. If `Y` cannot be approximated by integer points of `S`
divided by `D`, modulo a large `Q`, then a short integral separator
`f` exists. This is inhomogeneous lattice transference. In addition, `f`
vanishes on algebraic-integer points of small house whose conjugates
lie in `S`. Indeed `f` evaluates there to an algebraic integer divisible
by `DQ`, and we control the absolute value in all conjugates.

In the restricted variant, targetting a real point, the Q-obstruction is
only needed *inside* a second subspace T containing S. The short real probe
agrees with an integral probe on T's integral points. To see this one
extends a functional on a saturated sublattice. Vanishing still works:
on each conjugate of the atom, the real probe agrees with the integral one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I : Type} [Fintype I]

omit [Fintype I] in
lemma points_zero (T : Submodule ℂ (I → ℂ)) :
    (fun i => ((0 : I → ℤ) i : ℂ)) ∈ T := by
  simp only [Pi.zero_apply, Int.cast_zero]
  exact T.zero_mem

/-- The mesh lattice. -/
def mesh (S T : Submodule ℂ (I → ℂ)) (D Q : ℤ) : AddSubgroup (I → ℝ) where
  carrier := {x | ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
    ∀ i, x i = (z i : ℝ) / D + Q * d i}
  zero_mem' := ⟨0, 0, points_zero _, points_zero _, by simp⟩
  add_mem' := by
    rintro x y ⟨z, d, hz, hd, hx⟩ ⟨w, c, hw, hc, hy⟩
    refine ⟨z+w, d+c, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Int.cast_add]
      exact S.add_mem hz hw
    · simp only [Pi.add_apply, Int.cast_add]
      exact T.add_mem hd hc
    · intro i
      simp only [Pi.add_apply, Int.cast_add, hx, hy, add_div]
      ring
  neg_mem' := by
    rintro x ⟨z, d, hz, hd, hx⟩
    refine ⟨-z, -d, ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact S.neg_mem hz
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact T.neg_mem hd
    · intro i
      simp only [Pi.neg_apply, Int.cast_neg, hx]
      ring

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Robust_AmplifierSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric amplifier: interface

We will amplify a fixed discount, including its two error exponents,
by packing many small copies of a target in the plane and extracting
macroscopic wires with negligible relative losses.

This file is the exact interface between geometry and the two-error
bookkeeping algebra. The geometry can operate solely with zero-one
relations and diagonal-support conditions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

/-- A zero-one scalar. -/
def ind (P : Prop) : ℂ := if P then 1 else 0

@[simp] theorem ind_true : ind True = 1 := by simp [ind]

@[simp] theorem ind_false : ind False = 0 := by simp [ind]

/-- The weakest confusability relation we'll use: equal or both on the ideal support. On arrays
we'll typically use this *pointwise*. -/
def Confusable (P : X → Prop) (x x' : X) : Prop :=
  x = x' ∨ (P x ∧ P x')

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Robust_Labels
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Books of labels

To build amplifiers we reduce to a convenient normal form of targets.
We want our input to consist purely of a number of triangle labels,
each with an additive alphabet. Wire inputs are handled by repeating
a leg.

We only care about the supports. The key relation is local embedding
bijective on supports, which lets us pull an amplifier back.

Then we do the packing of amplifiers for many labels together,
reducing the problem to a single grid routing statement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {T : X → ℂ}
  {U : Y → ℂ}
  {V : Z → ℂ}

/-! ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation.
-/

abbrev Cell (R : ℕ) := Fin R × Fin R

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Robust_Grid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grid routing: combinatorics

We give an explicit triangular-grid protocol, as our variant
of the lattice packing and unique routing idea for shared labels
(OpenAI, *Robust Euclidean Tensor Costs and Coefficient Lower Bounds
for Arithmetic Circuits*, in particular section “Correlation with
products of shared labels” and subsection “Shared labels with a
divisible error”). Instead of the parity box and boundary flux,
we can extract straight wires directly by pairing with reflected
triangles.
Here it's convenient to use a full parallelogram, with extra
halo triangles on two sides.

In the ideal configuration there is one variable per face (up
triangle or down triangle). The paths are straight lines along
edges. The signal on a path is constrained to be the difference
“up minus down” at each step. This lets the signal travel the
whole path by purely local rules applied separately at vertices,
given access to triangle sharings.

All path signals can be chosen independently, and determine the
face variables uniquely with a pinning. We give a discrete integration
formula. The variables lie in any abelian group.

In the protocol itself the up triangles are *inputs*, so the
three legs can in fact be independent. Thus we keep a separate
variable for the path signal at each vertex. The constraints are
additive, so uniqueness on ideal configurations also gives uniqueness
when the *difference* of two inputs is ideal.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

/-! ## Triangles and sides -/

variable {R : ℕ}

inductive Leg
  | a | b | c

inductive Side
  | h | v | d

/-- Four families of paths. -/
inductive Tag
  | h | v | upper | lower
  deriving DecidableEq

instance instFintypeTag : Fintype Tag where
  elems := {.h, .v, .upper, .lower}
  complete x := by cases x <;> decide

abbrev Point := ℕ × ℕ

/-- We draw the grid with vertex coordinates shifted up by one. -/
def shift (p : Point) : Point := (p.1, p.2 + 1)

/-- Corners of an up triangle: SW, SE, NE. -/
def up (c : Cell R) : Leg → Point
  | .a => (c.1.val, c.2.val + 1)
  | .b => (c.1.val + 1, c.2.val + 1)
  | .c => (c.1.val + 1, c.2.val + 2)

/-- Index of the down triangle meeting a side of an up triangle. -/
def neighbor (c : Cell R) : Side → Cell (R+1)
  | .h => (c.1.castSucc, c.2.castSucc)
  | .v => (c.1.succ, c.2.succ)
  | .d => (c.1.castSucc, c.2.succ)

/-- Only include down triangles incident to an up triangle. -/
abbrev Down (R : ℕ) := { d : Cell (R+1) // ∃ c s, neighbor c s = d }

def opp (c : Cell R) (s : Side) : Down R := ⟨_, c, s, rfl⟩

/-- Corners of a down triangle: SW, NW, NE. -/
def down (d : Down R) : Leg → Point
  | .a => (d.val.1.val, d.val.2.val)
  | .b => (d.val.1.val, d.val.2.val + 1)
  | .c => (d.val.1.val + 1, d.val.2.val + 1)

/-- First and second endpoint (false and true) of a step on the
up triangle and on the down triangle. -/
def Side.pos : Side → Bool → Leg
  | .h => fun b => if b then .b else .a
  | .v => fun b => if b then .c else .b
  | .d => fun b => if b then .c else .a

def Side.neg : Side → Bool → Leg
  | .h => fun b => if b then .c else .b
  | .v => fun b => if b then .b else .a
  | .d => fun b => if b then .c else .a

/-! ## Paths -/

def Tag.side : Tag → Side
  | .h => .h
  | .v => .v
  | .upper | .lower => .d

abbrev Line (R : ℕ) := Fin R × Tag

namespace Line

def side (p : Line R) := p.2.side

/-- The length-zero lower diagonal is included. -/
def len : Line R → ℕ
  | (_, .h) | (_, .v) => R
  | (k, .upper) => R - k.val
  | (k, .lower) => k.val

/-- Coordinate before the shift. -/
def coord : Line R → ℕ → Point
  | (k, .h), n => (n, k.val)
  | (k, .v), n => (k.val + 1, n)
  | (k, .upper), n => (n, k.val + n)
  | (k, .lower), n => (R - k.val + n, n)

def cell : (p : Line R) → Fin p.len → Cell R
  | (k, .h), i => (i, k)
  | (k, .v), i => (k, i)
  | (k, .upper), i =>
      have : i.val < R - k.val := i.isLt
      (⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩)
  | (k, .lower), i =>
      have : i.val < k.val := i.isLt
      (⟨R - k.val + i.val, by omega⟩, ⟨i.val, by omega⟩)

def endpoint {n : ℕ} (i : Fin n) : Bool → Fin (n + 1)
  | false => i.castSucc
  | true => i.succ

/-- Index within a direction. -/
def idx : Line R → ℕ
  | (k, .h) | (k, .v) | (k, .lower) => k.val
  | (k, .upper) => R + k.val

end Line

def intercept (c : Cell R) : Side → ℕ
  | .h => c.2.val
  | .v => c.1.val
  | .d => R + c.2.val - c.1.val

/-! ## Face potentials -/

variable {A : Type}

def origin [NeZero R] : Cell R := (0, 0)

/-! ## Protocol variables -/

abbrev Tri (A : Type) := A × A × A

def Leg.read : Leg → Tri A → A
  | .a => Prod.fst
  | .b => fun t => t.2.1
  | .c => fun t => t.2.2

def diag (x : A) : Tri A := (x, x, x)

def Diagonal (t : Tri A) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2

abbrev Input (R : ℕ) (A : Type) := Cell R → Tri A

abbrev Output (R : ℕ) (A : Type) := Fin R → Tag → A × A

abbrev Aux (R : ℕ) (A : Type) :=
  (Down R → Tri A) × (∀ p : Line R, Fin (p.len + 1) → A)

def Ideal (x : Input R A) : Prop := ∀ c, Diagonal (x c)

def Paired (z : Output R A) : Prop := ∀ k t, (z k t).1 = (z k t).2

variable [AddCommGroup A] [NeZero R]

/-- Matching at a step endpoint. -/
def Match (x : Input R A) (a : Aux R A) (p : Line R) (i : Fin p.len) (b : Bool) :
    Prop :=
  a.2 p (Line.endpoint i b) =
    (p.side.pos b).read (x (p.cell i)) -
      (p.side.neg b).read (a.1 (opp (p.cell i) p.side))

/-- Protocol constraints. -/
def Valid (x : Input R A) (z : Output R A) (a : Aux R A) : Prop :=
  -- local: pinning and matching
  ((x origin).1 = 0 ∧ ∀ p i b, Match x a p i b) ∧
  -- down triangles
  (∀ d, Diagonal (a.1 d)) ∧
  -- connections
  ∀ p : Line R, (z p.1 p.2).1 = a.2 p 0 ∧ (z p.1 p.2).2 = a.2 p (Fin.last _)

end OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Robust_Table
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two-error bookkeeping: tables with split budgets

A table giving an exact tensor expansion carries two filtrations,
on rows and columns respectively:

* The row sums can have a small archimedean norm (we do **not**
  need this entry-by-entry in the row).
* Every entry can have a divisibility guarantee.

In powers we first discard rows of large archimedean exponent (small
in the whole row), then entries of large divisibility exponent. To
make this useful we want all the remaining entries cheap, which is
most cleanly maintained using a price bound affine in the two exponents.

`Table.discount` turns such estimates for a single block into a
`BlockDiscount`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {ι : Type}

/-! ## Divisibility with signed exponents -/

/-- An element of `2 ^ d * ℤ`. -/
def DivBy (z : ℂ) (d : ℤ) : Prop :=
  ∃ c : ℤ, z = (2 : ℂ) ^ d * c

/-! ## Table powers -/

/-- A table of tensors with row exponents (archimedean estimates
for row sums) and column exponents (divisibility in the column). -/
structure Table (I J X : Type) where
  z : I → J → X → ℂ
  a : I → ℝ
  d : J → ℤ

namespace Table

variable {I J X K : Type}

def row (T : Table I J X) [Fintype J] (i : I) (x : X) : ℂ :=
  ∑ j, T.z i j x

def total (T : Table I J X) [Fintype I] [Fintype J] (x : X) : ℂ :=
  ∑ i, T.row i x

def Arch (T : Table I J X) [Fintype J] : Prop :=
  ∀ i x, ‖T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i)

def Divisible (T : Table I J X) : Prop :=
  ∀ i j x, DivBy (T.z i j x) (T.d j)

def power (T : Table I J X) (K : Type) [Fintype K] :
    Table (K → I) (K → J) (K → X) where
  z i j x := ∏ k, T.z (i k) (j k) (x k)
  a i := ∑ k, T.a (i k)
  d j := ∑ k, T.d (j k)

end Table

namespace Table

variable {I J X : Type}

/-- An affine price on a table: base price plus two charges
proportional to exponents. -/
def price (T : Table I J X) (c α β : ℝ) (i : I) (j : J) : ℝ :=
  c + α * T.a i + β * T.d j

end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Robust_TablePush
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushing tables through routing kernels

The delicate point is control of the archimedean error.
Before routing, we ask that each row sum satisfy a stronger,
ℓ¹-like bound. The index can be grouped in fibers of confusable
inputs, with a norm majorant for each fiber; then the ℓ¹ cost is
only charged over fibers. This hypothesis is preserved in powers,
and suffices for a pointwise bound after routing.

We also construct the small input table for the robust price proof
and verify these estimates (except for price, treated separately).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Table

variable {I J X Z : Type}

/-- Stronger archimedean estimate using confusability. -/
def Controlled [Fintype J] (T : Table I J X) (r : X → X → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (code : X → C) (w : I → C → ℝ),
    (∀ x y, code x = code y → r x y) ∧
    (∀ i c, 0 ≤ w i c) ∧
    (∀ i x, ‖T.row i x‖ ≤ w i (code x)) ∧
    ∀ i, ∑ c, w i c ≤ (2 : ℝ) ^ (-T.a i)

section

variable [Fintype X]

/-- Push each tensor through a kernel. -/
def push (T : Table I J X) (ok : X × Z → Prop) : Table I J Z where
  z i j y := ∑ x, T.z i j x * ind (ok (x, y))
  a := T.a
  d := T.d

end

/-! ## The input table

Suppose the zero-one tensor `Y` differs from `Z + D` by ℓ¹ norm
at most `2 ^ (-n)`. We split `Y` using the displayed table:

| row | 0 | 1 | 2 |
|---|---|---|---|
| unmarked | 0 | Z | D |
| marked | Y | -Z | -D |

The marked row sum is very small. For the unmarked row we exploit
that it is very close to the ideal support.
-/

def splitTable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ) :
    Table Bool (Option Bool) X where
  z
    | false, none => 0
    | false, some false => Z
    | false, some true => D
    | true, none => Y
    | true, some false => -Z
    | true, some true => -D
  a
    | false => -2
    | true => n - 2
  d
    | none => 0
    | some false => b
    | some true => d

end OAI.NumberTheory.Transcendence.Tensor.Robust.Table
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Tropical_Separation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

/-- A compatible preorder extending the order from the join operation, with bottom 1. -/
structure Compatible (R : A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x * z) (y * z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x

/-- A tropical price. -/
structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x * y) = v x + v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)

def IsPowerUnit (R : A → A → Prop) (u : A) : Prop :=
  ∀ x, ∃ n : ℕ, R x (u ^ n)

/-- Catalytic preorder. -/
def catalytic (R : A → A → Prop) (x y : A) : Prop :=
  ∃ c, R (x * c) (y * c)

variable {R : A → A → Prop} {u x y z a b : A}

namespace Compatible
variable (hR : Compatible R)
include hR

lemma refl (x) : R x x := hR.of_le le_rfl

lemma mul_left (z) (h : R x y) : R (z * x) (z * y) := by
  rw [mul_comm z, mul_comm z]
  exact hR.mul_right _ h

lemma mul (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)

lemma le_mul_right (x y) : R x (x * y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)

lemma pow (n : ℕ) (h : R x y) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h

lemma pow_mono (x) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul_right _ _

lemma reuse {c} (h : R (x * c) (y * c)) (n : ℕ) : R (x ^ n * c) (y ^ n * c) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]
    exact hR.mul_left _ h

lemma powers_of_catalytic (hu : IsPowerUnit R u) (h : catalytic R x y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x ^ n) (y ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  exact ⟨k, fun n => hR.trans (hR.le_mul_right _ _) (hR.trans (hR.reuse hc n) (hR.mul_left _ hk))⟩

end Compatible

namespace IsPrice
variable {v : A → ℝ} (hv : IsPrice R v)
include hv

lemma one : v 1 = 0 := by
  simpa using (hv.mul 1 1).symm

lemma nonneg (hR : Compatible R) (x) : 0 ≤ v x :=
  hv.one ▸ hv.mono (hR.one_le x)

lemma pow (x) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih, Nat.cast_succ, add_mul, one_mul]

lemma prod {ι : Type*} (s : Finset ι) (f : ι → A) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, hv.mul, ih]

lemma weaken {S : A → A → Prop} (h : S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g), hv.mul, hv.sup⟩

lemma scale {c : ℝ} (hc : 0 ≤ c) : IsPrice R (fun x => c * v x) where
  mono h := mul_le_mul_of_nonneg_left (hv.mono h) hc
  mul x y := by rw [hv.mul, mul_add]
  sup x y := by rw [hv.sup, mul_max_of_nonneg _ _ hc]

end IsPrice

lemma isPrice_zero : IsPrice R (fun _ => 0) where
  mono _ := le_rfl
  mul _ _ := (add_zero _).symm
  sup _ _ := (max_self _).symm

lemma isClosed_price (R : A → A → Prop) : IsClosed {v | IsPrice R v} := by
  refine isClosed_of_closure_subset fun v hv => ?_
  have c (x : A) : Continuous (fun v : A → ℝ => v x) := continuous_apply x
  constructor
  · intro x y h
    exact closure_minimal (fun _ hw => IsPrice.mono hw h) (isClosed_le (c x) (c y)) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.mul hw x y)
      (isClosed_eq (c (x * y)) ((c x).add (c y))) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.sup hw x y)
      (isClosed_eq (c (x ⊔ y)) ((c x).max (c y))) hv

lemma Compatible.isCompact_price (hR : Compatible R) (hu : IsPowerUnit R u) (B : ℝ) :
    IsCompact {v | IsPrice R v ∧ v u ≤ B} := by
  choose n hn using hu
  have h : IsCompact {v : A → ℝ | ∀ x, v x ∈ Set.Icc 0 (n x * B)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · exact (isClosed_price R).inter (isClosed_le (continuous_apply _) continuous_const)
  rintro v ⟨hv, hB⟩ x
  refine ⟨hv.nonneg hR x, (hv.mono (hn x)).trans ?_⟩
  rw [hv.pow]
  exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

structure CancelOrder (R : A → A → Prop) : Prop extends Compatible R where
  cancel {x y c : A} : R (x * c) (y * c) → R x y

structure TotalOrder (R : A → A → Prop) : Prop extends CancelOrder R where
  total (x y : A) : R x y ∨ R y x

omit [SemilatticeSup A] in
lemma le_catalytic : R ≤ catalytic R :=
  fun _ _ h => ⟨1, by simpa⟩

/-- Impose comparison `a ≤ b`. -/
def impose (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ n : ℕ, R (x * b ^ n) (y * (a ⊔ b) ^ n)

lemma le_impose : R ≤ impose R a b :=
  fun _ _ h => ⟨0, by simpa⟩

lemma Compatible.impose_self (hR : Compatible R) (a b) : impose R a b a b := by
  refine ⟨1, ?_⟩
  rw [pow_one, pow_one, mul_comm]
  exact hR.mul_left _ (hR.of_le le_sup_left)

lemma Compatible.expand_impose (hR : Compatible R) {n : ℕ}
    (h : R (x * b ^ n) (y * (a ⊔ b) ^ n)) (m : ℕ) :
    R (x * b ^ (n + m)) (y * (a ⊔ b) ^ (n + m)) := by
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact hR.mul h (hR.pow _ (hR.of_le le_sup_right))

/-- Forbidden comparisons are directed in the following sense: for any two there
is a third one implied by either, in any compatible preorder. -/
def BadDirected (bad : A → A → Prop) : Prop :=
  ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
    ∀ S, Compatible S → (S x y ∨ S a b) → S p q

lemma CancelOrder.directedUnion {c : Set (A → A → Prop)}
    (hs : ∀ s ∈ c, CancelOrder s) (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c) :
    CancelOrder (fun x y => ∃ s ∈ c, s x y) where
  of_le h :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).of_le h⟩
  one_le x :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).one_le x⟩
  cancel := by
    rintro x y z ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).cancel h⟩
  mul_right z := by
    rintro ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).mul_right z h⟩
  trans := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).trans (hsr _ _ h) (htr _ _ g)⟩
  sup_le := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).sup_le (hsr _ _ h) (htr _ _ g)⟩

/-! ### Normalization in a total preorder -/

/-- Pass Archimedean estimates to a bare inequality. -/
lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (x - y)))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt : c < n * (x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  rw [mul_sub] at hlt
  exact (not_le.mpr (lt_sub_iff_add_lt'.mp hlt)) (h n hpos)

namespace TotalOrder
variable (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1)
include hR

lemma bracket (hu : IsPowerUnit R u) (x) :
    ∃ m : ℕ, R (u ^ m) x ∧ R x (u ^ (m + 1)) := by
  obtain ⟨k, hk⟩ := hu x
  induction k with
  | zero =>
    exact ⟨0, by rw [pow_zero]; exact hR.one_le _, hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih =>
    rcases hR.total x (u ^ k) with h | h
    · exact ih h
    · exact ⟨k, h, hk⟩

include hn

lemma pow_reflect {m n : ℕ} (h : R (u ^ m) (u ^ n)) : m ≤ n := by
  by_contra! hnm
  have g := hR.trans (hR.pow_mono _ (show n + 1 ≤ m from hnm)) h
  refine hn (hR.cancel (c := u ^ n) ?_)
  rw [one_mul, ← pow_succ']
  exact g

include hu

lemma slope (x) : ∃ p : ℝ, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
    (R (u ^ m) (x ^ n) → m ≤ n * p) ∧ (R (x ^ n) (u ^ m) → n * p ≤ m) := by
  let s := {a : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, R (u ^ m) (x ^ n) ∧ a = m / (n:ℝ)}
  have upper {n m : ℕ} (hn' : 0 < n) (h : R (x ^ n) (u ^ m)) : (m / (n:ℝ)) ∈ upperBounds s := by
    rintro _ ⟨k, hk, i, g, rfl⟩
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn')).mpr ?_
    norm_cast
    apply hR.pow_reflect hn
    rw [pow_mul, pow_mul]
    refine hR.trans (hR.pow n g) ?_
    rw [← pow_mul, mul_comm k, pow_mul]
    exact hR.pow k h
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu (x ^ 1)
  have hs : s.Nonempty := ⟨_, 1, Nat.one_pos, i, hlo, rfl⟩
  have hb : BddAbove s := ⟨_, upper Nat.one_pos hhi⟩
  refine ⟨sSup s, fun n hpos m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (div_le_iff₀' (Nat.cast_pos.mpr hpos)).mp (le_csSup hb ⟨n, hpos, m, h, rfl⟩)
  · exact (le_div_iff₀' (Nat.cast_pos.mpr hpos)).mp (csSup_le hs (upper hpos h))

lemma normalize : ∃ v, IsPrice R v ∧ v u = 1 := by
  choose v hv using hR.slope hu hn
  have mono {x y} (h : R x y) : v x ≤ v y := by
    refine le_of_amortized 1 fun n hpos => ?_
    obtain ⟨m, hl, hr⟩ := hR.bracket hu (x ^ n)
    refine ((hv x n hpos _).2 hr).trans ?_
    rw [Nat.cast_succ]
    exact add_le_add_left ((hv y n hpos m).1 (hR.trans hl (hR.pow n h))) _
  refine ⟨v, ⟨mono, ?_, ?_⟩, ?_⟩
  · intro x y
    apply le_antisymm
    all_goals
      refine le_of_amortized (1 + 1) fun n hp => ?_
      obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
      obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
      rw [mul_add]
    · refine ((hv (x * y) n hp ((i + 1) + (j + 1))).2 ?_).trans ?_
      · rw [mul_pow, pow_add]; exact hR.mul hir hjr
      · rw [add_add_add_comm i, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (add_le_add ((hv x n hp i).1 hil) ((hv y n hp j).1 hjl)) _
    · refine (add_le_add ((hv x n hp _).2 hir) ((hv y n hp _).2 hjr)).trans ?_
      rw [Nat.cast_succ, Nat.cast_succ, add_add_add_comm, ← Nat.cast_add]
      refine add_le_add_left ((hv (x * y) n hp _).1 ?_) _
      rw [pow_add, mul_pow]
      exact hR.mul hil hjl
  · intro x y
    refine le_antisymm ?_
      (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    rcases hR.total x y with h|h
    · exact le_max_of_le_right (mono (hR.sup_le h (hR.refl _)))
    · exact le_max_of_le_left (mono (hR.sup_le (hR.refl _) h))
  · obtain ⟨l, r⟩ := hv u 1 Nat.one_pos 1
    simpa using le_antisymm (r (hR.refl _)) (l (hR.refl _))

end TotalOrder

/-! ### Comparison -/

/-! ### Price extension -/

/-- Multiplicative closure conditions on assignments `L` and upper bounds `U`. -/
structure Constraints (L U : A → ℝ → Prop) : Prop where
  one : L 1 0
  upper {x : A} {p} : L x p → U x p
  mul {x y : A} {p q} : L x p → L y q → L (x * y) (p + q)
  mul_upper {x y : A} {p q} : U x p → U y q → U (x * y) (p + q)
  sup {x y : A} {p q} : U x p → U y q → U (x ⊔ y) (max p q)

def Consistent (R : A → A → Prop) (L U : A → ℝ → Prop) : Prop :=
  ∀ ⦃x y p q⦄, L x p → U y q → R x y → p ≤ q

variable {L U : A → ℝ → Prop} {c p : ℝ}

lemma Constraints.pow (hC : Constraints L U) (h : L x p) (n : ℕ) : L (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul ih h

lemma Constraints.pow_upper (hC : Constraints L U) (h : U x p) (n : ℕ) : U (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using (hC.upper hC.one)
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul_upper ih h

/-! ### Special cases of extension -/

variable {B : Type*} [CommMonoid B] [SemilatticeSup B]
  {S : B → B → Prop} {v : B → ℝ}

/-- Close upper bounds under joins. -/
inductive UpperJoin (r : A → ℝ) : A → ℝ → Prop
  | single (x : A) : UpperJoin r x (r x)
  | join {x y : A} {p q : ℝ} : UpperJoin r x p → UpperJoin r y q →
      UpperJoin r (x ⊔ y) (max p q)

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

/-! ### Commutative monoid -/

/-! ### Bounds -/

/-- Exponential bound notation. -/
def B (k : ℕ) : ℝ := 2 ^ k

variable {k l : ℕ}

/-! ### Allowed objects -/

/-- In modular mode, we only use objects with 0/1 entries. This lets us multiply errors
in a modular approximation by entries of spectator objects. -/
inductive Mode
  | strict
  | mod

/-! ### Wires -/

open Classical

/-! ### One bounded restriction -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Tropical_Simulation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

local notation "gi" => GaussianInt.toComplex

variable {S S' X Y I : Type} {m : Mode}
variable {p q d k l : ℕ}

def Dyadic (k : ℕ) (z : ℂ) : Prop :=
  ∃ a : GaussianInt, 2 ^ k * z = gi a

/-! ### Rounding pure tensors -/

section Round
variable [Fintype S]
  [Nonempty S]
  {T : X → ℂ}

/-- Bit budget multiplier to round a restriction kernel. -/
def roundCost (S : Type) := 3 + 3 * Nat.card S

end Round

/-! ### Simulations -/

variable {T U : X → ℂ}
  {h e : ℕ}

namespace Sim

/-- Precision multiplier to request from an inner simulation. -/
def inner (S : Type) := 2 + roundCost S * Nat.card S

end Sim

/-! ### Comparisons of menus -/

open scoped Pointwise

open Filter

lemma tendsto_divide (hk : 0 < k) : Tendsto (fun n => n / k) atTop atTop :=
  (map_div_atTop_eq_nat k hk).le

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire laws for tropical tensor prices

* A price evaluates on wires of given endpoints proportionally to log dimension.
* Prices in strict mode induce `LogPrice`. We prove an ordinary sum inequality
  charging for sharing the index along a star of wires. This uses word types
  (subexponential count) and baskets.
* In either mode there results a family of wire metrics for the metric geometry
  interface. For Kirszbraun we give the additional constraint of extending
  any fixed price.

We rely on `WireGeometry` results as explicit assembly hypotheses as needed.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open Filter

variable {S S' X Y I : Type} {m : Mode}

/-! ### Wire prices -/

variable [Fintype S] [Nonempty S]

/-! ### Ordinary sums -/

lemma card_small_of_rate (d n : ℕ) (hd : 0 < d) (hn : 2 * d ≤ n) (X : Type) [Fintype X]
    (h : (Fintype.card X : ℝ) ≤ (2:ℝ) ^ ((2 * d : ℝ)⁻¹ * n)) : Nat.card X ≤ 2 ^ (n / d) := by
  rw [Nat.card_eq_fintype_card, ← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast]
  refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [inv_mul_le_iff₀ (by positivity)]
  norm_cast
  rw [mul_assoc]
  have := Nat.div_add_mod n d
  have := Nat.mod_lt n hd
  omega

/-! ### The family for metric geometry -/

/-! ### Upper bounds from the synthetic predicate -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Tropical_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A non-tree modular price and conclusion of block obstruction

If all modular prices satisfy the tree four-point condition, basket comparison
gives a modular transaction for resolving a crossing into planar wires on a square.
This contradicts the diagonal obstruction. We check the exact interface here,
including coefficient magnitude and reality.

This completes the implication from the metric and diagonal inputs to
the block obstruction, as an assembly step at the end.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

namespace Square

open Diagonal Filter

/-! ### Real tables from a complex dyadic contraction -/

def entry (z : GaussianInt) : Bool → Bool → ℤ
  | false, false => z.re
  | false, true => -z.im
  | true, false => z.im
  | true, true => z.re

abbrev Path := Bool × Bool × Bool

def entryProd (a b c d : GaussianInt) (p : Path) : ℤ :=
  entry a false p.1 * entry b p.1 p.2.1 * entry c p.2.1 p.2.2 * entry d p.2.2 false

end Square

open Diagonal

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_WireGeometry_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Filter Topology

abbrev Quad (X Y : Type) := (X × X) × (Y × Y)
def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)

variable {X Y R R' : Type}

structure Cut (X Y R : Type) where
  left : X → Y → R → ℂ
  right : X → Y → R → ℂ

def Cut.eval [Fintype R] (f : Cut X Y R) (q : Quad X Y) : ℂ :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

/-! ## The shifted decomposition -/

def Cut.sub {X' : Type} (f : Cut X Y R) (i : X' → X) : Cut X' Y R :=
  ⟨f.left ∘ i, f.right ∘ i⟩

/-! ## A charge calculus (compare TP) -/

namespace LogPrice

variable {S : Type}

/-! ## Splitting a moving leg

We now aim at joint convexity. Given a tensor with two movable legs,
we use the unbalanced decomposition to split the first one, relative
to a chosen pair of sites a,b. Specifically, we view that leg as
attached to an output leg by an identity wire, take a power, add a large
auxiliary wire between a and b, and apply the decomposition to this
pair of wires.

A summand has high price (for any chosen target placement). Each
summand has upper bounds when placing the output along [a,b]. After
accounting for auxiliary wire cost:

* It costs no more than the parent at the same position, since the
  replacement can be done right there.
* The plus summand costs at most the parent's cost with first leg at
  b, plus cut size excess (over the auxiliary wire size) times distance
  from b. Indeed the cut separates output (and auxiliary a) from input
  (and auxiliary b). The other summand satisfies the bound with a,b
  reversed.

Thus we get a new landscape of two-leg placement costs with **one**
of two shifted bounds. We allow affine rescaling throughout.
-/

variable {Z I : Type}

variable {P} {f : S → S → ℝ}

variable (P)

section Split

variable [Fintype X]

/-- Tensor term after inserting four-point tensor V into the first leg.
The exposed pair of auxiliary legs is appended to I. -/
def insertCut (T : X × Z × I → ℂ) (V : Quad X Y → ℂ)
    (w : X × Z × I × (Y × Y)) :=
  ∑ j, T (j,w.2.1,w.2.2.1) * V ((w.1,j),w.2.2.2)

end Split

/-! ## Coupling two moves

First split to interpolate one leg by balancing both outcomes at the
usual interpolated value. Then we start with the bound obtained by
independent moves and bootstrap it to synchronized moves. This avoids
compactness/exposure arguments about low-discrepancy tensors. In fact
any universal coupling bound bootstraps to one with both off-diagonal
masses halved: apply the bound to the landscape from another split. One
of the off-diagonal outcomes can be charged to a diagonal one (plus the
shift), and we can set the shift to equalize.
-/

open Set

end LogPrice

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_WireGeometry_Realize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realization in geodesic metric spaces

A compactness argument. Every finite seed metric in the family embeds into
a Busemann convex geodesic metric space with all finite configurations in
the family. This lets us access the sector geometry of the release.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set

variable {I J : Type}

/-! ## Compactness -/

inductive Term (I : Type) where
| leaf (i : I)
| mix (a b : Term I) (t : Icc (0 : ℝ) 1)

open Term

def height : Term I → ℕ
| .leaf _ => 0
| .mix a b _ => max (height a) (height b) + 1

structure Request (I : Type) where
  a : Term I
  b : Term I
  t : Icc (0 : ℝ) 1

def Request.z (v : Request I) := mix v.a v.b v.t

/-! ## Passing to a metric space -/

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

section
-- module Solutions.OAIQ852BL.WeakComposition
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Finset Real
open scoped BigOperators

namespace OAI.Combinatorics

namespace WeakComposition

variable {n d : ℕ}

def fee (x : ℕ) : ℝ := (x + 1) * harmonic x - x

end WeakComposition
end OAI.Combinatorics
end
end
end


