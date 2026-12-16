-- Prove2me | Definitions.hex_27.hex_ee.Def_OAIQ846ER002
-- name    : OAIQ846ER002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:24:31.607527+00:00
-- url     : https://prove2.me/theorems/27eed7c1-5cff-5333-801b-4c43c9c05cbd
-- title:
--   Definitions bundle OAIQ846ER002 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2031 declarations of OpenAI's Lean: 1854 definitions, 29 inductive types or structures, 16 instances and 132 theorems. The definitions and types are `OAI.LinearAlgebra.SpectralBooks.InvariantUnder`, `OAI.LinearAlgebra.SpectralBooks.translates`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path.Gap`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.factor`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.sigmaOption`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.coeff`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.compExp`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.half`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.phase`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_1`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_18`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_2`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_22`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_25`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_27`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_38`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_44`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_5`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_51`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_6`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_73`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_8`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_84`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_86`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_1`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_11`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_124`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_13`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_14`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_16`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_2`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_21`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_23`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_24`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_26`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_3`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_30`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_35`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_39`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_5` and 1843 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Activation_Gain_PathPressure`, `ExtendedRiemannHypothesis_Clock_Bits_Chunks`, `ExtendedRiemannHypothesis_Clock_Bits_Expansion`, `ExtendedRiemannHypothesis_Clock_Bits_Result`, `ExtendedRiemannHypothesis_Clock_Formula_Assemble`, `ExtendedRiemannHypothesis_Clock_Geometry_Frame`, `ExtendedRiemannHypothesis_Clock_Geometry_Grid`, `ExtendedRiemannHypothesis_Clock_Geometry_Motion`, `ExtendedRiemannHypothesis_Clock_Geometry_Peel`, `ExtendedRiemannHypothesis_Clock_Integer_Estimates`, `ExtendedRiemannHypothesis_Clock_Peel_Job`, `ExtendedRiemannHypothesis_Clock_Upgrade_Sizing`, `ExtendedRiemannHypothesis_Clock_Window_Counting`, `ExtendedRiemannHypothesis_DigitSum_Estimates`, `ExtendedRiemannHypothesis_Marginal_WittInterpolation`, `ExtendedRiemannHypothesis_Pressure_Mask_ProofPath`, `ExtendedRiemannHypothesis_Pressure_Mask_Reindex`, `ExtendedRiemannHypothesis_Pressure_Measure_Unique`, `ExtendedRiemannHypothesis_Pressure_Tag_Rescale`, `ExtendedRiemannHypothesis_Primes_Hecke`, `ExtendedRiemannHypothesis_Primes_Round_Sampling`, `ExtendedRiemannHypothesis_Reflection_Fan_Compose`, `ExtendedRiemannHypothesis_Reflection_Fan_Pad`, `ExtendedRiemannHypothesis_Reflection_Probes_ComparisonSector`, `ExtendedRiemannHypothesis_Reflection_Probes_ComparisonTaper`, `ExtendedRiemannHypothesis_Resonance_Construct_Pulse`, `ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry`, `ExtendedRiemannHypothesis_Resonance_Geometry_Fraction`, `ExtendedRiemannHypothesis_Resonance_Geometry_Mirror`, `ExtendedRiemannHypothesis_Resonance_Geometry_Support`, `ExtendedRiemannHypothesis_Resonance_Geometry_Wall`, `ExtendedRiemannHypothesis_Resonance_Propagate_LowBand`, `ExtendedRiemannHypothesis_Resonance_Propagate_Potential`, `ExtendedRiemannHypothesis_Resonance_Secant_Accounting`, `ExtendedRiemannHypothesis_Resonance_Secant_Budget`, `ExtendedRiemannHypothesis_Resonance_Seed_Extract`, `ExtendedRiemannHypothesis_Resonance_Seed_Localize`, `ExtendedRiemannHypothesis_Resonance_Tangent_Boost`, `ExtendedRiemannHypothesis_Resonance_Tangent_Locate`, `ExtendedRiemannHypothesis_Resonance_Tangent_Multiply`, `ExtendedRiemannHypothesis_Resonance_Tangent_Zones`, `ExtendedRiemannHypothesis_Zeta_RiemannReal`, `Perceptron_Cascade_PoissonWeightedTotal`, `Perceptron_Cascade_WeightedTotalBiasedLaw`, `Perceptron_Variational_FocusedShapeProbability`, `SpectralBooks_MinkowskiDensity`, `SpectralBooks_SegmentAdditivity`, `Transcendence_Arith_Galois`, `Transcendence_Arith_Geometry_Transference`, `Transcendence_Arith_Scl_Simplex`, `Transcendence_PadicLogarithms_Log_Approximation`, `Transcendence_Schanuel_TensorHeight_Powers`, `Transcendence_Shared_Compound`, `Transcendence_Shared_Wave`, `Transcendence_Tensor_Diagonal_DSLArithmetic`, `Transcendence_Tensor_Diagonal_DSLGrid`, `Transcendence_Tensor_Diagonal_DSLLift`, `Transcendence_Tensor_Diagonal_DSLRealize`, `Transcendence_Tensor_Diagonal_DiskBasic`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_GrammarExpand`, `Transcendence_Tensor_Diagonal_GrammarReset`, `Transcendence_Tensor_Diagonal_GrammarStep`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_HostNetwork`, `Transcendence_Tensor_Diagonal_Jobs`, `Transcendence_Tensor_Diagonal_Near`, `Transcendence_Tensor_Diagonal_PatchCrossing`, `Transcendence_Tensor_Diagonal_PatchCut`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchInitial`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_PatchPolygon`, `Transcendence_Tensor_Diagonal_PatchStraighten`, `Transcendence_Tensor_Diagonal_PatchUncross`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_Scale`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorGraded`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SocketCharge`, `Transcendence_Tensor_Diagonal_SoupFast`, `Transcendence_Tensor_Dual_Separation`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_Grid`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Table`, `Transcendence_Tensor_Robust_TablePush`, `Transcendence_Tensor_Tropical_Crossing`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Separation`, `Transcendence_Tensor_Tropical_Simulation`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_Realize`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER010`, `OAIQ846ER011`, `OAIQ846ER012` and `OAIQ846ER045`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.slack_ok_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3961_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3962_q846`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.main_q846` and `ec4519_5863_1_269_q846`; the proofs of `OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep_q846` and `OAI.NumberTheory.Transcendence.Arith.TransferProof.main_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.UnitInterval

section
-- module Solutions.OAIQ846ER.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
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
/-- d13f23b's `BorelSpace Circle`, for `circleMeasurableSpace`. -/
theorem circleBorelSpace : @BorelSpace Circle _ circleMeasurableSpace :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Layout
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Reindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reordering mask applications

Equalities on pressure including in the presence of a weight,
using the Yoneda trick and the universal property of mask application.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

def sigmaOption {α : Type} (γ : Option α → Type) :
    (Σ i, γ i) ≃ γ none ⊕ (Σ i, γ (some i)) where
  toFun
    | ⟨none, x⟩ => Sum.inl x
    | ⟨some i, x⟩ => Sum.inr ⟨i, x⟩
  invFun := Sum.elim (Sigma.mk none) (fun p => ⟨some p.1, p.2⟩)
  left_inv := by rintro ⟨(_|_), _⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Gain_PathPressure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pressure cost of paths

Path steps (auxiliary masks), even in the presence of some parallel masks,
increase pressure by at least their dummy, at most their dummy plus their fee.
The dummy is shared across prices. This lets us compare pressures in the extended
system instead of the original, up to the path cost.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path

/-! ### Gap arithmetic -/

def Gap (d ε : ℝ) (a b : EReal) : Prop :=
  a + ↑d ≤ b ∧ b ≤ a + ↑d + ↑ε

/-! ### Uniform cost -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Simplex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incremental sparse linear feasibility

A small dual-simplex engine for `scl`. We work homogeneously; for a finite
system with some strict inequalities, feasibility is equivalent by scaling
to feasibility replacing open zero bounds by one.
Row coefficients and infeasibility certificates are integers. The procedure
is an untrusted oracle; its certificates are turned into Lean proofs
separately.

## API

Open `OAI.NumberTheory.Transcendence.Arith.Scl`. The variables are `x[0]`, ..., `x[n-1]`,
ranging freely over the rationals or reals.

* Make a tableau `let t := Simplex.init n`.
* Assert constraints with `t := t.push rel form`. This doesn't yet check
  feasibility. `form` is a list of pairs `(variable index, coefficient)`,
  denoting a sum of terms. Variable indices must be less than `n`. A
  constraint is oriented `0 ≤ form` for `rel = .le` (similarly `.lt`, `.eq`).
* Use `t.repair pivotBudget`. If feasible, expect `some (.ok t')`,
  an updated tableau on the same system; can continue incrementally.
  If infeasible, expect `some (.error cert)`, a sparse certificate.
  `cert` is a list of pairs `(n + constraint index, coefficient)`.
  Constraint indices are 0-based, in order of assertion. Coefficients
  nonzero, positive except possibly for equations. The corresponding
  combination of constraints should be `0 < 0`. (Of course the user
  must produce the actual Lean proof in a separate step.)
  `none` means pivot budget would be exceeded.

## Implementation

Call the linear form of a constraint its slack variable. Each original
or slack variable has a nominal value (zero in general, one for strict
slacks). `Table.nonbasic` gives the nonbasic variables: the original
variables are linear forms on these (hence so are the slacks).
The current assignment sets the nonbasic variables to their nominal
values.

Repair picks the first violated constraint, computes its row on
nonbasic variables, and looks for a nonbasic variable which could
move in a feasible direction to restore this constraint. If there is
none we have a conflict: multiplying out the row gives our certificate.
Otherwise pivot, ignoring possible violation of other constraints
(which will be caught in subsequent iterations if still violated). The
sparse implementation has explicit rows only for the originals, and
keeps a conservative bitset of possibly violated constraints.

Intended for sparse, short forms in hundreds or maybe a few thousands
of variables; there's recursive code along lists of terms.
-/

meta section
namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Simplex

@[inline] def sc (k : Int) (p : Nat × Int) :=
  if k == 1 then p else (p.1, k*p.2)

end Simplex
end OAI.NumberTheory.Transcendence.Arith.Scl
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Chunks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frequency bands for the high-digit low signals

One low signal per clock bit and per chunk. The dilation `l` in the tag test
selects a chunk; for that chunk, the scale condition on
the horizontal frequency forces `l * s` inside our low band, as in (a:band) of
the ERH paper. We use ratio 16 instead of 2 for the chunks.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

@[reducible] noncomputable def ec45655_1316_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec45655_1316_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec45655_1316_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec45655_1316_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18))

@[reducible] noncomputable def ec45655_1316_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec45655_1316_1_14 :
    Nat → Real :=
  fun (i : Nat) ↦ ec45655_1316_1_0 i

@[reducible] noncomputable def ec45655_1316_1_15 :
    [self : HMul Real Real Real] → Real → Real → Real :=
  @HMul.hMul Real Real Real

@[reducible] noncomputable def ec45655_1316_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec45655_1316_1_35 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec45655_1316_1_51 :
    Real :=
  ec45655_1316_1_0 ec45655_1316_1_21

@[reducible] noncomputable def ec45655_1316_1_84 :
    Nat → Real → Real :=
  fun (i : Nat) ↦ @ec45655_1316_1_15 (@instHMul Real Real.instMul) (ec45655_1316_1_14 i)

@[reducible] noncomputable def ec45655_1316_1_103 :
    Nat → Real :=
  fun (i : Nat) ↦ ec45655_1316_1_84 i ec45655_1316_1_35

@[reducible] noncomputable def ec45655_1316_1_108 :
    Real :=
  @OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))

@[reducible] noncomputable def ec45655_1316_1_114 :
    Real → Real → Real :=
  fun (u l : Real) ↦ @ec45655_1316_1_15 (@instHMul Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@GroupWithZero.toMonoidWithZero Real (@DivisionSemiring.toGroupWithZero Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real Real.instField)))))))) l u

@[reducible] noncomputable def ec45655_1316_1_152 :
    Nat → Real :=
  fun (i : Nat) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real Real.semiring)))) ec45655_1316_1_108 i

@[reducible] noncomputable def ec45655_2140_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec45655_2140_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec45655_2140_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2621439))

@[reducible] noncomputable def ec45655_2140_1_11 :
    Real → Real → Prop :=
  @LT.lt Real Real.instLT

@[reducible] noncomputable def ec45655_2140_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 209))

@[reducible] noncomputable def ec45655_2140_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1280442367))

@[reducible] noncomputable def ec45655_2140_1_18 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec45655_2140_1_20 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec45655_2140_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2555903))

@[reducible] noncomputable def ec45655_2140_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec45655_2140_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec45655_2140_1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec45655_2140_1_60 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec45655_2140_1_61 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec45655_2140_1_81 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec45655_2140_1_96 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec45655_2140_1_104 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec45655_2140_1_127 :
    Real :=
  ec45655_2140_1_20 ec45655_2140_1_61

@[reducible] noncomputable def ec45655_2140_1_136 :
    Real :=
  ec45655_2140_1_20 ec45655_2140_1_60

@[reducible] noncomputable def ec45655_2140_1_137 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec45655_2140_1_147 :
    Real → Real → Real :=
  fun (l s : Real) ↦ ec45655_2140_1_104 l s

@[reducible] noncomputable def ec45655_2140_1_156 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec45655_2140_1_198 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec45655_2140_1_215 :
    Real → Real :=
  ec45655_2140_1_104 ec45655_2140_1_137

@[reducible] noncomputable def ec45655_2140_1_237 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))

@[reducible] noncomputable def ec45655_2140_1_240 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec45655_2140_1_242 :
    Real :=
  @OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))

@[reducible] noncomputable def ec45655_2140_1_247 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec45655_2140_1_259 :
    Real :=
  ec45655_2140_1_18 ec45655_2140_1_237

@[reducible] noncomputable def ec45655_2140_1_262 :
    Real :=
  ec45655_2140_1_18 ec45655_2140_1_247

@[reducible] noncomputable def ec45655_2140_1_1826 :
    Real → Real → Real :=
  fun (l s : Real) ↦ ec45655_2140_1_147 l s

@[reducible] noncomputable def ec45655_2140_1_1876 :
    Real → Real → Real :=
  fun (l s : Real) ↦ ec45655_2140_1_147 l s

@[reducible] noncomputable def ec45655_2355_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2969))

@[reducible] noncomputable def ec45655_2355_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec45655_2355_1_5 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec45655_2355_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec45655_2355_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1023))

@[reducible] noncomputable def ec45655_2355_1_20 :
    Real → Real :=
  fun (u : Real) ↦ ec45655_2355_1_5 u

@[reducible] noncomputable def ec45655_2355_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec45655_2355_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec45655_2355_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec45655_2355_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec45655_2355_1_42 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec45655_2355_1_60 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec45655_2355_1_61 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec45655_2355_1_67 :
    Real :=
  ec45655_2355_1_1 ec45655_2355_1_31

@[reducible] noncomputable def ec45655_2355_1_70 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec45655_2355_1_71 :
    Real :=
  ec45655_2355_1_1 ec45655_2355_1_24

@[reducible] noncomputable def ec45655_2355_1_83 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec45655_2355_1_94 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec45655_2355_1_106 :
    Real → Real :=
  fun (u : Real) ↦ ec45655_2355_1_61 (ec45655_2355_1_20 u) ec45655_2355_1_42

@[reducible] noncomputable def ec45655_2355_1_115 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))

@[reducible] noncomputable def ec45655_2355_1_120 :
    Real :=
  @OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))

@[reducible] noncomputable def ec45655_2355_1_130 :
    Real :=
  ec45655_2355_1_5 ec45655_2355_1_115

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Expansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

/-! Fixed-length signed integer binary expansion via
`finFunctionFinEquiv`. We expand positive and negative parts separately.
-/

def digit (n x : ℕ) : Fin n → Fin 2 :=
  finFunctionFinEquiv.symm ⟨x % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

def signedDigit {n : ℕ} (x : ℤ) (i : Bool × Fin n) : Fin 2 :=
  digit n (if i.1 then x.toNat else (-x).toNat) i.2

def coeff {n : ℕ} (i : Bool × Fin n) : ℤ :=
  if i.1 then 2 ^ i.2.val else -(2 ^ i.2.val)

open Module

open NumberField Filter Real

section

@[reducible] noncomputable def ec55528_3449_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 113049599))

@[reducible] noncomputable def ec55528_3449_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec55528_3449_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1717986918399))

@[reducible] noncomputable def ec55528_3449_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec55528_3449_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 118541097369599))

@[reducible] noncomputable def ec55528_3449_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3145727))

@[reducible] noncomputable def ec55528_3449_1_13 :
    Real → Real → Prop :=
  @LT.lt Real Real.instLT

@[reducible] noncomputable def ec55528_3449_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec55528_3449_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 450359962737049599))

@[reducible] noncomputable def ec55528_3449_1_16 :
    Filter Nat :=
  @Filter.atTop Nat Nat.instPreorder

@[reducible] noncomputable def ec55528_3449_1_18 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec55528_3449_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec55528_3449_1_22 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec55528_3449_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

@[reducible] noncomputable def ec55528_3449_1_24 :
    Nat → Nat → Prop :=
  @LE.le Nat instLENat

@[reducible] noncomputable def ec55528_3449_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19815838360430182399))

@[reducible] noncomputable def ec55528_3449_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26214399))

@[reducible] noncomputable def ec55528_3449_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec55528_3449_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec55528_3449_1_41 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec55528_3449_1_63 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec55528_3449_1_76 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec55528_3449_1_80 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec55528_3449_1_86 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec55528_3449_1_94 :
    Real → Real → Real :=
  @HSub.hSub Real Real Real (@instHSub Real Real.instSub)

@[reducible] noncomputable def ec55528_3449_1_104 :
    Real :=
  ec55528_3449_1_18 ec55528_3449_1_32

@[reducible] noncomputable def ec55528_3449_1_105 :
    Real :=
  ec55528_3449_1_18 ec55528_3449_1_41

@[reducible] noncomputable def ec55528_3449_1_172 :
    Nat → Nat :=
  ec55528_3449_1_80 ec55528_3449_1_32

@[reducible] noncomputable def ec55528_3449_1_173 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec55528_3449_1_177 :
    Nat → Nat :=
  ec55528_3449_1_80 ec55528_3449_1_41

@[reducible] noncomputable def ec55528_3449_1_178 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec55528_3449_1_214 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec55528_3449_1_285 :
    Nat → Real :=
  ec55528_3449_1_173 ec55528_3449_1_214

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low signals shared by the jobs

This is the bit decomposition, padding tensor extension and preparation of low
signals (including price and budget), as in the ERH manuscript. See also
`Statement`, `Expansion`, `Chunks` in this directory.

Our variant begins with the entries **already** localized; it is the seed
provider who has split at sector walls. Thus we arrange the wall here as a
pure overlap bound: regardless of momentum, at most two entries can have
small support in that direction.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace Bits.Build

/-! ### Angular budget -/

@[reducible] noncomputable def ec8799_2327_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12788185))

@[reducible] noncomputable def ec8799_2327_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

@[reducible] noncomputable def ec8799_2327_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec8799_2327_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec8799_2327_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 641279))

@[reducible] noncomputable def ec8799_2327_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec8799_2327_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec8799_2327_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec8799_2327_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec8799_2327_1_38 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec8799_2327_1_44 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec8799_2327_1_51 :
    Real :=
  ec8799_2327_1_5 ec8799_2327_1_27

@[reducible] noncomputable def ec8799_2327_1_73 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec8799_2327_1_84 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec8799_2327_1_86 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec8799_2954_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 98303999))

@[reducible] noncomputable def ec8799_2954_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607))

@[reducible] noncomputable def ec8799_2954_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec8799_2954_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec8799_2954_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63615))

@[reducible] noncomputable def ec8799_2954_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6015))

@[reducible] noncomputable def ec8799_2954_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 119785))

@[reducible] noncomputable def ec8799_2954_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec8799_2954_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32571391))

@[reducible] noncomputable def ec8799_2954_1_13 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec8799_2954_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec8799_2954_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1267221))

@[reducible] noncomputable def ec8799_2954_1_21 :
    Nat → Real :=
  fun (u : Nat) ↦ ec8799_2954_1_13 u

@[reducible] noncomputable def ec8799_2954_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 403) (instOfNatNat (nat_lit 403))

@[reducible] noncomputable def ec8799_2954_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec8799_2954_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec8799_2954_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec8799_2954_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec8799_2954_1_39 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec8799_2954_1_56 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec8799_2954_1_61 :
    Real :=
  ec8799_2954_1_13 ec8799_2954_1_30

@[reducible] noncomputable def ec8799_2954_1_89 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec8799_2954_1_124 :
    Nat → Real :=
  fun (u : Nat) ↦ ec8799_2954_1_89 (ec8799_2954_1_21 u) ec8799_2954_1_35

@[reducible] noncomputable def ec8799_3238_1_0 :
    NonAssocSemiring Real :=
  @Semiring.toNonAssocSemiring Real Real.semiring

@[reducible] noncomputable def ec8799_3238_1_2 :
    (Bit : Type) → Fintype Bit → Nat :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) ↦ @Fintype.card Bit ec_h1

@[reducible] noncomputable def ec8799_3238_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec8799_3238_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127871))

@[reducible] noncomputable def ec8799_3238_1_9 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec8799_3238_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec8799_3238_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2547385))

@[reducible] noncomputable def ec8799_3238_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec8799_3238_1_15 :
    [self : HMul Real Real Real] → Real → Real → Real :=
  @HMul.hMul Real Real Real

@[reducible] noncomputable def ec8799_3238_1_16 :
    Nat → Real :=
  fun (n : Nat) ↦ ec8799_3238_1_9 n

@[reducible] noncomputable def ec8799_3238_1_19 :
    Nat → Real :=
  fun (u : Nat) ↦ ec8799_3238_1_9 u

@[reducible] noncomputable def ec8799_3238_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec8799_3238_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec8799_3238_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec8799_3238_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec8799_3238_1_33 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec8799_3238_1_39 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec8799_3238_1_46 :
    (Bit : Type) → Fintype Bit → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) ↦ ec8799_3238_1_9 (ec8799_3238_1_2 Bit ec_h1)

@[reducible] noncomputable def ec8799_3238_1_53 :
    Real → Real → Real :=
  @ec8799_3238_1_15 (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec8799_3238_1_54 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec8799_3238_1_68 :
    Real :=
  ec8799_3238_1_9 ec8799_3238_1_26

@[reducible] noncomputable def ec8799_3238_1_70 :
    Real :=
  ec8799_3238_1_9 ec8799_3238_1_22

@[reducible] noncomputable def ec8799_3238_1_86 :
    Nat → Real → Real :=
  fun (n : Nat) ↦ ec8799_3238_1_53 (ec8799_3238_1_16 n)

@[reducible] noncomputable def ec8799_3238_1_90 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec8799_3238_1_105 :
    Nat → Nat → Real :=
  fun (u : Nat) ↦ ec8799_3238_1_90 (ec8799_3238_1_19 u)

@[reducible] noncomputable def ec8799_3238_1_117 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec8799_3238_1_123 :
    Nat → Real :=
  fun (u : Nat) ↦ ec8799_3238_1_105 u ec8799_3238_1_22

@[reducible] noncomputable def ec8799_3238_1_125 :
    Nat → Real :=
  fun (u : Nat) ↦ ec8799_3238_1_105 u ec8799_3238_1_23

@[reducible] noncomputable def ec8799_3238_1_691 :
    (Bit : Type) → Fintype Bit → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) ↦ ec8799_3238_1_46 Bit ec_h1

@[reducible] noncomputable def ec8799_3341_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31872449))

@[reducible] noncomputable def ec8799_3341_1_2 :
    (Bit : Type) → Fintype Bit → Nat :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) ↦ @Fintype.card Bit ec_h1

@[reducible] noncomputable def ec8799_3341_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1599871))

@[reducible] noncomputable def ec8799_3341_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5))

@[reducible] noncomputable def ec8799_3341_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec8799_3341_1_7 :
    (X : Type) → Fintype X → Nat :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ @Fintype.card X ec_h0

@[reducible] noncomputable def ec8799_3341_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec8799_3341_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec8799_3341_1_15 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3341_1_5 C

@[reducible] noncomputable def ec8799_3341_1_17 :
    Nat → Real :=
  fun (n : Nat) ↦ ec8799_3341_1_5 n

@[reducible] noncomputable def ec8799_3341_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec8799_3341_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec8799_3341_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec8799_3341_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec8799_3341_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec8799_3341_1_38 :
    (X : Type) → Fintype X → Real :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ ec8799_3341_1_5 (ec8799_3341_1_7 X ec_h0)

@[reducible] noncomputable def ec8799_3341_1_41 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec8799_3341_1_51 :
    (Bit : Type) → Fintype Bit → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) ↦ ec8799_3341_1_5 (ec8799_3341_1_2 Bit ec_h1)

@[reducible] noncomputable def ec8799_3341_1_58 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec8799_3341_1_70 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec8799_3341_1_81 :
    Real :=
  ec8799_3341_1_5 ec8799_3341_1_34

@[reducible] noncomputable def ec8799_3341_1_82 :
    Real :=
  ec8799_3341_1_5 ec8799_3341_1_28

@[reducible] noncomputable def ec8799_3341_1_83 :
    Real :=
  ec8799_3341_1_5 ec8799_3341_1_24

@[reducible] noncomputable def ec8799_3341_1_114 :
    Nat → Real → Real :=
  fun (n : Nat) ↦ ec8799_3341_1_58 (ec8799_3341_1_17 n)

@[reducible] noncomputable def ec8799_3341_1_120 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ ec8799_3341_1_58 (ec8799_3341_1_15 C)

@[reducible] noncomputable def ec8799_3341_1_121 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec8799_3341_1_123 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec8799_3341_1_129 :
    Nat → Nat :=
  fun (C : Nat) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) C ec8799_3341_1_34

@[reducible] noncomputable def ec8799_3341_1_132 :
    (X : Type) → Fintype X → Real → Real :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ ec8799_3341_1_58 (ec8799_3341_1_38 X ec_h0)

@[reducible] noncomputable def ec8799_3341_1_146 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3341_1_5 (ec8799_3341_1_129 C)

@[reducible] noncomputable def ec8799_3341_1_149 :
    (X : Type) → Fintype X → Nat → Real :=
  fun (X : Type) (ec_h0 : Fintype X) (n : Nat) ↦ ec8799_3341_1_132 X ec_h0 (ec8799_3341_1_17 n)

@[reducible] noncomputable def ec8799_3341_1_152 :
    Nat → Real :=
  fun (n : Nat) ↦ ec8799_3341_1_114 n ec8799_3341_1_41

@[reducible] noncomputable def ec8799_3341_1_155 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3341_1_120 C ec8799_3341_1_41

@[reducible] noncomputable def ec8799_3341_1_162 :
    (X : Type) → Fintype X → Real :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ ec8799_3341_1_132 X ec_h0 ec8799_3341_1_41

@[reducible] noncomputable def ec8799_3341_1_194 :
    (X : Type) → Fintype X → Nat → Real → Real :=
  fun (X : Type) (ec_h0 : Fintype X) (n : Nat) ↦ ec8799_3341_1_58 (ec8799_3341_1_149 X ec_h0 n)

@[reducible] noncomputable def ec8799_3341_1_197 :
    Nat → Nat :=
  fun (C : Nat) ↦ ec8799_3341_1_70 ec8799_3341_1_24 (ec8799_3341_1_129 C)

@[reducible] noncomputable def ec8799_3341_1_210 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3341_1_5 (ec8799_3341_1_197 C)

@[reducible] noncomputable def ec8799_3341_1_217 :
    (X : Type) → Fintype X → Nat → Real :=
  fun (X : Type) (ec_h0 : Fintype X) (n : Nat) ↦ ec8799_3341_1_132 X ec_h0 (ec8799_3341_1_152 n)

@[reducible] noncomputable def ec8799_3341_1_221 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3341_1_58 ec8799_3341_1_83 (ec8799_3341_1_146 C)

@[reducible] noncomputable def ec8799_3341_1_234 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ ec8799_3341_1_58 (ec8799_3341_1_210 C)

@[reducible] noncomputable def ec8799_3341_1_252 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3341_1_234 C ec8799_3341_1_41

@[reducible] noncomputable def ec8799_3341_1_784 :
    (X : Type) → Fintype X → Real :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ ec8799_3341_1_38 X ec_h0

@[reducible] noncomputable def ec8799_3341_1_786 :
    (X : Type) → Fintype X → Real :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ ec8799_3341_1_162 X ec_h0

@[reducible] noncomputable def ec8799_3341_1_788 :
    (Bit : Type) → Fintype Bit → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) ↦ ec8799_3341_1_51 Bit ec_h1

@[reducible] noncomputable def ec8799_3341_1_793 :
    (X : Type) → Fintype X → Nat → Real :=
  fun (X : Type) (ec_h0 : Fintype X) (n : Nat) ↦ ec8799_3341_1_217 X ec_h0 n

@[reducible] noncomputable def ec8799_3341_1_794 :
    (X : Type) → Fintype X → Nat → Real :=
  fun (X : Type) (ec_h0 : Fintype X) (n : Nat) ↦ ec8799_3341_1_149 X ec_h0 n

@[reducible] noncomputable def ec8799_3394_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3839))

@[reducible] noncomputable def ec8799_3394_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec8799_3394_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec8799_3394_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 38364749))

@[reducible] noncomputable def ec8799_3394_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1923839))

@[reducible] noncomputable def ec8799_3394_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec8799_3394_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec8799_3394_1_16 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3394_1_1 C

@[reducible] noncomputable def ec8799_3394_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec8799_3394_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec8799_3394_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec8799_3394_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec8799_3394_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec8799_3394_1_42 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec8799_3394_1_54 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec8799_3394_1_62 :
    Real :=
  ec8799_3394_1_1 ec8799_3394_1_34

@[reducible] noncomputable def ec8799_3394_1_64 :
    Real :=
  ec8799_3394_1_1 ec8799_3394_1_24

@[reducible] noncomputable def ec8799_3394_1_72 :
    Real :=
  ec8799_3394_1_1 ec8799_3394_1_23

@[reducible] noncomputable def ec8799_3394_1_95 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ ec8799_3394_1_54 (ec8799_3394_1_16 C)

@[reducible] noncomputable def ec8799_3394_1_102 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec8799_3394_1_109 :
    Nat → Nat :=
  fun (C : Nat) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) C ec8799_3394_1_34

@[reducible] noncomputable def ec8799_3394_1_115 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3394_1_1 (ec8799_3394_1_109 C)

@[reducible] noncomputable def ec8799_3394_1_118 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3394_1_95 C ec8799_3394_1_42

@[reducible] noncomputable def ec8799_3394_1_124 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec8799_3394_1_144 :
    Nat → Nat :=
  fun (C : Nat) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec8799_3394_1_24 (ec8799_3394_1_109 C)

@[reducible] noncomputable def ec8799_3394_1_150 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3394_1_1 (ec8799_3394_1_144 C)

@[reducible] noncomputable def ec8799_3394_1_160 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3394_1_54 ec8799_3394_1_64 (ec8799_3394_1_115 C)

@[reducible] noncomputable def ec8799_3394_1_173 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ ec8799_3394_1_54 (ec8799_3394_1_150 C)

@[reducible] noncomputable def ec8799_3394_1_181 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3394_1_173 C ec8799_3394_1_42

@[reducible] noncomputable def ec8799_3454_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6271615))

@[reducible] noncomputable def ec8799_3454_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5))

@[reducible] noncomputable def ec8799_3454_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec8799_3454_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12543))

@[reducible] noncomputable def ec8799_3454_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec8799_3454_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec8799_3454_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 124942349))

@[reducible] noncomputable def ec8799_3454_1_16 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3454_1_5 C

@[reducible] noncomputable def ec8799_3454_1_17 :
    Nat → Real :=
  fun (u : Nat) ↦ ec8799_3454_1_5 u

@[reducible] noncomputable def ec8799_3454_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec8799_3454_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec8799_3454_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec8799_3454_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec8799_3454_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec8799_3454_1_42 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec8799_3454_1_54 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec8799_3454_1_62 :
    Real :=
  ec8799_3454_1_5 ec8799_3454_1_30

@[reducible] noncomputable def ec8799_3454_1_65 :
    Real :=
  ec8799_3454_1_5 ec8799_3454_1_21

@[reducible] noncomputable def ec8799_3454_1_70 :
    Real :=
  ec8799_3454_1_5 ec8799_3454_1_27

@[reducible] noncomputable def ec8799_3454_1_106 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec8799_3454_1_109 :
    Nat → Nat :=
  fun (C : Nat) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) C ec8799_3454_1_30

@[reducible] noncomputable def ec8799_3454_1_122 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3454_1_5 (ec8799_3454_1_109 C)

@[reducible] noncomputable def ec8799_3454_1_153 :
    Nat → Nat :=
  fun (C : Nat) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec8799_3454_1_27 (ec8799_3454_1_109 C)

@[reducible] noncomputable def ec8799_3454_1_161 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3454_1_5 (ec8799_3454_1_153 C)

@[reducible] noncomputable def ec8799_3454_1_167 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3454_1_54 ec8799_3454_1_70 (ec8799_3454_1_122 C)

@[reducible] noncomputable def ec8799_3454_1_182 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ ec8799_3454_1_54 (ec8799_3454_1_161 C)

@[reducible] noncomputable def ec8799_3454_1_196 :
    Nat → Real :=
  fun (C : Nat) ↦ ec8799_3454_1_182 C ec8799_3454_1_42

/-! ### Pad tensor -/

variable {K : Type} [Field K] [NumberField K]

/-! ### Width-cost estimates -/

@[reducible] noncomputable def ec8799_5671_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 27487790694329))

@[reducible] noncomputable def ec8799_5671_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec8799_5671_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec8799_5671_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 149))

@[reducible] noncomputable def ec8799_5671_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 79142))

@[reducible] noncomputable def ec8799_5671_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec8799_5671_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1146))

@[reducible] noncomputable def ec8799_5671_1_18 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec8799_5671_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec8799_5671_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec8799_5671_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec8799_5671_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 38399))

@[reducible] noncomputable def ec8799_5671_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec8799_5671_1_57 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec8799_5671_1_67 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec8799_5671_1_72 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec8799_5671_1_93 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec8799_5671_1_107 :
    Real :=
  ec8799_5671_1_18 ec8799_5671_1_37

@[reducible] noncomputable def ec8799_5872_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2421))

@[reducible] noncomputable def ec8799_5872_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec8799_5872_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec8799_5872_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec8799_5872_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

@[reducible] noncomputable def ec8799_5872_1_13 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec8799_5872_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec8799_5872_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec8799_5872_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec8799_5872_1_43 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec8799_5872_1_78 :
    Real :=
  ec8799_5872_1_13 ec8799_5872_1_39

@[reducible] noncomputable def ec8799_6142_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 51327))

@[reducible] noncomputable def ec8799_6142_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2549))

@[reducible] noncomputable def ec8799_6142_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec8799_6142_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec8799_6142_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec8799_6142_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2485))

@[reducible] noncomputable def ec8799_6142_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

@[reducible] noncomputable def ec8799_6142_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1022421))

@[reducible] noncomputable def ec8799_6142_1_17 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec8799_6142_1_19 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec8799_6142_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec8799_6142_1_26 :
    Nat → Real :=
  fun (u : Nat) ↦ ec8799_6142_1_17 u

@[reducible] noncomputable def ec8799_6142_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 402) (instOfNatNat (nat_lit 402))

@[reducible] noncomputable def ec8799_6142_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec8799_6142_1_33 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 403) (instOfNatNat (nat_lit 403))

@[reducible] noncomputable def ec8799_6142_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec8799_6142_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec8799_6142_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec8799_6142_1_51 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec8799_6142_1_55 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 400) (instOfNatNat (nat_lit 400))

@[reducible] noncomputable def ec8799_6142_1_62 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec8799_6142_1_67 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec8799_6142_1_77 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec8799_6142_1_92 :
    Real :=
  ec8799_6142_1_17 ec8799_6142_1_32

@[reducible] noncomputable def ec8799_6142_1_93 :
    Real :=
  ec8799_6142_1_17 ec8799_6142_1_51

@[reducible] noncomputable def ec8799_6142_1_103 :
    Real → Prop :=
  @LT.lt Real Real.instLT ec8799_6142_1_67

@[reducible] noncomputable def ec8799_6142_1_130 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec8799_6142_1_170 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

end Bits.Build

/-! ### Construction -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Counting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Counting bounds

Two key counting estimates for circuit construction. The elementary bounded-multiplicities
encoding gives a sufficient bound in both cases.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

variable {α : Type*} [DecidableEq α] {n B : ℕ}

def counts (s : Multiset α) (h : s.card ≤ n) : α → Fin (n + 1) :=
  fun x => ⟨s.count x, Nat.lt_succ_of_le ((s.count_le_card x).trans h)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Assemble
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assemble the correction formula

Apply the calculus to the template term-by-term. We score_approx one round on
integer coefficients and one round on their sum. Finally we check the
mass and leaf estimates, taking more rounds than necessary for simplicity.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window

@[reducible] noncomputable def ec7940_839_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec7940_839_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec7940_839_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4915174))

@[reducible] noncomputable def ec7940_839_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec7940_839_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec7940_839_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec7940_839_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec7940_839_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec7940_839_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec7940_839_1_46 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec7940_839_1_59 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec7940_839_1_63 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec7940_839_1_69 :
    Real :=
  ec7940_839_1_0 ec7940_839_1_30

@[reducible] noncomputable def ec7940_839_1_74 :
    Real :=
  ec7940_839_1_0 ec7940_839_1_29

@[reducible] noncomputable def ec7940_839_1_75 :
    Real :=
  ec7940_839_1_0 ec7940_839_1_26

@[reducible] noncomputable def ec7940_839_1_108 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec7940_839_1_109 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec7940_839_1_129 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec7940_1121_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383))

@[reducible] noncomputable def ec7940_1121_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec7940_1121_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec7940_1121_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec7940_1121_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec7940_1121_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec7940_1121_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec7940_1121_1_41 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec7940_1121_1_62 :
    Real :=
  ec7940_1121_1_8 ec7940_1121_1_30

@[reducible] noncomputable def ec7940_1121_1_212 :
    Real :=
  @Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddCommMonoidWithOne.toAddMonoidWithOne Real (@NonAssocSemiring.toAddCommMonoidWithOne Real (@Semiring.toNonAssocSemiring Real Real.semiring)))) ec7940_1121_1_22

@[reducible] noncomputable def ec7940_1147_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec7940_1147_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1599))

@[reducible] noncomputable def ec7940_1147_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec7940_1147_1_6 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec7940_1147_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec7940_1147_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec7940_1147_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec7940_1147_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec7940_1147_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec7940_1147_1_33 :
    Real :=
  ec7940_1147_1_6 ec7940_1147_1_15

@[reducible] noncomputable def ec7940_1147_1_52 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec7940_1180_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec7940_1180_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4915174))

@[reducible] noncomputable def ec7940_1180_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec7940_1180_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec7940_1180_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec7940_1180_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec7940_1180_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec7940_1180_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19199))

@[reducible] noncomputable def ec7940_1180_1_28 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec7940_1180_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec7940_1180_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec7940_1180_1_49 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec7940_1180_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec7940_1180_1_57 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec7940_1180_1_60 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec7940_1180_1_73 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec7940_1180_1_74 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec7940_1180_1_86 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec7940_1180_1_107 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec7940_1180_1_124 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec7940_1180_1_130 :
    Nat → Nat → Nat :=
  @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)

@[reducible] noncomputable def ec7940_1180_1_136 :
    Real :=
  ec7940_1180_1_28 ec7940_1180_1_50

@[reducible] noncomputable def ec7940_1180_1_139 :
    Real :=
  ec7940_1180_1_28 ec7940_1180_1_74

@[reducible] noncomputable def ec7940_1180_1_149 :
    Real :=
  ec7940_1180_1_28 ec7940_1180_1_60

@[reducible] noncomputable def ec7940_1180_1_152 :
    Real :=
  ec7940_1180_1_28 ec7940_1180_1_49

@[reducible] noncomputable def ec7940_1180_1_336 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec7940_1180_1_338 :
    Nat → Nat :=
  ec7940_1180_1_107 ec7940_1180_1_60

@[reducible] noncomputable def ec7940_1180_1_343 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec7940_1180_1_423 :
    Real → Real :=
  ec7940_1180_1_124 ec7940_1180_1_149

@[reducible] noncomputable def ec7940_1335_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec7940_1335_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1023))

@[reducible] noncomputable def ec7940_1335_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6143))

@[reducible] noncomputable def ec7940_1335_1_17 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec7940_1335_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec7940_1335_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 16) (instOfNatNat (nat_lit 16))

@[reducible] noncomputable def ec7940_1335_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec7940_1335_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec7940_1335_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 13) (instOfNatNat (nat_lit 13))

@[reducible] noncomputable def ec7940_1335_1_51 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec7940_1335_1_52 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec7940_1335_1_55 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))

@[reducible] noncomputable def ec7940_1335_1_60 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec7940_1335_1_91 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec7940_1335_1_101 :
    Real :=
  ec7940_1335_1_17 ec7940_1335_1_39

@[reducible] noncomputable def ec7940_1335_1_116 :
    Real :=
  ec7940_1335_1_17 ec7940_1335_1_43

@[reducible] noncomputable def ec7940_1335_1_126 :
    Real :=
  ec7940_1335_1_17 ec7940_1335_1_52

@[reducible] noncomputable def ec7940_1335_1_128 :
    Real :=
  ec7940_1335_1_17 ec7940_1335_1_55

@[reducible] noncomputable def ec7940_1335_1_242 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec7940_1335_1_243 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec7940_1604_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 44799))

@[reducible] noncomputable def ec7940_1604_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec7940_1604_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191999))

@[reducible] noncomputable def ec7940_1604_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16777215999))

@[reducible] noncomputable def ec7940_1604_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 419430399))

@[reducible] noncomputable def ec7940_1604_1_11 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec7940_1604_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec7940_1604_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec7940_1604_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec7940_1604_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 95999))

@[reducible] noncomputable def ec7940_1604_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec7940_1604_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec7940_1604_1_46 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))

@[reducible] noncomputable def ec7940_1604_1_49 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec7940_1604_1_51 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 16) (instOfNatNat (nat_lit 16))

@[reducible] noncomputable def ec7940_1604_1_60 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec7940_1604_1_69 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec7940_1604_1_103 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec7940_1604_1_107 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec7940_1604_1_115 :
    Real :=
  ec7940_1604_1_11 ec7940_1604_1_60

@[reducible] noncomputable def ec7940_1604_1_122 :
    Real :=
  ec7940_1604_1_11 ec7940_1604_1_40

@[reducible] noncomputable def ec7940_1604_1_125 :
    Real :=
  ec7940_1604_1_11 ec7940_1604_1_49

@[reducible] noncomputable def ec7940_1604_1_229 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec7940_1604_1_307 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec7940_1890_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec7940_1890_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 83199))

@[reducible] noncomputable def ec7940_1890_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec7940_1890_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec7940_1890_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec7940_1890_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec7940_1890_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 16) (instOfNatNat (nat_lit 16))

@[reducible] noncomputable def ec7940_1890_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec7940_1890_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec7940_1890_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec7940_1890_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))

@[reducible] noncomputable def ec7940_1890_1_37 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec7940_1890_1_49 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec7940_1890_1_50 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec7940_1890_1_55 :
    Real :=
  ec7940_1890_1_0 ec7940_1890_1_24

@[reducible] noncomputable def ec7940_1890_1_58 :
    Real :=
  ec7940_1890_1_0 ec7940_1890_1_21

@[reducible] noncomputable def ec7940_1890_1_59 :
    Real :=
  ec7940_1890_1_0 ec7940_1890_1_28

@[reducible] noncomputable def ec7940_1890_1_62 :
    Real :=
  ec7940_1890_1_0 ec7940_1890_1_19

@[reducible] noncomputable def ec7940_1890_1_81 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec7940_1890_1_82 :
    Nat → Nat → Nat :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))

@[reducible] noncomputable def ec7940_4696_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec7940_4696_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec7940_4696_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec7940_4696_1_7 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec7940_4696_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 849))

@[reducible] noncomputable def ec7940_4696_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec7940_4696_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec7940_4696_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec7940_4696_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec7940_4696_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec7940_4696_1_42 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec7940_4696_1_50 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec7940_4696_1_55 :
    Real :=
  ec7940_4696_1_0 ec7940_4696_1_18

@[reducible] noncomputable def ec7940_4696_1_56 :
    Real :=
  ec7940_4696_1_0 ec7940_4696_1_17

@[reducible] noncomputable def ec7940_4696_1_58 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec7940_4696_1_61 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec7940_4696_1_90 :
    Real → Real :=
  ec7940_4696_1_42 ec7940_4696_1_58

@[reducible] noncomputable def ec7940_4806_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec7940_4806_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

@[reducible] noncomputable def ec7940_4806_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 81))

@[reducible] noncomputable def ec7940_4806_1_7 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec7940_4806_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec7940_4806_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec7940_4806_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec7940_4806_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec7940_4806_1_27 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec7940_4806_1_47 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec7940_4806_1_49 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec7940_4806_1_53 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec7940_4806_1_54 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec7940_4806_1_55 :
    Real :=
  ec7940_4806_1_7 ec7940_4806_1_16

@[reducible] noncomputable def ec7940_4806_1_57 :
    Real :=
  ec7940_4806_1_7 ec7940_4806_1_17

@[reducible] noncomputable def ec7940_4806_1_59 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec7940_4806_1_95 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Frame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

@[reducible] noncomputable def ec76579_1706_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec76579_1706_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec76579_1706_1_43 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec76579_1811_1g1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 128255))

@[reducible] noncomputable def ec76579_1811_1g1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec76579_1811_1g1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2556461))

@[reducible] noncomputable def ec76579_1811_1g2_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec76579_1811_1g2_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec76579_1811_1g2_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 849))

@[reducible] noncomputable def ec76579_1811_1g2_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

namespace Frame

variable {p}

@[reducible] noncomputable def ec76579_4939_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec76579_4939_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec76579_4939_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec76579_4939_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

@[reducible] noncomputable def ec76579_4939_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2421))

@[reducible] noncomputable def ec76579_4939_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec76579_4939_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2293))

@[reducible] noncomputable def ec76579_5155_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2485))

@[reducible] noncomputable def ec76579_5155_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

@[reducible] noncomputable def ec76579_5155_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec76579_5155_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec76579_5155_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2037))

@[reducible] noncomputable def ec76579_5155_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec76579_5155_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

/-! ## Slope geometry -/

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Grid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock grid

We use a fan in the coordinate system (`ell`, `s`), cutting the half-plane
`ell > 0` into bins by time `s / ell`. The *end bins* cover the output sector;
a closed bin can only meet the sector interior if it's an end bin.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

def ramp (x : ℝ) : ℝ := Set.projIcc 0 1 zero_le_one x

@[reducible] noncomputable def ec20330_2932_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 74))

@[reducible] noncomputable def ec20330_2932_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec20330_2932_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec20330_2932_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec20330_2932_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec20330_2932_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19199))

@[reducible] noncomputable def ec20330_2932_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec20330_2932_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec20330_2932_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec20330_3365_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127743))

@[reducible] noncomputable def ec20330_3365_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2541325))

@[reducible] noncomputable def ec20330_3365_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Motion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Speed geometry: forward and backward invariants

In a transition from `P` to `R = Q + P`, letter momentum `Q` is in the bit sector or
extremely small. In particular, up to the one-step slack `δ`, it can only
* increase the horizontal coordinate,
* decrease `ell`, and
* increase `lag t` for `0 ≤ t ≤ 2`.

This monotonicity lets us bound trajectories both **forward** (from the anchor)
and **backward** (from the endpoint). Intersecting the two invariants pins `ell`
between `0.8` and `2`, and horizontal coordinate divided by `ell` between `L` and
`H`. Now the bins track this time near-exactly, so we can compare time displacement
with horizontal letter momentum locally.

Here we prove the estimates on the plane, for later transfer.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

namespace Frame

@[reducible] noncomputable def ec24571_2517_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 639))

@[reducible] noncomputable def ec24571_2517_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19549))

@[reducible] noncomputable def ec24571_2517_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec24571_2517_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

@[reducible] noncomputable def ec24571_2671_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7565823))

@[reducible] noncomputable def ec24571_2671_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 150865137))

@[reducible] noncomputable def ec24571_2671_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15103))

@[reducible] noncomputable def ec24571_2671_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec24571_2671_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 14335))

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Peel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Peel profile and fast-step inequality

The profile `h = 10 max(ell, 0)` guarantees end reads and is held on the letter
body. In Peel, if the source and destination times are separated, we need a bound
on `h` at the destination by a multiple of the length of the momentum move.
This follows directly from linear separation in clock coordinates — even for
the tail bins which are timestamped at the endpoints of our time interval.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

@[reducible] noncomputable def ec48090_2907_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4794849))

@[reducible] noncomputable def ec48090_2907_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 479))

@[reducible] noncomputable def ec48090_2907_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 240455))

@[reducible] noncomputable def ec48090_2907_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec48090_2907_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 455))

@[reducible] noncomputable def ec48090_2907_1_9 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec48090_2907_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec48090_2907_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec48090_2907_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec48090_2907_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec48090_2907_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def ec48090_2907_1_36 :
    Fintype (Fin ec48090_2907_1_28) :=
  Fin.fintype ec48090_2907_1_28

@[reducible] noncomputable def ec48090_2907_1_39 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec48090_2907_1_44 :
    Fin ec48090_2907_1_28 → Type :=
  fun (x : Fin ec48090_2907_1_28) ↦ Real

@[reducible] noncomputable def ec48090_2907_1_46 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec48090_2907_1_56 :
    Real :=
  ec48090_2907_1_9 ec48090_2907_1_20

@[reducible] noncomputable def ec48090_2907_1_77 :
    ENNReal :=
  @OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)

@[reducible] noncomputable def ec48090_2907_1_80 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec48090_2907_1_87 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec48090_2907_1_88 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec48090_3697_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec48090_3697_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9983))

@[reducible] noncomputable def ec48090_3697_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 999))

@[reducible] noncomputable def ec48090_3697_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8959))

@[reducible] noncomputable def ec48090_3697_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99704825))

@[reducible] noncomputable def ec48090_3697_1_12 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec48090_3697_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec48090_3697_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5000447))

@[reducible] noncomputable def ec48090_3697_1_28 :
    [self : HMul Real Real Real] → Real → Real → Real :=
  @HMul.hMul Real Real Real

@[reducible] noncomputable def ec48090_3697_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec48090_3697_1_38 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec48090_3697_1_39 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 40) (instOfNatNat (nat_lit 40))

@[reducible] noncomputable def ec48090_3697_1_40 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec48090_3697_1_44 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec48090_3697_1_48 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec48090_3697_1_51 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec48090_3697_1_65 :
    [@NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) ec48090_3697_1_40] → {i : Nat} → OfNat (Fin ec48090_3697_1_40) i :=
  @Fin.instOfNat ec48090_3697_1_40

@[reducible] noncomputable def ec48090_3697_1_72 :
    Fin ec48090_3697_1_40 → Type :=
  fun (x : Fin ec48090_3697_1_40) ↦ Real

@[reducible] noncomputable def ec48090_3697_1_73 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec48090_3697_1_74 :
    {i : Nat} → OfNat (Fin ec48090_3697_1_40) i :=
  @ec48090_3697_1_65 (by infer_instance)

@[reducible] noncomputable def ec48090_3697_1_75 :
    Real → Real → Real :=
  @ec48090_3697_1_28 (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec48090_3697_1_83 :
    (x : Nat) → [self : OfNat (Fin ec48090_3697_1_40) x] → Fin ec48090_3697_1_40 :=
  @OfNat.ofNat (Fin ec48090_3697_1_40)

@[reducible] noncomputable def ec48090_3697_1_89 :
    Real :=
  ec48090_3697_1_12 ec48090_3697_1_44

@[reducible] noncomputable def ec48090_3697_1_98 :
    [self : OfNat (Fin ec48090_3697_1_40) (nat_lit 0)] → Fin ec48090_3697_1_40 :=
  @ec48090_3697_1_83 (nat_lit 0)

@[reducible] noncomputable def ec48090_3697_1_101 :
    Real :=
  ec48090_3697_1_12 ec48090_3697_1_35

@[reducible] noncomputable def ec48090_3697_1_104 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec48090_3697_1_123 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec48090_3697_1_150 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec48090_3697_1_155 :
    {V : Type} → WithLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) V → V :=
  @WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1))

@[reducible] noncomputable def ec48090_3697_1_169 :
    Fin ec48090_3697_1_40 :=
  @ec48090_3697_1_98 (@ec48090_3697_1_74 (nat_lit 0))

@[reducible] noncomputable def ec48090_3697_1_170 :
    Fin ec48090_3697_1_40 :=
  @ec48090_3697_1_83 (nat_lit 1) (@ec48090_3697_1_74 (nat_lit 1))

@[reducible] noncomputable def ec48090_3697_1_181 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec48090_3697_1_184 :
    Real :=
  @OfNat.ofNat Real (nat_lit 20) (@instOfNatAtLeastTwo Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))

@[reducible] noncomputable def ec48090_3878_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec48090_3878_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3782911))

@[reducible] noncomputable def ec48090_3878_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec48090_3878_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7167))

@[reducible] noncomputable def ec48090_3878_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec48090_3878_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 75432865))

@[reducible] noncomputable def ec48090_3878_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7551))

@[reducible] noncomputable def ec48090_3878_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec48090_3878_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec48090_3878_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec48090_3878_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec48090_3878_1_40 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec48090_3878_1_51 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec48090_3878_1_58 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def ec48090_3878_1_65 :
    Real :=
  ec48090_3878_1_4 ec48090_3878_1_27

@[reducible] noncomputable def ec48090_3878_1_66 :
    Real :=
  ec48090_3878_1_4 ec48090_3878_1_24

@[reducible] noncomputable def ec48090_3878_1_70 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))

@[reducible] noncomputable def ec48090_3878_1_81 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec48090_3878_1_99 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec48090_3878_1_113 :
    Real :=
  @OfNat.ofNat Real (nat_lit 20) (@instOfNatAtLeastTwo Real (nat_lit 20) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 19) (instOfNatNat (nat_lit 19))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 18) (instOfNatNat (nat_lit 18))))))

@[reducible] noncomputable def ec48090_3878_1_117 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Estimates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Allowances for realizing a job

The anchor log-width is at most `B`. The low letters cost extra: we mark
them with a special log-width charge `η`. After running the expression
we want to be able to read off the saving from `m` pads (which incurred
no such charge), while controlling the overheads from splits, coefficients
and branching.

Running a formula needs a log-width allowance above that of its input.
`charge` computes the allowance from the mass and worst-case degrees.
All nodes count for degrees, not just those contributing to nonzero
coefficients, since even splitting a zero signal can produce nonzero pieces.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization

open Real

@[reducible] noncomputable def ec53995_1246_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec53995_1246_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 838860543))

@[reducible] noncomputable def ec53995_1334_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec53995_1334_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5887))

@[reducible] noncomputable def ec53995_1404_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec53995_1404_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 313599))

@[reducible] noncomputable def ec53995_1404_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec53995_1404_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec53995_1404_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 959))

@[reducible] noncomputable def ec53995_1404_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec53995_1717_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 422210))

@[reducible] noncomputable def ec53995_1717_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 29))

@[reducible] noncomputable def ec53995_1717_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec53995_1717_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

@[reducible] noncomputable def ec53995_1717_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25499))

@[reducible] noncomputable def ec53995_1717_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec53995_1717_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191999))

@[reducible] noncomputable def ec53995_1717_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31999))

@[reducible] noncomputable def ec53995_1717_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec53995_1717_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec53995_1717_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec53995_1717_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6118))

@[reducible] noncomputable def ec53995_1717_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 749))

variable (η : ℝ) {C : Type}

variable {η}

variable (η)

variable {η}

@[reducible] noncomputable def ec53995_4367_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2677))

@[reducible] noncomputable def ec53995_4367_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec53995_4549_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec53995_4549_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

@[reducible] noncomputable def ec53995_4549_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4304150))

@[reducible] noncomputable def ec53995_4549_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 126719))

@[reducible] noncomputable def ec53995_4549_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec53995_4549_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 543999))

@[reducible] noncomputable def ec53995_4549_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 313599))

@[reducible] noncomputable def ec53995_4549_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 62378))

@[reducible] noncomputable def ec53995_4549_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 799))

@[reducible] noncomputable def ec53995_4549_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24988))

@[reducible] noncomputable def ec53995_4549_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19199))

@[reducible] noncomputable def ec53995_4549_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1599))

@[reducible] noncomputable def ec53995_4549_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 556799))

@[reducible] noncomputable def ec53995_4549_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 624))

@[reducible] noncomputable def ec53995_4549_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2559))

@[reducible] noncomputable def ec53995_4549_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

@[reducible] noncomputable def ec53995_4549_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4473599))

@[reducible] noncomputable def ec53995_4549_1_42 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec53995_4549_1_43 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 479999))

@[reducible] noncomputable def ec53995_4549_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8191))

@[reducible] noncomputable def ec53995_4549_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec53995_4549_1_48 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1724240))

@[reducible] noncomputable def ec53995_4549_1_53 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec53995_4549_1_55 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec53995_4549_1_56 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1023))

@[reducible] noncomputable def ec53995_4549_1_58 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5))

@[reducible] noncomputable def ec53995_4549_1_59 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec53995_4838_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec53995_4838_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec53995_4838_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799))

@[reducible] noncomputable def ec53995_4838_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 313599))

@[reducible] noncomputable def ec53995_4838_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 819199))

@[reducible] noncomputable def ec53995_4838_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec53995_4838_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8191))

@[reducible] noncomputable def ec53995_4838_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec53995_4838_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec53995_4838_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Peel_Job
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Verification of Peel for one clock job

Given a realization over integer labels, the trace maps to a trace
in the target ring of Peel, and we apply `PeelGeom.peel_trace`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open scoped NumberField

@[reducible] noncomputable def ec57841_928_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec57841_928_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 383))

@[reducible] noncomputable def ec57841_928_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec57841_928_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec57841_928_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec57841_928_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))

@[reducible] noncomputable def ec57841_928_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))

@[reducible] noncomputable def ec57841_928_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec57841_928_1_58 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec57841_928_1_67 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec57841_928_1_104 :
    Real :=
  ec57841_928_1_0 ec57841_928_1_28

@[reducible] noncomputable def ec57841_928_1_209 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec57841_928_1_293 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Sizing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Many growth estimates use the `scl` tactic.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Real

variable {K : Type}
  [Field K]
  [NumberField K]

def slack (C m : ℕ) : ℕ := ⌈(log m) ^ (C + 5)⌉₊

@[reducible] noncomputable def ec11169_2319_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5242879))

@[reducible] noncomputable def ec11169_2319_1_1 :
    Nat → Nat → Prop :=
  @LE.le Nat instLENat

@[reducible] noncomputable def ec11169_2319_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 33554431))

@[reducible] noncomputable def ec11169_2319_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 23611832414348225019903))

@[reducible] noncomputable def ec11169_2319_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 196607))

@[reducible] noncomputable def ec11169_2319_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6710886399))

@[reducible] noncomputable def ec11169_2319_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 22517998136852479))

@[reducible] noncomputable def ec11169_2319_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 57042534399))

@[reducible] noncomputable def ec11169_2319_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 167772159))

@[reducible] noncomputable def ec11169_2319_1_17 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec11169_2319_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 124))

@[reducible] noncomputable def ec11169_2319_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec11169_2319_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec11169_2319_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec11169_2319_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 343597383679))

@[reducible] noncomputable def ec11169_2319_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

@[reducible] noncomputable def ec11169_2319_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2559))

@[reducible] noncomputable def ec11169_2319_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 22517998136852478))

@[reducible] noncomputable def ec11169_2319_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 68719476735))

@[reducible] noncomputable def ec11169_2319_1_36 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

@[reducible] noncomputable def ec11169_2319_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

@[reducible] noncomputable def ec11169_2319_1_50 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1717986918399))

@[reducible] noncomputable def ec11169_2319_1_53 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4194303))

@[reducible] noncomputable def ec11169_2319_1_55 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec11169_2319_1_58 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec11169_2560_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 171798691840099))

@[reducible] noncomputable def ec11169_2560_1_3 :
    Filter Real :=
  @Filter.atTop Real Real.instPreorder

@[reducible] noncomputable def ec11169_2560_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec11169_2560_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4999))

@[reducible] noncomputable def ec11169_2560_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec11169_2560_1_17 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec11169_2560_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec11169_2560_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 655359999))

@[reducible] noncomputable def ec11169_2560_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287999999))

@[reducible] noncomputable def ec11169_2560_1_36 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599))

@[reducible] noncomputable def ec11169_2560_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec11169_2560_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec11169_2560_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec11169_2560_1_42 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec11169_2560_1_43 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

@[reducible] noncomputable def ec11169_2560_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5242879999))

@[reducible] noncomputable def ec11169_2560_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

namespace Size

variable {C : ℕ}

section

variable {M : ℝ}

@[reducible] noncomputable def ec11169_3888_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec11169_3888_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec11169_3888_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1527193))

@[reducible] noncomputable def ec11169_3888_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 76671))

@[reducible] noncomputable def ec11169_4270_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319))

@[reducible] noncomputable def ec11169_4270_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec11169_4270_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1497599))

@[reducible] noncomputable def ec11169_4270_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec11169_4270_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5849))

@[reducible] noncomputable def ec11169_4270_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec11169_4270_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2621439))

@[reducible] noncomputable def ec11169_4270_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 249599))

@[reducible] noncomputable def ec11169_4270_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec11169_4270_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec11169_4270_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec11169_4874_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 596))

@[reducible] noncomputable def ec11169_4874_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 50815))

@[reducible] noncomputable def ec11169_4874_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 507257))

@[reducible] noncomputable def ec11169_4874_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25471))

@[reducible] noncomputable def ec11169_4874_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 152831))

@[reducible] noncomputable def ec11169_4874_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec11169_4874_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12671))

@[reducible] noncomputable def ec11169_4874_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 252513))

@[reducible] noncomputable def ec11169_4874_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 507065))

@[reducible] noncomputable def ec11169_4874_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1011837))

@[reducible] noncomputable def ec11169_4874_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec11169_4874_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec11169_4874_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

end

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Estimates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar estimates for accumulating digits

We use the manuscript's precision level at *each* index independently.
We don't need the additional reduction to just three circuits.
The tail is controlled directly: any polynomial in `log(k+log m)`
at depth `k = N - j ≥ 1` from the end
is absorbed by `c k + (log m)^(1/4)`, even leaving room for inexpensive
summation. We allow a bounded cumulative expenditure, charging both price
errors and log-width errors against the same `1/k^2` schedule.

`D` denotes the uniform digit size/error constant in `HasDigitCircuits`
(not a site). `Fits` says the width bounds can cover both initialization
and each step.

Asymptotic estimates here use the `scl` tactic from OAI.NumberTheory.Transcendence.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Real Filter

variable {K : Type} [Field K] [NumberField K]

@[reducible] noncomputable def ec81416_4772_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276774))

@[reducible] noncomputable def ec81416_4772_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec81416_4772_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec81416_4772_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 34359738367))

@[reducible] noncomputable def ec81416_4772_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec81416_4772_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287))

@[reducible] noncomputable def ec81416_4772_1_21 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec81416_4772_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

@[reducible] noncomputable def ec81416_4772_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec81416_4995_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec81416_4995_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 262127))

@[reducible] noncomputable def ec81416_4995_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26214399))

@[reducible] noncomputable def ec81416_4995_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec81416_4995_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 34358689791))

@[reducible] noncomputable def ec81416_4995_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26213974))

@[reducible] noncomputable def ec81416_4995_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 17179869179))

@[reducible] noncomputable def ec81416_4995_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 125829094))

@[reducible] noncomputable def ec81416_4995_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2359))

@[reducible] noncomputable def ec81416_4995_1_13 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec81416_4995_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 260095))

@[reducible] noncomputable def ec81416_4995_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 17179869183))

@[reducible] noncomputable def ec81416_4995_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 157439))

@[reducible] noncomputable def ec81416_4995_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048542))

@[reducible] noncomputable def ec81416_4995_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec81416_4995_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 314879))

@[reducible] noncomputable def ec81416_4995_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2097085))

@[reducible] noncomputable def ec81416_4995_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1179))

@[reducible] noncomputable def ec81416_4995_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5242879))

@[reducible] noncomputable def ec81416_4995_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 399))

@[reducible] noncomputable def ec81416_4995_1_43 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 316912649983270373804442910719))

@[reducible] noncomputable def ec81416_4995_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 27487345049599))

@[reducible] noncomputable def ec81416_4995_1_45 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

@[reducible] noncomputable def ec81416_4995_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec81416_4995_1_57 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec81416_4995_1_61 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 251658189))

@[reducible] noncomputable def ec81416_4995_1_63 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287))

@[reducible] noncomputable def ec81416_4995_1_66 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 639))

@[reducible] noncomputable def ec81416_4995_1_69 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec81416_4995_1_74 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec81416_4995_1_76 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 17178820607))

@[reducible] noncomputable def ec81416_4995_1_77 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec81416_4995_1_78 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 133169141))

@[reducible] noncomputable def ec81416_4995_1_79 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

@[reducible] noncomputable def ec81416_4995_1_80 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec81416_4995_1_81 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26213999))

@[reducible] noncomputable def ec81416_4995_1_82 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1310719))

@[reducible] noncomputable def ec81416_4995_1_84 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec81416_4995_1_86 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec81416_4995_1_89 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 66584570))

@[reducible] noncomputable def ec81416_5232_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec81416_5232_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec81416_5232_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 11468799))

@[reducible] noncomputable def ec81416_5232_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26212799))

@[reducible] noncomputable def ec81416_5232_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 83886079999))

@[reducible] noncomputable def ec81416_5232_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7378697629483820646399))

@[reducible] noncomputable def ec81416_5232_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 799))

@[reducible] noncomputable def ec81416_5232_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287))

@[reducible] noncomputable def ec81416_5232_1_23 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec81416_5232_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12025908428799))

@[reducible] noncomputable def ec81416_5232_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 112589990684262399))

@[reducible] noncomputable def ec81416_5232_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec81416_5232_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec81416_5232_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 788129934789836799))

@[reducible] noncomputable def ec81416_5232_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def ec81416_5232_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 399))

@[reducible] noncomputable def ec81416_5232_1_43 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

@[reducible] noncomputable def ec81416_5232_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec81416_5232_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26214399))

@[reducible] noncomputable def ec81416_6656_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 112589990684262399))

@[reducible] noncomputable def ec81416_6656_1_11 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec81416_6656_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1717986918399))

@[reducible] noncomputable def ec81416_6656_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

@[reducible] noncomputable def ec81416_6656_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107375820799))

@[reducible] noncomputable def ec81416_6656_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec81416_6903_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec81416_6903_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec81416_6903_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec81416_6903_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799))

@[reducible] noncomputable def ec81416_6903_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 53688729599))

@[reducible] noncomputable def ec81416_6903_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1717986918399))

@[reducible] noncomputable def ec81416_6903_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 819199))

@[reducible] noncomputable def ec81416_6903_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 56294995342131199))

@[reducible] noncomputable def ec81416_6903_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def ec81416_6903_1_26 :
    Filter Nat :=
  @Filter.atTop Nat Nat.instPreorder

@[reducible] noncomputable def ec81416_6903_1_27 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec81416_6903_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107377459199))

@[reducible] noncomputable def ec81416_6903_1_33 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec81416_6903_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 858993459199))

@[reducible] noncomputable def ec81416_6903_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

@[reducible] noncomputable def ec81416_6903_1_70 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec81416_6903_1_73 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def ec81416_6903_1_93 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec81416_6903_1_124 :
    Real → Real → Real :=
  fun (t : Real) ↦ ec81416_6903_1_93 t

@[reducible] noncomputable def ec81416_6903_1_129 :
    Real → Real → Real :=
  fun (r : Real) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) r

@[reducible] noncomputable def ec81416_6903_1_149 :
    Real → Real → Real :=
  @HPow.hPow Real Real Real (@instHPow Real Real Real.instPow)

@[reducible] noncomputable def ec81416_6903_1_151 :
    Real → Real → Real :=
  fun (v : Real) ↦ ec81416_6903_1_93 v

@[reducible] noncomputable def ec81416_6903_1_173 :
    Real → Real :=
  @Max.max Real Real.instMax ec81416_6903_1_73

@[reducible] noncomputable def ec81416_6903_1_204 :
    Real → Nat :=
  @Nat.floor Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing)

@[reducible] noncomputable def ec81416_6903_1_344 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec81416_6903_1_422 :
    Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec81416_6903_1_70 ec81416_6903_1_344

@[reducible] noncomputable def ec81416_6903_1_448 :
    Real → Real :=
  ec81416_6903_1_93 ec81416_6903_1_422

@[reducible] noncomputable def ec81416_6903_1_769 :
    Nat → Real :=
  fun (i : Nat) ↦ Real.log (ec81416_6903_1_27 i)

@[reducible] noncomputable def ec81416_6903_1_770 :
    Nat → Real :=
  fun (i : Nat) ↦ Real.sqrt (ec81416_6903_1_769 i)

@[reducible] noncomputable def ec81416_6903_1_779 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6903_1_173 (ec81416_6903_1_769 i)

@[reducible] noncomputable def ec81416_6903_1_794 :
    Nat → Real :=
  fun (i : Nat) ↦ Real.sqrt (ec81416_6903_1_770 i)

@[reducible] noncomputable def ec81416_6903_1_796 :
    Nat → Nat :=
  fun (i : Nat) ↦ ec81416_6903_1_204 (ec81416_6903_1_770 i)

@[reducible] noncomputable def ec81416_6903_1_798 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6903_1_173 (ec81416_6903_1_770 i)

@[reducible] noncomputable def ec81416_6903_1_804 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6903_1_27 (ec81416_6903_1_796 i)

@[reducible] noncomputable def ec81416_6903_1_805 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6903_1_149 (ec81416_6903_1_779 i) ec81416_6903_1_422

@[reducible] noncomputable def ec81416_6903_1_811 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6903_1_149 (ec81416_6903_1_798 i) ec81416_6903_1_422

@[reducible] noncomputable def ec81416_6903_1_812 :
    Real → Nat → Real :=
  fun (t : Real) (i : Nat) ↦ ec81416_6903_1_124 t (ec81416_6903_1_794 i)

@[reducible] noncomputable def ec81416_6903_1_819 :
    Real → Nat → Real :=
  fun (v : Real) (i : Nat) ↦ ec81416_6903_1_151 v (ec81416_6903_1_804 i)

@[reducible] noncomputable def ec81416_6903_1_827 :
    Real → Real → Nat → Real :=
  fun (r t : Real) (i : Nat) ↦ ec81416_6903_1_129 r (ec81416_6903_1_812 t i)

@[reducible] noncomputable def ec81416_6903_1_833 :
    Real → Nat → Real :=
  fun (t : Real) (i : Nat) ↦ ec81416_6903_1_124 t (ec81416_6903_1_811 i)

@[reducible] noncomputable def ec81416_6903_1_1302 :
    Real → Nat → Real :=
  fun (v : Real) (i : Nat) ↦ ec81416_6903_1_819 v i

@[reducible] noncomputable def ec81416_6903_1_1303 :
    Real → Real → Nat → Real :=
  fun (r t : Real) (i : Nat) ↦ ec81416_6903_1_827 r t i

@[reducible] noncomputable def ec81416_6903_1_1310 :
    Nat → Real :=
  fun (m : Nat) ↦ Real.sqrt (Real.log (ec81416_6903_1_27 m))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Marginal_WittInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation on Witt grids

For integer forms `L_i`, we simultaneously interpolate products of selectors
`∏ᵢ sel (a_i * L_i(y) - b_i)` (with arbitrary Witt-vector parameters).
For n>0 the selector is a cardinal polynomial: one at zero, vanishing
elsewhere on the q^n-grid. Multiplied by `q^c` the grid side is then large
enough to interpolate these products, since Witt operations in coordinates
are fixed polynomials.

We invoke `OAI.NumberTheory.Transcendence.Grid.eval_mvL_interp` for multivariate interpolation.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e n : ℕ} [Fact q.Prime]
local notation "W" => TruncatedWittVector q e

variable {R S F : Type} [CommRing R] [CommRing S] [Field F]

variable {A I : Type}

def coords (x : A → W F) (i : A × Fin e) : F :=
  (x i.1).coeff i.2

open MvPolynomial hiding map

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Measure_Unique
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bose measure uniqueness from hinges

For measures integrating every hinge at a positive threshold with prescribed
expectation (the Bose formula), we show equality by expressing compensated
exponentials (Taylor remainder after the affine part) as integrals of hinges.
This computes a compensated Fourier transform; second differences recover
ordinary Fourier transforms of the measures times a cosine weight.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {t : ℝ}

open Complex (I)
open scoped ComplexConjugate

def phase (x : ℝ) : ℂ := Complex.exp (x * I)
def compExp (x : ℝ) : ℂ := 1 + x * I - phase x
def half (x : ℝ) : ℂ := ∫ a in Ioi 0, phase a * ((x - a)⁺ : ℝ)

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_ProofPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Modeling a read

Suppose each of finitely many paths reads the same signal as a sum
of tapped summands; the summands are taken from a single finite
pool. We turn this data into a regular linear model. Each path is
assigned a pivot, namely the summand with lowest intercept, and
the model taps at this pivot placement the relation comparing
the path with a common reference path. For regularity we choose
the path with best pivot intercept as reference.

After extruding by all differences of summand placements with
negative intercept, each path gives a genuine tap read on
a convexified profile, as needed to apply the abstract insertion
bound. This part uses a direct toggle trick in place of geometric
reasoning on slope jumps.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/-! ## Geometry of a common tap -/

/-! ## Modeling by path relations -/

noncomputable def coeff (s : Finset Y) : Y → R := by
  classical
  exact fun y => if y ∈ s then 1 else 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Rescale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rescaling rows

Suppose we multiply each row variable by a nonzero scalar, and every
tap polynomial scales by some nonzero scalar too. The pressure is
unchanged if we

* act on the **weight** (not taps) by this row substitution,
* increase each pair intercept (rows and taps alike) by scale times
  the log absolute value of its scalar.

This follows from diagonal sector laws. We'll use it to implement the
marker charge calculation on paired rows.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L X : Type} [CommRing R] [Field K]

namespace Bose

def factor (c : X → K) (r : X →₀ ℕ) : K :=
  r.prod fun i n => c i ^ n

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Galois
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

end Instances

/-! ### Number fields inside `ℂ` -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_Wave
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gaussian and Hermite waves

For the real place calculations in Tate's thesis and the diagonal
restriction of Eisenstein series. The Fourier convention throughout
is the negative-sign one.
-/

section

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap ContDiff Real

namespace OAI.NumberTheory.Transcendence.Wave

theorem gaussian_decay {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r)^n * Real.exp (-a*r^2) ≤ C := by
  refine ⟨Real.exp ((n:ℝ)^2/(4*a)), (Real.exp_pos _).le, fun r hr => ?_⟩
  calc
    _ ≤ Real.exp r ^ n * Real.exp (-a*r^2) := by
      gcongr
      simpa [add_comm] using Real.add_one_le_exp r
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,
        le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((n:ℝ)-2*a*r)]

section
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : ℝ}

/-- Real Gaussian as Schwartz function. -/
def realSchwartz (ha : 0 < a) : 𝓢(E, ℝ) where
  toFun x := Real.exp (-a*‖x‖^2)
  smooth' := Real.contDiff_exp.comp
    (show Function.HasTemperateGrowth (fun x : E => -a*‖x‖^2) from by fun_prop).1
  decay' m n := by
    let f (x : E) := -a*‖x‖^2
    have ht : Function.HasTemperateGrowth f := by unfold f; fun_prop
    obtain ⟨k,D,hD,h⟩ := ht.norm_iteratedFDeriv_le_uniform n
    obtain ⟨C,hC,hc⟩ := gaussian_decay ha (m+k*n)
    refine ⟨C * n.factorial * (D+1)^n, fun x => ?_⟩
    calc
      _ ≤ (1+‖x‖)^m * (n.factorial * Real.exp (f x) * ((D+1)*(1+‖x‖)^k)^n) := by
        refine mul_le_mul (by gcongr; simp) ?_ (norm_nonneg _) (by positivity)
        refine norm_iteratedFDeriv_comp_le Real.contDiff_exp ht.1 (mod_cast le_top) x ?_ ?_
        · intro i hi
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
            Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
        · intro i hi hi'
          have h1 : 1 ≤ (D+1)*(1+‖x‖)^k :=
            one_le_mul_of_one_le_of_one_le (by simpa) (one_le_pow₀ (by simp))
          exact (h i hi' x).trans (le_trans (by gcongr; simp) (le_self_pow₀ h1 (by omega)))
      _ = ((1+‖x‖)^(m+k*n) * Real.exp (f x)) * n.factorial * (D+1)^n := by
        rw [pow_add, pow_mul, mul_pow (D+1)]
        ring
      _ ≤ _ := by gcongr; exact hc _ (norm_nonneg _)

/-- Gaussian as complex-valued Schwartz function. -/
def schwartz (ha : 0 < a) : 𝓢(E, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (realSchwartz E ha)

end

/-! ## A Hermite recursion

The same family works simultaneously for Fourier, Mellin and hyperbolic
orbit integrals. Use a monic recurrence at variance `a` so no square roots
enter.
-/

variable (k : ℕ)

section Fourier

open FourierTransform

def twist (b x : ℝ) := Complex.exp (((-2*π*x*b:ℝ):ℂ) * Complex.I)

end Fourier

/-! ## Mellin transform -/

open Set

end OAI.NumberTheory.Transcendence.Wave
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Hecke
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree-one prime series for Hecke characters

`hecke_hasResidues`, `hecke_residue`: the prime series with weight at
`p` given by the sum of Euler coefficients at primes of norm `p` times
`(p-1)/p² * log p` (exponent `1-s` on `p`, as in `HasResidues`) has
a simple-pole meromorphic continuation in `Re s > 1 / 2`. Its residues are
minus the orders of the Hecke L-function; in `Re s ≥ 1` these vanish
except for the trivial character at 1.

See `OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums` for the boundary analysis. We need
to reach inside the critical strip: on any closed half-plane of real
part `≥ 1 / 2 + 2ε` the correction for excluding higher degrees and
higher powers is dominated by a sum of `p⁻¹⁻²ᵋ`. The adjustment in
our prime series by `1 - 1/p` is another convergent correction.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter OAI.NumberTheory.Transcendence Arith
open scoped Topology Classical

variable {K : Type}
  [Field K]
  [NumberField K]

-- In Frobenius.CharacterSums notation: `L χ` is the Hecke L-function. At a finite
-- place, `d` is the Euler denominator `1 - x`, and `error` is the
-- correction (to subtract from its log derivative) for higher powers
-- or higher residue degree. These errors are summed over places above
-- each `p` into `term`, then over `p` into `E`. `res` is minus the
-- order of the L-function; `F_sum` supplies the Dirichlet series in
-- the right half-plane after error subtraction.

namespace HeckePrimeAux

section Error

-- A uniform lower bound for all the Euler denominators.
def lower : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))

end Error

end HeckePrimeAux

open HeckePrimeAux

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Round_Sampling
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Rounding smoothed excess for a finite separated sample. See manuscript lines 920–1011.

* Take a fine mesh on the log circle of circumference `B`, much finer than sample spacing.
* Choose one lift per mesh cell. Use probabilities suggested by `W`, so that a sample point
  with shifted log coordinate `y` in an inner window belongs to the chosen cells with
  probability at least `W y` up to a small Lipschitz error.
* We actually count membership in the **trimmed** cells. The mesh has been chosen to
  prevent simultaneous losses to boundary strips (in each period).
* With a fixed shift, each cell contributes at most the maximum sample weight. Use exponential
  moments to round the lift choices simultaneously for a net of shifts; this is only a loss
  logarithmic in the net size in the exponent of the concentration estimate.
* Transfer to all shifts by relaxing the trim.

The quantitative parameters differ slightly from the manuscript. In particular, our number
of cells will be closer to the sample size, so the crude score bound per cell already gives
the needed concentration (no extra argument for independence at spaced sample points).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset Real

variable {ι : Type*} {B R : ℝ} {N : ℕ}

/-! ## Periods available in the outer window -/

def periods (B R : ℝ) : Finset ℤ :=
  Icc ⌈-R / B⌉ ⌊(R - B) / B⌋

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Compose
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of binary splits along the fan

This is the recursive step of “A partition into angular sectors” in the
paper. Each leaf can pick a bin and the current value is already held on
all of that bin's required walls. Different leaves are even free to pick
the same bin; we add their values.
-/

noncomputable section

open NumberField Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

def loss (Q : ℝ) (d : ℕ) : ℝ := (2 ^ d - 1) / Q ^ 160
def growth (Q : ℝ) (d : ℕ) : ℝ := d * (1001 * log Q)

/-! ## The recursive step -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Pad
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A finite padding group for the integer split

Given a value `x` of log width at most `h`, write `x = rep g + (x - rep g)` for
each element `g` of a finite group `G`. The second piece still ranges in an
alphabet scarcely larger (in ratio) than `G`. Meanwhile
reducing the identity into `G` produces all two-share decompositions
of the reduction of `x`, each once.

This file isolates the lattice bounds of "An exact split in the integer lattice".
Our `Q` is taken sufficiently large depending on the field and serving also as
a size parameter, so we can use guards on the scale of `500 log Q` and use uniform bounds.
-/

noncomputable section

open NumberField Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

/-! ## The two alphabets -/

variable (K : Type) [Field K] [NumberField K]

abbrev Idx := Module.Free.ChooseBasisIndex ℤ (𝓞 K)

abbrev coord := (RingOfIntegers.basis K).equivFun

/-- Basis-coordinate reduction modulo `L`. -/
def reduce (L : ℕ) : 𝓞 K →+ (Idx K → ZMod L) where
  toFun x i := coord K x i
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

variable {K}

/-- Representatives with coordinates in `[0,L)` (for `L ≠ 0`). -/
def repr {L : ℕ} (g : Idx K → ZMod L) : 𝓞 K :=
  (coord K).symm (fun i => (g i).val)

/-! ## Parameters -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_ComparisonSector
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite reads in sectors

Lifting the baseline lower bound for a finite read up to pressures,
as used for `t:prules` part (3).
In one sector (from `n` copies with fixed degree totals) we perform the
`n` reads as a single vector read; the baseline therefore scales by `n`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I G ι : Type} [AddCommGroup G] [Finite ι]

abbrev batch (z : L → G) {n : ℕ} {D : Type} (l : (Fin n → L) × D) : Fin n → G :=
  z ∘ l.1

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_ComparisonTaper
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filling a deficit on a momentum shell

PL probe profiles dominating an affine read on one shell (with a strict margin),
tapered to zero outside a small neighborhood. Their integrated deficits converge
to the desired shell deficit. This will be used for `t:prules`, part (4).
-/

open Filter MeasureTheory Set OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

noncomputable section

variable {M q : ℝ}

/-- Cost of the narrow cutoff. -/
def distShell (q y : ℝ) : ℝ := max 0 (max (1 - y) (y - q))

/-- Uniformly bounded by `M` (when `M ≥ 0`); on the shell in our application this is
`max 0 (x + ε)`;
off it, this eventually vanishes. -/
def tapered (q M : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  max 0 (min (M - (2 * M + n) * distShell q y) (x + 1 / (n + 1)))

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the regular bins

* Bin count and width bounds.
* Open sector characterization.
* Negative and positive input bins.
-/

section
noncomputable section

open Set
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ}

@[reducible] noncomputable def ec5220_1133_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec5220_1133_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec5220_1133_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 657))

@[reducible] noncomputable def ec5220_1133_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec5220_1133_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec5220_1133_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec5220_1133_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec5220_1183_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1599))

@[reducible] noncomputable def ec5220_1183_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 21249))

@[reducible] noncomputable def ec5220_1183_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Construct_Pulse
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the filtered multiplication circuit

This proves the construction step of the pulse theorem
(`Construction`), using the integer split theorem.
See "The circuit" and t:born. We follow the algorithm and reason
compositionally about birth cost using `Birth.Can`. In particular,
the results of earlier steps are available at all later stages of
the construction.

Order:

* Set up budgets for log widths and birth errors.
* Derive vector fan and gap split rules (`Toolkit`).
* Construct a branch with small-width factor packets, then the
  two-branch multiplication step (`fork`).
* Iterate, bounding log widths linearly in degree times `log⁴ B`.

We need just two copies of the computation: lead and full (rather
than operating coefficientwise on polynomials). They are run as
a single circuit over the product ring. In particular, the two
have common geometry.
-/

noncomputable section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Build

/-!
### Budgets for the circuit construction

We use **integer** budgets for log widths: one unit is
`(log B)⁴ / 10`, enough to cover a split (fan or gap), a sum
over all bins, or a subtraction. This gives simple width
bookkeeping as we follow the pulse algorithm; ten units per
stage suffice.

Similarly `fee` is our unit for birth error, namely the allowance
for one gap split on a paired signal (`2n` scalars). A fee also
suffices for all fan splits of a branch. Thus a stage incurs
at most three fees.
-/

section

variable {q : ℕ}

variable {p}

namespace Room

@[reducible] noncomputable def _root_.ec51394_2693_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

@[reducible] noncomputable def _root_.ec51394_2693_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1535))

@[reducible] noncomputable def _root_.ec51394_2693_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def _root_.ec51394_2693_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec51394_2693_1_16 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec51394_2693_1_38 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec51394_2693_1_44 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec51394_2693_1_13)))

@[reducible] noncomputable def _root_.ec51394_2693_1_50 :
    Real :=
  @Inv.inv Real Real.instInv ec51394_2693_1_44

@[reducible] noncomputable def _root_.ec51394_2693_1_72 :
    Real :=
  ec51394_2693_1_38 ec51394_2693_1_44 ec51394_2693_1_13

@[reducible] noncomputable def _root_.ec51394_2794_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8191999))

@[reducible] noncomputable def _root_.ec51394_2794_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def _root_.ec51394_2794_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def _root_.ec51394_2794_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63999))

@[reducible] noncomputable def _root_.ec51394_2794_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

@[reducible] noncomputable def _root_.ec51394_2794_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255999))

@[reducible] noncomputable def _root_.ec51394_2794_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25599))

@[reducible] noncomputable def _root_.ec51394_2794_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 639))

@[reducible] noncomputable def _root_.ec51394_2794_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def _root_.ec51394_2794_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def _root_.ec51394_2794_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2559))

@[reducible] noncomputable def _root_.ec51394_2794_1_48 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def _root_.ec51394_2794_1_51 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec51394_2794_1_52 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

@[reducible] noncomputable def _root_.ec51394_2794_1_73 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def _root_.ec51394_2794_1_76 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec51394_2794_1_108 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def _root_.ec51394_2794_1_114 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def _root_.ec51394_2794_1_139 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec51394_2794_1_155 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec51394_2794_1_510 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec51394_2794_1_739 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec51394_2794_1_114)))

@[reducible] noncomputable def _root_.ec51394_2794_1_743 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10000) (@instOfNatAtLeastTwo Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))

@[reducible] noncomputable def _root_.ec51394_2794_1_773 :
    Real :=
  @Inv.inv Real Real.instInv ec51394_2794_1_739

@[reducible] noncomputable def _root_.ec51394_2794_1_924 :
    Real :=
  ec51394_2794_1_510 ec51394_2794_1_739 ec51394_2794_1_114

@[reducible] noncomputable def _root_.ec51394_2886_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 383))

@[reducible] noncomputable def _root_.ec51394_2886_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def _root_.ec51394_2886_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def _root_.ec51394_2886_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec51394_2886_1_20 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec51394_2886_1_27 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec51394_2886_1_42 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec51394_2886_1_47 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec51394_2886_1_14)))

@[reducible] noncomputable def _root_.ec51394_2886_1_51 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def _root_.ec51394_2886_1_54 :
    Real :=
  @Inv.inv Real Real.instInv ec51394_2886_1_47

@[reducible] noncomputable def _root_.ec51394_2886_1_69 :
    Real :=
  ec51394_2886_1_42 ec51394_2886_1_47 ec51394_2886_1_14

@[reducible] noncomputable def _root_.ec51394_3108_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1599))

@[reducible] noncomputable def _root_.ec51394_3108_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def _root_.ec51394_3108_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def _root_.ec51394_3108_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4095))

@[reducible] noncomputable def _root_.ec51394_3108_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def _root_.ec51394_3108_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2559))

@[reducible] noncomputable def _root_.ec51394_3108_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec51394_3108_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4799))

@[reducible] noncomputable def _root_.ec51394_3108_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 381) (instOfNatNat (nat_lit 381))

@[reducible] noncomputable def _root_.ec51394_3108_1_46 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def _root_.ec51394_3108_1_48 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec51394_3108_1_56 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec51394_3108_1_218 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec51394_3108_1_304 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec51394_3108_1_46)))

@[reducible] noncomputable def _root_.ec51394_3108_1_332 :
    Real :=
  @Inv.inv Real Real.instInv ec51394_3108_1_304

@[reducible] noncomputable def _root_.ec51394_3108_1_418 :
    Real :=
  ec51394_3108_1_218 ec51394_3108_1_304 ec51394_3108_1_46

@[reducible] noncomputable def _root_.ec51394_3226_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec51394_3226_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49150))

@[reducible] noncomputable def _root_.ec51394_3226_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383))

@[reducible] noncomputable def _root_.ec51394_3226_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def _root_.ec51394_3226_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec51394_3226_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def _root_.ec51394_3226_1_24 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec51394_3226_1_35 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec51394_3226_1_38 :
    Real :=
  ec51394_3226_1_0 ec51394_3226_1_17

@[reducible] noncomputable def _root_.ec51394_3226_1_57 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec51394_3226_1_65 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def _root_.ec51394_3226_1_69 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec51394_3226_1_12)))

@[reducible] noncomputable def _root_.ec51394_3226_1_73 :
    Real :=
  @Inv.inv Real Real.instInv ec51394_3226_1_69

@[reducible] noncomputable def _root_.ec51394_3226_1_82 :
    Nat → Real :=
  ec51394_3226_1_57 ec51394_3226_1_69

@[reducible] noncomputable def _root_.ec51394_3226_1_91 :
    Real :=
  ec51394_3226_1_82 ec51394_3226_1_13

@[reducible] noncomputable def _root_.ec51394_3226_1_92 :
    Real :=
  ec51394_3226_1_82 ec51394_3226_1_12

end Room

variable (p)

@[reducible] noncomputable def _root_.ec51394_3539_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def _root_.ec51394_3539_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 130495))

@[reducible] noncomputable def _root_.ec51394_3539_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def _root_.ec51394_3539_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 514233))

@[reducible] noncomputable def _root_.ec51394_3539_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 38719))

@[reducible] noncomputable def _root_.ec51394_3539_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1733117))

@[reducible] noncomputable def _root_.ec51394_3539_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def _root_.ec51394_3539_1_13 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def _root_.ec51394_3539_1_14 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec51394_3539_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec51394_3539_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def _root_.ec51394_3539_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def _root_.ec51394_3539_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 160) (instOfNatNat (nat_lit 160))

@[reducible] noncomputable def _root_.ec51394_3539_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 381) (instOfNatNat (nat_lit 381))

@[reducible] noncomputable def _root_.ec51394_3539_1_35 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec51394_3539_1_38 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec51394_3539_1_48 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec51394_3539_1_61 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def _root_.ec51394_3539_1_112 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec51394_3539_1_124 :
    Real → Real :=
  ec51394_3539_1_48 ec51394_3539_1_38

@[reducible] noncomputable def _root_.ec51394_3539_1_134 :
    Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec51394_3539_1_38

@[reducible] noncomputable def _root_.ec51394_3539_1_143 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def _root_.ec51394_3539_1_149 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec51394_3539_1_222 :
    Real :=
  ec51394_3539_1_112 ec51394_3539_1_149 ec51394_3539_1_35

@[reducible] noncomputable def _root_.ec51394_3667_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2495))

@[reducible] noncomputable def _root_.ec51394_3667_1_6 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def _root_.ec51394_3667_1_7 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec51394_3667_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec51394_3667_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32957))

@[reducible] noncomputable def _root_.ec51394_3667_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def _root_.ec51394_3667_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 120) (instOfNatNat (nat_lit 120))

@[reducible] noncomputable def _root_.ec51394_3667_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec51394_3667_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def _root_.ec51394_3667_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def _root_.ec51394_3667_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 160) (instOfNatNat (nat_lit 160))

@[reducible] noncomputable def _root_.ec51394_3667_1_28 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec51394_3667_1_42 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec51394_3667_1_48 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def _root_.ec51394_3667_1_70 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec51394_3667_1_85 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec51394_3667_1_25 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def _root_.ec51394_3667_1_91 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec51394_3667_1_92 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec51394_3667_1_22 (@Nat.instNeZeroSucc ec51394_3667_1_25)))

@[reducible] noncomputable def _root_.ec51394_3667_1_111 :
    Real :=
  ec51394_3667_1_70 ec51394_3667_1_91 ec51394_3667_1_19

end

variable {q : ℕ}
  {K : Type}
  [Field K]
variable {n : ℕ}
  {E : Type}

/-! ### Split rules on vectors -/

@[reducible] noncomputable def _root_.ec51394_7750_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3926149))

@[reducible] noncomputable def _root_.ec51394_7750_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec51394_7750_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 295615))

@[reducible] noncomputable def _root_.ec51394_7750_1_7 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec51394_7750_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def _root_.ec51394_7750_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 381) (instOfNatNat (nat_lit 381))

@[reducible] noncomputable def _root_.ec51394_7750_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec51394_7750_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def _root_.ec51394_7750_1_21 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec51394_7750_1_35 :
    Real :=
  ec51394_7750_1_7 ec51394_7750_1_19

@[reducible] noncomputable def _root_.ec51394_7750_1_53 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec51394_7750_1_64 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec51394_7750_1_100 :
    Real :=
  ec51394_7750_1_53 ec51394_7750_1_64 ec51394_7750_1_17

@[reducible] noncomputable def _root_.ec51394_8020_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 79935))

@[reducible] noncomputable def _root_.ec51394_8020_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1061649))

@[reducible] noncomputable def _root_.ec51394_8020_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def _root_.ec51394_8020_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def _root_.ec51394_8020_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec51394_8020_1_16 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec51394_8020_1_27 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec51394_8020_1_34 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec51394_8020_1_61 :
    Real :=
  ec51394_8020_1_27 ec51394_8020_1_34 ec51394_8020_1_11

/-! ### One branch -/

/-! ### Two-branch step and iteration

The loop invariant alternates between two types of prefixes:
`CanRun s d` after a gap split at stage `d`, and
`CanEnd s d` after following that by a fork (stage `d+1`).

After a gap split we keep as live variables the initial lower packet `a`
and the latest upper packet `v`. After a fork, `a` and its output.
All other packets needed for the certificate can be quantified
existentially. Thus we do not have to relate internal variables of the
computation between different states.
-/

end Build

open Build

@[reducible] noncomputable def _root_.ec51394_17079_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4249149))

@[reducible] noncomputable def _root_.ec51394_17079_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec51394_17079_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319935))

@[reducible] noncomputable def _root_.ec51394_17079_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def _root_.ec51394_17079_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec51394_17079_1_14 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec51394_17079_1_27 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec51394_17079_1_34 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec51394_17079_1_63 :
    Real :=
  ec51394_17079_1_27 ec51394_17079_1_34 ec51394_17079_1_11

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Fraction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the horizontal fraction test

For separated bins the ratio used in Definition t:retention is stable:
if some triple in the bins is good, every other triple satisfies the
same estimate with twice the tolerance. As a consequence, when two
input momenta in those sectors (also allowing very small inputs) sum to a
momentum in the retained output sector, each factor receives nearly the
desired horizontal momentum. We give an absolute error estimate when the
total horizontal momentum is bounded.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin

variable {q : ℕ}
  {n : ℕ}
  {a b c : ℝ}

@[reducible] noncomputable def ec9403_2955_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1215))

@[reducible] noncomputable def ec9403_2955_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec9403_2955_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16053))

@[reducible] noncomputable def ec9403_2955_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec9403_4037_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec9403_4037_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec9403_4037_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1940517))

@[reducible] noncomputable def ec9403_4037_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 146111))

@[reducible] noncomputable def ec9403_4037_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 37567))

@[reducible] noncomputable def ec9403_4037_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec9403_4037_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 498941))

@[reducible] noncomputable def ec9403_4037_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec9403_4037_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec9403_5590_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 785))

@[reducible] noncomputable def ec9403_5590_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1471))

@[reducible] noncomputable def ec9403_5590_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19517))

@[reducible] noncomputable def ec9403_5590_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec9403_5590_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec9403_5590_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec9403_5590_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Mirror
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mirror sites in the pulse
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open scoped Classical

@[reducible] noncomputable def ec14636_1774_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec14636_1774_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 47039))

@[reducible] noncomputable def ec14636_1774_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 624749))

@[reducible] noncomputable def ec14636_1937_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7999))

@[reducible] noncomputable def ec14636_1937_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec14636_1937_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 106249))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Support
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Support estimates for the pulse cells

The common and input walls, the especially large support needed for
controllers, and gap-wall bounds separating packets at small support.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open scoped Classical

variable {q : ℕ}

/-! ### Gap separation -/

variable {P}

@[reducible] noncomputable def ec9761_2956_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 849))

@[reducible] noncomputable def ec9761_2956_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec9761_2956_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec9761_3869_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2122417))

@[reducible] noncomputable def ec9761_3869_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 159807))

@[reducible] noncomputable def ec9761_3869_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Wall
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fan walls

For sufficiently positive horizontal coordinate, small support at a wall
forces membership in the open sector, hence walls for all other bins have
large support.
Here we apply the pin estimate to two wall profiles; their arguments need
not separately be away from the origin.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ}

@[reducible] noncomputable def ec52440_971_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2122449))

@[reducible] noncomputable def ec52440_971_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 159807))

@[reducible] noncomputable def ec52440_971_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_LowBand
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The low-digit window

Across powers up to degree k=m we will stay near horizontal
momentum 1/k per degree. The regularity assumptions on the scale
data ensure the low input gets a tag throughout the window.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ}

variable {f : ℝ}

@[reducible] noncomputable def ec75964_1196_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def ec75964_1196_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec75964_1196_1_11 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec75964_1196_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec75964_1196_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec75964_1196_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2485))

@[reducible] noncomputable def ec75964_1196_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

@[reducible] noncomputable def ec75964_1196_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec75964_1196_1_41 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec75964_1196_1_51 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec75964_1196_1_84 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec75964_1438_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec75964_1438_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2421))

@[reducible] noncomputable def ec75964_1438_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def ec75964_1438_1_6 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec75964_1438_1_9 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec75964_1438_1_16 :
    Nat → Real :=
  fun (h : Nat) ↦ ec75964_1438_1_9 h

@[reducible] noncomputable def ec75964_1438_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec75964_1438_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec75964_1438_1_30 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec75964_1438_1_35 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec75964_1438_1_40 :
    Real :=
  ec75964_1438_1_9 ec75964_1438_1_21

@[reducible] noncomputable def ec75964_1438_1_53 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec75964_2427_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec75964_2427_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 198))

@[reducible] noncomputable def ec75964_2427_1_6 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec75964_2427_1_9 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec75964_2427_1_11 :
    [self : HMul Real Real Real] → Real → Real → Real :=
  @HMul.hMul Real Real Real

@[reducible] noncomputable def ec75964_2427_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec75964_2427_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec75964_2427_1_17 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec75964_2427_1_22 :
    Real → Real → Real :=
  @ec75964_2427_1_11 (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec75964_2427_1_37 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Potential
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Convex potential and probe windows

`potential i` is the target of probe-depth propagation at degree `i`,
as in (t:depth). The target is only on the band (the band of a window
chosen for depth propagation here) where the normalized horizontal
momentum is in a trimmed subinterval of [1,q].

This file sets up the target and proves the numerical properties used
to propagate depth through multiplication, permutations, etc.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ}

@[reducible] noncomputable def ec62705_1375_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3993))

@[reducible] noncomputable def ec62705_1375_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319))

@[reducible] noncomputable def ec62705_1375_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Budget
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two costs: integrands and pointwise comparison

This follows t:sat, with the extra input wall W(−T,−1) used to simplify
accounting. Our taper lies inside the band. The conditioning probe bill,
reflected and scaled, thus lies inside the q-adic shell. The available
`depth` on b should cover both this bill and a secant `gain` on the aperture.
We put the gain in only on the inner band. There the output probe, when
scaled to c(1+σ), can get its full depth transmitted to b by transferred
depth for o−b. Later we will compare costs in order to charge for this
transmission.

Pointwise on the shell:

```
  completion deficit + reflected bill + gain ≤ major
```

where `major` is homogeneous, with angular integral close to that of
the mirror integrand (r−s on 0 < s < r). Thus, combined with a mirror
lower bound on the copy cost, this should require payment for (almost)
the integral of the gain.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ}

/-!
## The horizontal probing profile

We taper ψ to zero *inside* the trim budget, both on the conditioning probe
and on the output probe. In particular the conditioning probe is supported
on the exact horizontal band [1,q].
-/

section

variable {a s : ℝ}

@[reducible] noncomputable def ec87525_2831_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec87525_2831_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2293))

end

/-! ## The conditioning bill -/

/-! ## The shell, available depth and completion deficit -/

/-! ## Elementary facts -/

/-! ## Pointwise comparison -/

/-! ## Pieces for certifying the depth -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Accounting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integration for the two-cost comparison

We change variables (vertical reflection and scaling) so that the
conditioning cost cancels against part of the saving on the
completion side, and integrate a homogeneous majorant for their
sum plus the gain. This implements the crucial D₀ cancellation in
the manuscript without needing a symbol for D₀.

Use the two-cost comparison to get a lower bound for E(c(1+σ)). An affine
line which goes through this bound and the upper bound for E(c) also gives
a lower bound further right, by convexity.
-/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ}

/-!
## Majorant estimate

The majorant only needs two errors relative to mirror data, near the
vertical and the diagonal. The latter costs O(c²): this precision is
possible because the excess here is itself O(c).
-/

/-! ## Cancellation and gain -/

/-! ## Combining -/

/-! ## Price secant -/

@[reducible] noncomputable def ec73359_12287_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec73359_12287_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 102399))

@[reducible] noncomputable def ec73359_12287_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec73359_12287_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63999))

@[reducible] noncomputable def ec73359_12287_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 38399))

@[reducible] noncomputable def ec73359_12287_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec73359_12287_1_18 :
    Nat → Real :=
  fun (q : Nat) ↦ @Nat.cast Real Real.instNatCast q

@[reducible] noncomputable def ec73359_12287_1_30 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec73359_12287_1_31 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec73359_12287_1_38 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec73359_12287_1_46 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec73359_12287_1_61 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec73359_12287_1_110 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec73359_12287_1_132 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc ec73359_12287_1_30)))

@[reducible] noncomputable def ec73359_12287_1_134 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec73359_12287_1_136 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec73359_12287_1_138 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec73359_12287_1_30 (@Nat.instNeZeroSucc ec73359_12287_1_38)))

@[reducible] noncomputable def ec73359_12287_1_139 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec73359_12287_1_38 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec73359_12287_1_151 :
    Nat → Real :=
  fun (q : Nat) ↦ ec73359_12287_1_110 (ec73359_12287_1_18 q) ec73359_12287_1_30

@[reducible] noncomputable def ec73359_12287_1_155 :
    Real :=
  ec73359_12287_1_0 ec73359_12287_1_132

@[reducible] noncomputable def ec73359_12287_1_198 :
    Nat → Real :=
  fun (q : Nat) ↦ ec73359_12287_1_61 ec73359_12287_1_138 (ec73359_12287_1_18 q)

@[reducible] noncomputable def ec73359_12287_1_225 :
    Real :=
  ec73359_12287_1_110 ec73359_12287_1_136 ec73359_12287_1_31

@[reducible] noncomputable def ec73359_12287_1_230 :
    Nat → Real → Real :=
  fun (q : Nat) ↦ ec73359_12287_1_61 (ec73359_12287_1_198 q)

@[reducible] noncomputable def ec73359_12287_1_253 :
    Nat → Real :=
  fun (q : Nat) ↦ ec73359_12287_1_230 q ec73359_12287_1_46

@[reducible] noncomputable def ec73359_12287_1_264 :
    Nat → Real :=
  fun (q : Nat) ↦ ec73359_12287_1_61 ec73359_12287_1_134 (ec73359_12287_1_151 q)

@[reducible] noncomputable def ec73359_12445_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3199))

@[reducible] noncomputable def ec73359_12445_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5872019199))

@[reducible] noncomputable def ec73359_12445_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 419430399))

@[reducible] noncomputable def ec73359_12445_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 799))

@[reducible] noncomputable def ec73359_12445_1_14 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec73359_12445_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 399))

@[reducible] noncomputable def ec73359_12445_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec73359_12445_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 975999))

@[reducible] noncomputable def ec73359_12445_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec73359_12445_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec73359_12445_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec73359_12445_1_28 :
    Nat → Real :=
  fun (q : Nat) ↦ @Nat.cast Real Real.instNatCast q

@[reducible] noncomputable def ec73359_12445_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec73359_12445_1_43 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))

@[reducible] noncomputable def ec73359_12445_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def ec73359_12445_1_46 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec73359_12445_1_47 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec73359_12445_1_48 :
    Nat → Real :=
  fun (q : Nat) ↦ Real.log (ec73359_12445_1_28 q)

@[reducible] noncomputable def ec73359_12445_1_55 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 110) (instOfNatNat (nat_lit 110))

@[reducible] noncomputable def ec73359_12445_1_58 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec73359_12445_1_81 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec73359_12445_1_93 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec73359_12445_1_124 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def ec73359_12445_1_160 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec73359_12445_1_193 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec73359_12445_1_195 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec73359_12445_1_202 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc ec73359_12445_1_47)))

@[reducible] noncomputable def ec73359_12445_1_204 :
    Real :=
  @OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))

@[reducible] noncomputable def ec73359_12445_1_220 :
    Real :=
  ec73359_12445_1_14 ec73359_12445_1_202

@[reducible] noncomputable def ec73359_12445_1_256 :
    Real → Real :=
  ec73359_12445_1_81 ec73359_12445_1_204

@[reducible] noncomputable def ec73359_12445_1_272 :
    Nat → Real :=
  fun (q : Nat) ↦ ec73359_12445_1_81 ec73359_12445_1_195 (ec73359_12445_1_28 q)

@[reducible] noncomputable def ec73359_12445_1_301 :
    Real :=
  ec73359_12445_1_160 ec73359_12445_1_193 ec73359_12445_1_34

@[reducible] noncomputable def ec73359_13280_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 419430399))

@[reducible] noncomputable def ec73359_13280_1_6 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec73359_13280_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24746387199))

@[reducible] noncomputable def ec73359_13280_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def ec73359_13280_1_15 :
    Nat → Real :=
  fun (q : Nat) ↦ @Nat.cast Real Real.instNatCast q

@[reducible] noncomputable def ec73359_13280_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec73359_13280_1_24 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec73359_13280_1_29 :
    Nat → Real :=
  fun (q : Nat) ↦ Real.log (ec73359_13280_1_15 q)

@[reducible] noncomputable def ec73359_13280_1_39 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec73359_13280_1_59 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec73359_13280_1_91 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec73359_13280_1_103 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec73359_13280_1_106 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def ec73359_13280_1_126 :
    Nat → Real :=
  fun (q : Nat) ↦ ec73359_13280_1_59 ec73359_13280_1_106 (ec73359_13280_1_15 q)

@[reducible] noncomputable def ec73359_13280_1_137 :
    Real :=
  ec73359_13280_1_91 ec73359_13280_1_103 ec73359_13280_1_24

@[reducible] noncomputable def ec73359_14636_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1208925819614629174706175))

@[reducible] noncomputable def ec73359_14636_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551615))

@[reducible] noncomputable def ec73359_14636_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 71326623357263121307664383))

@[reducible] noncomputable def ec73359_14636_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec73359_14636_1_12 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec73359_14636_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec73359_14636_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec73359_14636_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 45) (instOfNatNat (nat_lit 45))

@[reducible] noncomputable def ec73359_14636_1_37 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec73359_14636_1_45 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec73359_14636_1_147 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec73359_14636_1_197 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec73359_14636_1_265 :
    Real :=
  ec73359_14636_1_147 ec73359_14636_1_197 ec73359_14636_1_37

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Extract
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packet structure of a high seed

Extraction from the last fork. See "Geometry of the last multiplication".
-/

noncomputable section

/-! ## Numerical clock geometry -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ}

@[reducible] noncomputable def _root_.ec4519_1151_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def _root_.ec4519_1151_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 53503))

@[reducible] noncomputable def _root_.ec4519_1151_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 709749))

@[reducible] noncomputable def _root_.ec4519_1151_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))

@[reducible] noncomputable def _root_.ec4519_1151_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec4519_1151_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec4519_1151_1_38 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec4519_1151_1_55 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec4519_1151_1_60 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def _root_.ec4519_1151_1_64 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def _root_.ec4519_1151_1_66 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec4519_1151_1_67 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def _root_.ec4519_1151_1_82 :
    Real :=
  ec4519_1151_1_55 ec4519_1151_1_66 ec4519_1151_1_18

@[reducible] noncomputable def _root_.ec4519_1231_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 57279))

@[reducible] noncomputable def _root_.ec4519_1231_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 760749))

@[reducible] noncomputable def _root_.ec4519_1231_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def _root_.ec4519_1231_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))

@[reducible] noncomputable def _root_.ec4519_1231_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec4519_1231_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2000) (instOfNatNat (nat_lit 2000))

@[reducible] noncomputable def _root_.ec4519_1231_1_16 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec4519_1231_1_28 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec4519_1231_1_33 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec4519_1231_1_62 :
    Real :=
  ec4519_1231_1_28 ec4519_1231_1_33 ec4519_1231_1_11

@[reducible] noncomputable def _root_.ec4519_1313_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 46399))

@[reducible] noncomputable def _root_.ec4519_1313_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 616249))

@[reducible] noncomputable def _root_.ec4519_1313_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def _root_.ec4519_1313_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))

@[reducible] noncomputable def _root_.ec4519_1313_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def _root_.ec4519_1313_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5000) (instOfNatNat (nat_lit 5000))

@[reducible] noncomputable def _root_.ec4519_1313_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec4519_1313_1_17 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec4519_1313_1_28 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec4519_1313_1_33 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec4519_1313_1_58 :
    Real :=
  ec4519_1313_1_28 ec4519_1313_1_33 ec4519_1313_1_13

@[reducible] noncomputable def _root_.ec4519_1690_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1407))

@[reducible] noncomputable def _root_.ec4519_1690_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 22))

@[reducible] noncomputable def _root_.ec4519_1690_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def _root_.ec4519_1690_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def _root_.ec4519_1690_1_9 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def _root_.ec4519_1690_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19165))

@[reducible] noncomputable def _root_.ec4519_1690_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19421))

@[reducible] noncomputable def _root_.ec4519_1690_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5887))

@[reducible] noncomputable def _root_.ec4519_1690_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec4519_1690_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))

@[reducible] noncomputable def _root_.ec4519_1690_1_29 :
    Real → Real → Prop :=
  @LE.le Real (@Preorder.toLE Real Real.instPreorder)

@[reducible] noncomputable def _root_.ec4519_1690_1_34 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec4519_1690_1_48 :
    Real → Real → Real :=
  @HSub.hSub Real Real Real (@instHSub Real Real.instSub)

@[reducible] noncomputable def _root_.ec4519_1690_1_55 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec4519_1690_1_69 :
    Real → Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))

@[reducible] noncomputable def _root_.ec4519_1690_1_97 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec4519_1690_1_100 :
    Real → Real :=
  ec4519_1690_1_55 ec4519_1690_1_34

@[reducible] noncomputable def _root_.ec4519_1690_1_105 :
    Real → Real :=
  ec4519_1690_1_48 ec4519_1690_1_34

@[reducible] noncomputable def _root_.ec4519_1690_1_111 :
    Real → Real :=
  ec4519_1690_1_69 ec4519_1690_1_34

@[reducible] noncomputable def _root_.ec4519_1690_1_129 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def _root_.ec4519_1690_1_130 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec4519_1690_1_133 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def _root_.ec4519_1690_1_163 :
    Real → Real :=
  ec4519_1690_1_55 ec4519_1690_1_129

@[reducible] noncomputable def _root_.ec4519_1690_1_212 :
    Real :=
  ec4519_1690_1_97 ec4519_1690_1_130 ec4519_1690_1_23

variable {p}

namespace Bin

@[reducible] noncomputable def _root_.ec4519_2161_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319))

@[reducible] noncomputable def _root_.ec4519_2161_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4249))

@[reducible] noncomputable def _root_.ec4519_2161_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def _root_.ec4519_2161_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))

@[reducible] noncomputable def _root_.ec4519_2161_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec4519_2161_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 130) (instOfNatNat (nat_lit 130))

@[reducible] noncomputable def _root_.ec4519_2161_1_15 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec4519_2161_1_29 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec4519_2161_1_35 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec4519_2161_1_62 :
    Real :=
  ec4519_2161_1_29 ec4519_2161_1_35 ec4519_2161_1_11

@[reducible] noncomputable def _root_.ec4519_2720_1_0 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def _root_.ec4519_2720_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 41649))

@[reducible] noncomputable def _root_.ec4519_2720_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3071))

@[reducible] noncomputable def _root_.ec4519_2720_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def _root_.ec4519_2720_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec4519_2720_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 250) (instOfNatNat (nat_lit 250))

@[reducible] noncomputable def _root_.ec4519_2720_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec4519_2720_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def _root_.ec4519_2720_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def _root_.ec4519_2720_1_30 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec4519_2720_1_36 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec4519_2720_1_57 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec4519_2720_1_62 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def _root_.ec4519_2720_1_64 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def _root_.ec4519_2720_1_67 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec4519_2720_1_79 :
    Real :=
  ec4519_2720_1_57 ec4519_2720_1_67 ec4519_2720_1_16

@[reducible] noncomputable def _root_.ec4519_2930_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4249))

@[reducible] noncomputable def _root_.ec4519_2930_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319))

@[reducible] noncomputable def _root_.ec4519_2930_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def _root_.ec4519_2930_1_5 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def _root_.ec4519_2930_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))

@[reducible] noncomputable def _root_.ec4519_2930_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))

@[reducible] noncomputable def _root_.ec4519_2930_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec4519_2930_1_18 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec4519_2930_1_30 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec4519_2930_1_34 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec4519_2930_1_56 :
    Real :=
  ec4519_2930_1_30 ec4519_2930_1_34 ec4519_2930_1_13

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

/-! ## Packet certificates -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type}
  [Field K]
  [NumberField K]
  {q m n C : ℕ}
variable {E : Type}

namespace Extract

@[reducible] noncomputable def _root_.ec4519_4562_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec4519_4562_1_3 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec4519_4562_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 103615))

@[reducible] noncomputable def _root_.ec4519_4562_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1376085))

@[reducible] noncomputable def _root_.ec4519_4562_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2000) (instOfNatNat (nat_lit 2000))

@[reducible] noncomputable def _root_.ec4519_4562_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def _root_.ec4519_4562_1_14 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec4519_4562_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 381) (instOfNatNat (nat_lit 381))

@[reducible] noncomputable def _root_.ec4519_4562_1_18 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec4519_4562_1_29 :
    Real :=
  ec4519_4562_1_3 ec4519_4562_1_13

@[reducible] noncomputable def _root_.ec4519_4562_1_40 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec4519_4562_1_48 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec4519_4562_1_64 :
    Real :=
  ec4519_4562_1_40 ec4519_4562_1_48 ec4519_4562_1_14

@[reducible] noncomputable def _root_.ec4519_4721_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 54847))

@[reducible] noncomputable def _root_.ec4519_4721_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 728385))

@[reducible] noncomputable def _root_.ec4519_4721_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def _root_.ec4519_4721_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec4519_4721_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec4519_4721_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec4519_4721_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 381) (instOfNatNat (nat_lit 381))

@[reducible] noncomputable def _root_.ec4519_4721_1_16 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2000) (instOfNatNat (nat_lit 2000))

@[reducible] noncomputable def _root_.ec4519_4721_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def _root_.ec4519_4721_1_23 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec4519_4721_1_26 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec4519_4721_1_30 :
    Nat → Nat → Nat :=
  @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)

@[reducible] noncomputable def _root_.ec4519_4721_1_32 :
    Real :=
  ec4519_4721_1_5 ec4519_4721_1_17

@[reducible] noncomputable def _root_.ec4519_4721_1_42 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec4519_4721_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def _root_.ec4519_4721_1_61 :
    Real :=
  ec4519_4721_1_42 ec4519_4721_1_49 ec4519_4721_1_12

section Projection

open Filter

variable {k : Type}
  [Field k]

@[reducible] noncomputable def _root_.ec4519_5863_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 67108863))

@[reducible] noncomputable def _root_.ec4519_5863_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def _root_.ec4519_5863_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def _root_.ec4519_5863_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def _root_.ec4519_5863_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec4519_5863_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

@[reducible] noncomputable def _root_.ec4519_5863_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def _root_.ec4519_5863_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec4519_5863_1_28 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def _root_.ec4519_5863_1_34 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec4519_5863_1_42 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec4519_5863_1_169 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec4519_5863_1_28 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def _root_.ec4519_5863_1_170 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc ec4519_5863_1_22)))

@[reducible] noncomputable def _root_.ec4519_5863_1_171 :
    Real :=
  @OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec4519_5863_1_22 (@Nat.instNeZeroSucc ec4519_5863_1_28)))

@[reducible] noncomputable def _root_.ec4519_5863_1_175 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def _root_.ec4519_5863_1_180 :
    Real :=
  @Inv.inv Real Real.instInv ec4519_5863_1_170

@[reducible] noncomputable def _root_.ec4519_5863_1_230 :
    Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec4519_5863_1_171 ec4519_5863_1_170

@[reducible] noncomputable def _root_.ec4519_5863_1_231 :
    Real :=
  ec4519_5863_1_42 ec4519_5863_1_171 ec4519_5863_1_180

end Projection

end Extract

open Extract

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Localize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Localize a high seed's first factors

Re-split each distinct shared first factor, separately in each lane.
For estimates we can simply fix a sufficiently large, polynomial, fan
parameter; the width after this step only has to be polylog in multiplicity
(note we don't change the observable, whose width must remain polylog
in **precision**).
-/

noncomputable section

/-!
## Fan for re-splitting a seed's first packet

Its middle bin isolates the open sector containing the original angle.
This serves the same purpose as the fan in "Localizing the bits" (line 8317);
the two sector cuts suffice since we also cut first along the vertical.
-/

/-!
## Separating anchor and output

Purely planar obstruction to a contribution from the discard pieces when re-splitting a
seed's bit packet, as in the argument immediately after (a:bitanchor). We measure separation
by a multiple of the linear functional `Iy.lo * s - r`, avoiding slope division in the
addition step.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
open OAI.NumberTheory.Transcendence.Tensor

variable {q M : ℝ}

@[reducible] noncomputable def ec57982_3315_1_4 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec57982_3315_1_12 :
    Real → Real :=
  fun (M : Real) ↦ ec57982_3315_1_4 M

@[reducible] noncomputable def ec57982_3315_1_15 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec57982_3315_1_21 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec57982_3315_1_27 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec57982_3315_1_52 :
    Real → Real :=
  ec57982_3315_1_27 ec57982_3315_1_21

@[reducible] noncomputable def ec57982_3315_1_56 :
    Real → Real :=
  fun (M : Real) ↦ ec57982_3315_1_52 (ec57982_3315_1_12 M)

@[reducible] noncomputable def ec57982_3315_1_58 :
    Real → Real :=
  fun (M : Real) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M ec57982_3315_1_15

@[reducible] noncomputable def ec57982_3315_1_61 :
    Real :=
  @OfNat.ofNat Real (nat_lit 500) (@instOfNatAtLeastTwo Real (nat_lit 500) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 499) (instOfNatNat (nat_lit 499))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 498) (instOfNatNat (nat_lit 498))))))

@[reducible] noncomputable def ec57982_3315_1_62 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec57982_3315_1_64 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec57982_3315_1_73 :
    Real → Real :=
  fun (q : Real) ↦ ec57982_3315_1_27 ec57982_3315_1_62 q

@[reducible] noncomputable def ec57982_3315_1_74 :
    Real → Real :=
  fun (q : Real) ↦ ec57982_3315_1_27 ec57982_3315_1_64 q

@[reducible] noncomputable def ec57982_3315_1_80 :
    Real → Real :=
  fun (q : Real) ↦ ec57982_3315_1_4 (ec57982_3315_1_74 q)

@[reducible] noncomputable def ec57982_3315_1_100 :
    Real → Real :=
  fun (q : Real) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec57982_3315_1_21 (ec57982_3315_1_74 q)

@[reducible] noncomputable def ec57982_3315_1_101 :
    Real → Real :=
  fun (q : Real) ↦ ec57982_3315_1_52 (ec57982_3315_1_80 q)

@[reducible] noncomputable def ec57982_3632_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 17849))

@[reducible] noncomputable def ec57982_3632_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2549))

@[reducible] noncomputable def ec57982_3632_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec57982_3632_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec57982_3632_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1791))

@[reducible] noncomputable def ec57982_3632_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec57982_3632_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec57982_3632_1_23 :
    Real → Real :=
  @abs Real Real.lattice Real.instAddGroup

@[reducible] noncomputable def ec57982_3632_1_34 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec57982_3632_1_41 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec57982_3632_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec57982_3632_1_49 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec57982_3632_1_57 :
    Fintype (Fin ec57982_3632_1_42) :=
  Fin.fintype ec57982_3632_1_42

@[reducible] noncomputable def ec57982_3632_1_73 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec57982_3632_1_81 :
    (x : Nat) → [self : OfNat (Fin ec57982_3632_1_42) x] → Fin ec57982_3632_1_42 :=
  @OfNat.ofNat (Fin ec57982_3632_1_42)

@[reducible] noncomputable def ec57982_3632_1_84 :
    Fin ec57982_3632_1_42 → Type :=
  fun (x : Fin ec57982_3632_1_42) ↦ Real

@[reducible] noncomputable def ec57982_3632_1_145 :
    ENNReal :=
  @OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)

@[reducible] noncomputable def ec57982_3632_1_146 :
    {i : Nat} → OfNat (Fin ec57982_3632_1_42) i :=
  @Fin.instOfNat ec57982_3632_1_42 (@Nat.instNeZeroSucc ec57982_3632_1_41)

@[reducible] noncomputable def ec57982_3632_1_150 :
    Real → Nat → Real :=
  fun (M : Real) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) M

@[reducible] noncomputable def ec57982_3632_1_173 :
    Real → Real :=
  fun (M : Real) ↦ ec57982_3632_1_150 M ec57982_3632_1_34

@[reducible] noncomputable def ec57982_3632_1_174 :
    Real → Real :=
  fun (M : Real) ↦ ec57982_3632_1_150 M ec57982_3632_1_42

@[reducible] noncomputable def ec57982_3632_1_185 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))

@[reducible] noncomputable def ec57982_3632_1_187 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec57982_3632_1_41 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec57982_3632_1_195 :
    Fin ec57982_3632_1_42 :=
  @ec57982_3632_1_81 (nat_lit 0) (@ec57982_3632_1_146 (nat_lit 0))

@[reducible] noncomputable def ec57982_3632_1_217 :
    Real → Real → Real :=
  fun (M : Real) ↦ ec57982_3632_1_73 (ec57982_3632_1_174 M)

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple

/-!
## Re-splitting preserves the seed's geometric payload

The localized first factor uses only the middle piece. This is safe because the product
of any discarded piece with the anchor has spectrum missing all endpoints, by separation
(`pass_mul_y`). Cf. (a:bitanchor).
-/

/-!
## Precision for re-splitting

Numerical bounds used to strengthen a high seed's wall.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open Filter

@[reducible] noncomputable def ec57982_10032_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

@[reducible] noncomputable def ec57982_10032_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec57982_10032_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1919))

@[reducible] noncomputable def ec57982_10032_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 94446609070457407668222))

@[reducible] noncomputable def ec57982_10032_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 41838182399))

@[reducible] noncomputable def ec57982_10032_1_20 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def ec57982_10032_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 59))

@[reducible] noncomputable def ec57982_10032_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 429496729599))

@[reducible] noncomputable def ec57982_10032_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1835007))

@[reducible] noncomputable def ec57982_10032_1_33 :
    Real → Real :=
  @Inv.inv Real Real.instInv

@[reducible] noncomputable def ec57982_10032_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 68719476735))

@[reducible] noncomputable def ec57982_10032_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 78643199))

@[reducible] noncomputable def ec57982_10032_1_42 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec57982_10032_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec57982_10032_1_45 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 14))

@[reducible] noncomputable def ec57982_10032_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 58))

@[reducible] noncomputable def ec57982_10032_1_48 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4123168604159))

@[reducible] noncomputable def ec57982_10032_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec57982_10032_1_50 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 39321599))

@[reducible] noncomputable def ec57982_10032_1_55 :
    Filter Nat :=
  @Filter.atTop Nat Nat.instPreorder

@[reducible] noncomputable def ec57982_10032_1_56 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 327679))

@[reducible] noncomputable def ec57982_10032_1_57 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec57982_10032_1_61 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 74))

@[reducible] noncomputable def ec57982_10032_1_64 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def ec57982_10032_1_67 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 257698037759))

@[reducible] noncomputable def ec57982_10032_1_68 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 49))

@[reducible] noncomputable def ec57982_10032_1_70 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec57982_10032_1_71 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2097151))

@[reducible] noncomputable def ec57982_10032_1_77 :
    Real → Real → Prop :=
  fun (threshold : Real) ↦ ec57982_10032_1_20 threshold

@[reducible] noncomputable def ec57982_10032_1_78 :
    Nat → Real :=
  fun (C : Nat) ↦ ec57982_10032_1_57 C

@[reducible] noncomputable def ec57982_10032_1_82 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))

@[reducible] noncomputable def ec57982_10032_1_94 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec57982_10032_1_117 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec57982_10032_1_120 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec57982_10032_1_138 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec57982_10032_1_151 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec57982_10032_1_180 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec57982_10032_1_186 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def ec57982_10032_1_261 :
    Real :=
  ec57982_10032_1_57 ec57982_10032_1_138

@[reducible] noncomputable def ec57982_10032_1_291 :
    Real :=
  ec57982_10032_1_57 ec57982_10032_1_82

@[reducible] noncomputable def ec57982_10032_1_293 :
    Nat → Prop :=
  @LE.le Nat instLENat ec57982_10032_1_138

@[reducible] noncomputable def ec57982_10032_1_341 :
    Real → Prop :=
  ec57982_10032_1_20 ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_483 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ ec57982_10032_1_180 (ec57982_10032_1_78 C)

@[reducible] noncomputable def ec57982_10032_1_546 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec57982_10032_1_616 :
    Real → Real :=
  ec57982_10032_1_180 ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_619 :
    Nat → Nat :=
  fun (C : Nat) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) C ec57982_10032_1_82

@[reducible] noncomputable def ec57982_10032_1_652 :
    Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_690 :
    Nat → Real :=
  fun (C : Nat) ↦ ec57982_10032_1_57 (ec57982_10032_1_619 C)

@[reducible] noncomputable def ec57982_10032_1_708 :
    Nat → Real :=
  fun (C : Nat) ↦ ec57982_10032_1_483 C ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_756 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec57982_10032_1_138 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec57982_10032_1_761 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10000) (@instOfNatAtLeastTwo Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))

@[reducible] noncomputable def ec57982_10032_1_825 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ ec57982_10032_1_180 (ec57982_10032_1_690 C)

@[reducible] noncomputable def ec57982_10032_1_922 :
    Real → Real :=
  ec57982_10032_1_180 ec57982_10032_1_761

@[reducible] noncomputable def ec57982_10032_1_989 :
    Nat → Real :=
  fun (C : Nat) ↦ ec57982_10032_1_825 C ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_1881 :
    Nat → Real :=
  fun (m : Nat) ↦ Real.log (ec57982_10032_1_57 m)

@[reducible] noncomputable def ec57982_10032_1_1882 :
    Nat → Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_546 (ec57982_10032_1_57 m)

@[reducible] noncomputable def ec57982_10032_1_1888 :
    Nat → Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_546 (ec57982_10032_1_1881 m)

@[reducible] noncomputable def ec57982_10032_1_1889 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1882 m C

@[reducible] noncomputable def ec57982_10032_1_1891 :
    Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_1882 m ec57982_10032_1_120

@[reducible] noncomputable def ec57982_10032_1_1901 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1888 m C

@[reducible] noncomputable def ec57982_10032_1_1906 :
    Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_652 (ec57982_10032_1_1891 m)

@[reducible] noncomputable def ec57982_10032_1_1907 :
    Nat → Nat → Real → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_180 (ec57982_10032_1_1889 C m)

@[reducible] noncomputable def ec57982_10032_1_1911 :
    Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_33 (ec57982_10032_1_1891 m)

@[reducible] noncomputable def ec57982_10032_1_1915 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1888 m (ec57982_10032_1_619 C)

@[reducible] noncomputable def ec57982_10032_1_1932 :
    Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_616 (ec57982_10032_1_1911 m)

@[reducible] noncomputable def ec57982_10032_1_1937 :
    Nat → Nat → Real → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_186 (ec57982_10032_1_1901 C m)

@[reducible] noncomputable def ec57982_10032_1_1948 :
    Nat → Nat → Real → Prop :=
  fun (C m : Nat) ↦ ec57982_10032_1_20 (ec57982_10032_1_1901 C m)

@[reducible] noncomputable def ec57982_10032_1_1955 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_180 (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)

@[reducible] noncomputable def ec57982_10032_1_2018 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_546 (ec57982_10032_1_1955 C m) ec57982_10032_1_94

@[reducible] noncomputable def ec57982_10032_1_2036 :
    Nat → Nat → Real → Prop :=
  fun (C m : Nat) ↦ ec57982_10032_1_20 (ec57982_10032_1_2018 C m)

@[reducible] noncomputable def ec57982_10032_1_2099 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_180 (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)

@[reducible] noncomputable def ec57982_10032_1_2128 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_33 (ec57982_10032_1_2099 C m)

@[reducible] noncomputable def ec57982_10032_1_2132 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ Real.log (ec57982_10032_1_2099 C m)

@[reducible] noncomputable def ec57982_10032_1_2140 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_652 (ec57982_10032_1_2099 C m)

@[reducible] noncomputable def ec57982_10032_1_2167 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_616 (ec57982_10032_1_2128 C m)

@[reducible] noncomputable def ec57982_10032_1_2173 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_546 (ec57982_10032_1_2132 C m) ec57982_10032_1_117

@[reducible] noncomputable def ec57982_10032_1_2198 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_922 (ec57982_10032_1_2173 C m)

@[reducible] noncomputable def ec57982_10032_1_2217 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1907 C m (ec57982_10032_1_2140 C m)

@[reducible] noncomputable def ec57982_10032_1_2267 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1937 C m (ec57982_10032_1_2198 C m)

@[reducible] noncomputable def ec57982_10032_1_2455 :
    Nat → Real → Nat → Real → Prop :=
  fun (C : Nat) (threshold : Real) (m : Nat) (B : Real) ↦ And (ec57982_10032_1_341 B) (And (ec57982_10032_1_77 threshold B) (And (ec57982_10032_1_2036 C m B) (And (ec57982_10032_1_1948 C m B) (And (ec57982_10032_1_20 (ec57982_10032_1_1937 C m (ec57982_10032_1_922 (ec57982_10032_1_546 (Real.log B) ec57982_10032_1_117))) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_1907 C m (ec57982_10032_1_652 B)) (ec57982_10032_1_1906 m))))))

@[reducible] noncomputable def ec57982_10032_1_2917 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2099 C m

@[reducible] noncomputable def ec57982_10032_1_2990 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2018 C m

@[reducible] noncomputable def ec57982_10032_1_2993 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2099 C m

@[reducible] noncomputable def ec57982_10032_1_3048 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2099 C m

@[reducible] noncomputable def ec57982_10032_1_3060 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2099 C m

@[reducible] noncomputable def ec57982_10032_1_3117 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1901 C m

@[reducible] noncomputable def ec57982_10032_1_3137 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2217 C m

@[reducible] noncomputable def ec57982_10032_1_3146 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1901 C m

@[reducible] noncomputable def ec57982_10032_1_3162 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2198 C m

@[reducible] noncomputable def ec57982_10032_1_3222 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1915 C m

@[reducible] noncomputable def ec57982_10032_1_3252 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2173 C m

@[reducible] noncomputable def ec57982_10032_1_3258 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2267 C m

@[reducible] noncomputable def ec57982_10032_1_3314 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3162 C m

@[reducible] noncomputable def ec57982_10032_1_3372 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3258 C m

@[reducible] noncomputable def ec57982_10032_1_3389 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3222 C m

@[reducible] noncomputable def ec57982_10032_1_3417 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3222 C m

@[reducible] noncomputable def ec57982_10032_1_3419 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3252 C m

@[reducible] noncomputable def ec57982_10032_1_3426 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3162 C m

@[reducible] noncomputable def ec57982_10032_1_3430 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3258 C m

@[reducible] noncomputable def ec57982_10032_1_3441 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3146 C m

@[reducible] noncomputable def ec57982_10032_1_3453 :
    Nat → Real :=
  fun (m : Nat) ↦ Real.log (ec57982_10032_1_57 m)

@[reducible] noncomputable def ec57982_10032_1_3454 :
    Nat → Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_546 (ec57982_10032_1_57 m)

@[reducible] noncomputable def ec57982_10032_1_3455 :
    Nat → Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_546 (ec57982_10032_1_3453 m)

@[reducible] noncomputable def ec57982_10032_1_3456 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3454 m C

@[reducible] noncomputable def ec57982_10032_1_3457 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3455 m C

@[reducible] noncomputable def ec57982_10032_1_3458 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3456 C m

@[reducible] noncomputable def ec57982_10032_1_3459 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3457 C m

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

/-! ## Production of localized seeds -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

variable {q : ℕ}

variable {l}
  {i j : ℕ}

@[reducible] noncomputable def ec95076_2965_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def ec95076_2965_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2533))

@[reducible] noncomputable def ec95076_2965_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec95076_3109_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def ec95076_3109_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2565))

@[reducible] noncomputable def ec95076_3109_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec95076_4471_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 849))

@[reducible] noncomputable def ec95076_4471_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

/-! ### The degree-zero controller -/

@[reducible] noncomputable def ec95076_9675_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec95076_9675_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec95076_9675_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec95076_10076_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 318741))

@[reducible] noncomputable def ec95076_10076_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 23999))

@[reducible] noncomputable def ec95076_10076_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec95076_10076_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551615))

@[reducible] noncomputable def ec95076_10076_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec95076_10076_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec95076_10076_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec95076_10212_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec95076_10212_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 382783))

@[reducible] noncomputable def ec95076_10212_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5083849))

@[reducible] noncomputable def ec95076_10372_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec95076_10372_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1274133))

@[reducible] noncomputable def ec95076_10372_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 95935))

@[reducible] noncomputable def ec95076_11837_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3071))

@[reducible] noncomputable def ec95076_11837_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec95076_11837_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 40137))

@[reducible] noncomputable def ec95076_11931_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def ec95076_11931_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2517))

@[reducible] noncomputable def ec95076_11931_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec95076_12065_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def ec95076_12065_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551615))

@[reducible] noncomputable def ec95076_12065_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec95076_12065_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 785))

@[reducible] noncomputable def ec95076_12065_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec95076_12065_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec95076_12065_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def ec95076_12065_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

variable {q : ℕ}

variable {l}
  {i j : ℕ}

@[reducible] noncomputable def ec64359_1088_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 849))

@[reducible] noncomputable def ec64359_1088_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec64359_1344_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319))

@[reducible] noncomputable def ec64359_1344_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4217))

@[reducible] noncomputable def ec64359_1344_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec64359_2062_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def ec64359_2062_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec64359_2062_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2485))

@[reducible] noncomputable def ec64359_2281_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def ec64359_2281_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec64359_2281_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2517))

@[reducible] noncomputable def ec64359_2281_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319))

@[reducible] noncomputable def ec64359_2281_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4121))

@[reducible] noncomputable def ec64359_2281_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec64359_2281_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def ec64359_3263_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 319))

@[reducible] noncomputable def ec64359_3263_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4249))

@[reducible] noncomputable def ec64359_3263_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec64359_4088_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def ec64359_4088_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5821))

@[reducible] noncomputable def ec64359_4088_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767999))

@[reducible] noncomputable def ec64359_4088_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 383))

@[reducible] noncomputable def ec64359_4088_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 703))

@[reducible] noncomputable def ec64359_4088_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 108799999))

@[reducible] noncomputable def ec64359_4088_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2421))

@[reducible] noncomputable def ec64359_4088_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16383999))

@[reducible] noncomputable def ec64359_4088_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107751423))

@[reducible] noncomputable def ec64359_4088_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8191999))

@[reducible] noncomputable def ec64359_4088_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec64359_4088_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec64359_4088_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec64359_4088_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 108734463))

@[reducible] noncomputable def ec64359_4088_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107685887))

@[reducible] noncomputable def ec64359_4088_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127999))

@[reducible] noncomputable def ec64359_4088_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131071))

@[reducible] noncomputable def ec64359_4088_1_42 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec64359_4088_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def ec64359_4088_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def ec64359_4088_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2357))

@[reducible] noncomputable def ec64359_4088_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Multiply
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The filtered multiplication identity

For a fixed pair of input bins the product of the representatives is
congruent to the sum of representatives over retained packets (the heart
of Lemma t:transfer).

We include even the pairs with an unaccepted input bin. The localization
argument handles all pairs uniformly; a pair of possible shallow points
automatically qualifies for acceptance, and moreover retention of an
output bin at their sum, by the zone fraction geometry.

This gives localization to a region where we can patch in an argument
using the exact genuine-vector identity. There we reason by high depth
rather than just affine depth plus precision. In particular we take
advantage of the wider strips for remainders.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

variable {q : ℕ}
  {E : Type}
  {n : ℕ}

variable {i : ℕ}

@[reducible] noncomputable def ec2407_2229_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1061649))

@[reducible] noncomputable def ec2407_2229_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 79935))

@[reducible] noncomputable def ec2407_2229_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Boost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frobenius and the boost

The exponent in the power computation is a power of q, so *before*
passing to the quotient we have an exact identity: the power of a
representative plus that of the remainder recovers the genuine
signal. (No Frobenius fixed-point property on general
formal vectors is needed.) We check depth after this rewrite on the
contact set of the tangent, then take the finite maximum.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

variable {q : ℕ}
  {E : Type}
  {n : ℕ}

@[reducible] noncomputable def ec90730_1983_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2549))

@[reducible] noncomputable def ec90730_1983_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 191))

@[reducible] noncomputable def ec90730_1983_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec90730_1983_1_9 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec90730_1983_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec90730_1983_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def ec90730_1983_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec90730_1983_1_16 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec90730_1983_1_30 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def ec90730_1983_1_37 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec90730_1983_1_59 :
    Real :=
  ec90730_1983_1_30 ec90730_1983_1_37 ec90730_1983_1_12

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Zeta_RiemannReal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Real nonvanishing for the Riemann zeta function

We use fractional parts in place of the alternating series. By partial summation
and analytic continuation,
`(s-1)ζ(s) = s * (1 + (1-s) * ∫_{1}^{∞} t^{-s-1} {t} dt)` for `Re(s)>0`,
using the removable value on the left at `s=1`.
Compare also the real-variable calculation at 1 in
`Mathlib.NumberTheory.Harmonic.ZetaAsymp`.
-/

noncomputable section

open Complex Filter Set Asymptotics Topology MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {s : ℂ}

def integrand (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-s - 1) * (t - ⌊t⌋₊)

def remainder (s : ℂ) := ∫ t in Ioi 1, integrand s t

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.Perceptron_Cascade_PoissonWeightedTotal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
@[fun_prop] lemma measurable_measure_restrict {S : Type*} [MeasurableSpace S]
    {E : Set S} (hE : MeasurableSet E) : Measurable (fun η : Measure S => η.restrict E) := by
  apply Measure.measurable_of_measurable_coe
  intro t ht
  simp only [Measure.restrict_apply ht]
  exact Measure.measurable_coe (ht.inter hE)

end SphericalPerceptronFreeEnergy

end

end OAI
end

section
-- module Solutions.OAIQ846ER.Perceptron_Cascade_WeightedTotalBiasedLaw
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped RealInnerProductSpace MatrixOrder
open TopologicalSpace
open scoped Polynomial
open scoped ContDiff

@[reducible] def CascadeVisitShape : ℕ → Type
  | 0 => ℕ
  | n+1 => List (CascadeVisitShape n)

end SphericalPerceptronFreeEnergy

end

end OAI
end

section
-- module Solutions.OAIQ846ER.Perceptron_Variational_FocusedShapeProbability
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy

@[reducible] def DecoratedCascade (S : Type) [MeasurableSpace S] : ℕ → MeasCat
  | 0 => MeasCat.of Unit
  | n+1 => MeasCat.of (Measure (ℝ×(S×DecoratedCascade S n)))

instance decoratedCascadeNonempty (S : Type) [MeasurableSpace S] (n : ℕ) :
    Nonempty (DecoratedCascade S n) := by
  cases n with
  | zero => exact ⟨()⟩
  | succ n => exact ⟨(0 : Measure (ℝ×(S×DecoratedCascade S n)))⟩

end SphericalPerceptronFreeEnergy

end

end OAI
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_SegmentAdditivity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adding a segment to a polytope

The homogeneous-flat part of the flat diagonal law glues together translated
vertex lists along the direction of a segment. Intersecting submodularity
controls the price of every successive translate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

def translates (S : Finset E) (v : E) : ℕ → Finset E
  | 0 => S
  | n + 1 => S ∪ (translates S v n + {v})

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_MinkowskiDensity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From triangle support density to the homogeneous flat diagonal law

Subtracting Gaussian mean width from the price leaves a function unchanged by
addition of triangles. Every linear combination of triangle support functions is
the difference of support functions of two finite Minkowski sums of triangles.
The Lipschitz bound in the support norm then determines the price on every
polytope.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Metric MeasureTheory ProbabilityTheory Filter
open scoped Pointwise Classical Topology

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def InvariantUnder (D : (S : Finset E) → S.Nonempty → ℝ)
    (P : Finset E) (hP : P.Nonempty) : Prop :=
  ∀ (S : Finset E) (hS : S.Nonempty), D (S + P) (hS.add hP) = D S hS

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Geometry_Transference
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_PadicLogarithms_Log_Approximation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approaching one by balanced powers

Any nonzero Cp element has a positive power that, rebalanced by a
power of p, lies as close as desired to one. By density and the
ultra inequality, it suffices to treat elements of finite extensions,
where the claim follows from compactness of the shell of norms from
one to p.
-/

namespace PadicComplex
namespace LogTheory

/-- Approximation by balanced powers. -/
@[expose] def Approximation (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (x : K), x ≠ 0 →
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : K) ^ z - 1‖ < r

end LogTheory

end PadicComplex
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorHeight_Powers
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Shared_Compound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSLArithmetic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: arithmetic

Derived rules for integer-valued and natural-valued signals. Intermediate
`Low` form tracks a shared derivation of a whole low segment. This allows
iterated sums without intermediate size assumptions: only the final result
needs a bound.

Uses `Int.testBit` (rooted in the natural binary API) throughout, with a
ripple step on `Int.bit`; raw finite words and signed values are linked too.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {w k l m : ℕ}
  {n : ℕ}

namespace Low

variable {x y : σ → ℤ}

def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)

end Low

/-! ### Signed arithmetic -/

/-! ### Naturals -/

/-! ### Unsigned words -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSLRealize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskBasic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary disk calculus and joining port maps
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Signed area -/

/-! ## Flow identities -/

/-! ## Change of names -/

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/

section Join

variable {I : Type}
  {V B : I → Type}
  (φ : Sigma B → Sigma B)
  (hinv : Function.Involutive φ)

def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j

end Join

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Near
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar approximation modulo even integers

For the two-phase numerical diagonal in the crossing obstruction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Closeness modulo 2 with given absolute error. -/
def Near (ε x y : ℝ) : Prop :=
  ∃ z : ℤ, |x - y - 2*z| ≤ ε

def err (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹

@[simp] theorem err_zero : err 0 = 1 := by simp [err]

namespace Near

variable {ε δ x y z : ℝ}

@[symm] theorem symm (h : Near ε x y) : Near ε y x := by
  obtain ⟨i,hi⟩ := h
  refine ⟨-i, ?_⟩
  rw [Int.cast_neg, show y-x-2* -(i:ℝ) = -(x-y-2*i) by linarith, abs_neg]
  exact hi

end Near

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchCrossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The crossing rule

Interface from tree-like spectral comparison to the diagonal argument.
`CrossingRule` would asymptotically resolve a pair of crossing wires to
non-crossing wires, preserving maximum port load, up to modular and absolute
error. `NoCrossing` asserts the failure of that rule.

This four-terminal replacement is the modular analogue of the one in
Section "The four-point condition and planar tree decompositions" of
OpenAI, *Exponential approximate stabilizer rank and Pauli tests for
product states*. For the modular wire comparison cf. the Wire Templates
lemma and its use in OpenAI, *Robust Euclidean Tensor Costs and Coefficient
Lower Bounds for Arithmetic Circuits*.
-/

section

noncomputable section

open Filter

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Crossing

/-- Colors of a wire of bit width `w`. -/
abbrev Label (w : ℕ) := Fin (2 ^ w)

/-- A local array at one terminal, meeting internal wires of widths `u` and `v`. -/
abbrev Table (w u v : ℕ) := Label w → Label u → Label v → ℤ

/-- One summand of a wire replacement. -/
structure Term (w : ℕ) where
  u : ℕ
  v : ℕ
  width : u + v ≤ w
  t₁ : Table w u v
  t₂ : Table w u v
  t₃ : Table w u v
  t₄ : Table w u v
  e : ℤ

/-- Contract around the square 1-2-3-4. -/
def Term.contract {w} (t : Term w) (x₁ x₂ x₃ x₄ : Label w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b

/-- Exponential bound with rate `C` on the heights used in this replacement. -/
def Term.Small {w} (t : Term w) (C : ℕ) : Prop :=
  |t.e| ≤ (C * w : ℕ) ∧
  (∀ x i a, |t.t₁ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₂ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₄ x i a| ≤ 2 ^ (C * w))

end Crossing

open Crossing

/-- Asymptotically at all widths, one can resolve a crossing at any
precision rate `A` and (positive) term count exponent `1/D`. The height
rate `C` is allowed to depend on both. -/
def CrossingRule : Prop :=
  ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, (t i).Small C) ∧
      ∀ x₁ x₂ x₃ x₄ : Label w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (t i).e * ↑((t i).contract x₁ x₂ x₃ x₄))
         - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹

class NoCrossing : Prop where
  impossible : ¬ CrossingRule

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Scale
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scale book for the modular tensor-network diagonal

One centralized parameter hierarchy. Towers and all budgets are natural
numbers. We are free to take `T` arbitrarily large. A compression will take
`T` rounds; `B i` denotes `2^(i*T)`; `L` is log number of processors;
`N` is number of processors; `n` is slots per cable. Typically a bound
polynomial in `n` is written as a `B` budget with an index somewhat larger
than `peak`, while a "low-degree" polynomial bound in `L` loses very
little on the `peak` scale. The parameters have extreme slack.

Even when using very large *concrete* budget indices in Lean we intend
*symbolic* manipulations (e.g. `B_add`). In particular avoid explicit
`x ^ d` for concrete huge `d`!
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Exponent budget to gain by sparsification. -/
def gap : ℕ := 10^900

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSLGrid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

namespace LoomGrid

variable {n m b : ℕ}

abbrev V (n m : ℕ) := Fin (n+1) × Fin (m+1)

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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSLLift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lifting predicates

Two facts for our local checking budgets:

* Image labels under efficiently encodable/decodable maps are efficiently
  testable. Can extend integer outputs by zero outside.
* Lift a test to pairwise projections with unique helper columns.
  With enough helper columns, validity **and** helper data are forced
  just from pairwise agreement with valid inputs. This is used to encode
  advice so that potential challenges are indexable by short strings.

As above, bit costs depend on arities, not the number of possible
functions at a given arity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {σ α β : Type} {w k : ℕ}

/-! ## Testing images -/

/-! ## Pairwise projections -/

/--
Take a table of columns, one row per accepted input, in some alphabet. Each column is a
function of input. Pairwise agreement for the offered row `x`: in each pair of columns
it agrees with some accepted row. We want to force it to actually be accepted.
-/
def JointPairs {I A : Type} (R : σ → Prop) (table : σ → I → A) (x : I → A) : Prop :=
  ∀ i j, ∃ t, R t ∧ table t i = x i ∧ table t j = x j

namespace JointPairs

/-! Argument: one helper column records the inputs of each gate. If each individual
input has a column forcing correctness, pairwise agreement forces the entire tuple
correct, and this column in turn forces correctness of this gate's output.

Convenient invariant for induction: a pairwise-intersecting family of nonempty sets
of inputs. (Think: inputs accepted and agreeing in one specified column, a set for
each column.) The value of each forced signal is known on one such set.
-/

variable {q : ℕ}

abbrev Script (k q : ℕ) := Fin k → Fin q → Bool

/-! ### Short-address challenges -/

end JointPairs
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarZipper
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Programming assemblies of windows

We have a collection of connected windows with sockets on their boundaries.
We want to assemble windows (allowing repeated copies) subject to boundary
balance. This can itself be done in a soup language. Turn each window into
many records (one per vertex); we program the sockets so that every window
necessarily appears as a unit.

We prove:

* Pack the records of given window types, with multiplicity; if boundary balance
  holds, choose a wiring on boundaries, glue, and match all sockets.
* Conversely every balanced multiset is of this form.
* If moreover one doesn't repeat a window type, and boundary sockets are
  injective, then so are all sockets.

We also factor a configuration's numerical weight over a glued family.

These are abstract formulations of the "zipper" for diagonal compression.
See `Replace` for application to windows substituting for others in a disk.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

variable {K X V W I : Type} {b : ℕ}

namespace Window

variable {k : I → ℕ}

/-- Type of stubs, given family of window arities. -/
abbrev Stubs (k : I → ℕ) := (i : I) × Fin (k i)

end Window

/-! ### Factorization of numerical values -/

/-! ### Terminal and cost statistics on assemblies -/

variable {Y D : Type}

/-- Multiset of observations at terminals. -/
def observations (terminal : X → Option (Fin b)) (bit : X → Bool) (m : Multiset X) :
    Multiset (Fin b × Bool) :=
  m.bind fun r => (terminal r).elim 0 fun i => {(i,bit r)}

section
variable (t : X → Option (Fin b)) (β : X → Bool)

theorem mem_observations (m : Multiset X) (i : Fin b) (y : Bool) :
    (i,y) ∈ observations t β m ↔ ∃ r ∈ m, t r = some i ∧ β r = y := by
  rw [observations, Multiset.mem_bind]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  cases (t r) <;> simp [@eq_comm _ i, @eq_comm _ y]

theorem observations_eq_zero (m : Multiset X) :
    observations t β m = 0 ↔ ∀ r ∈ m, t r = none := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h r hr
    cases he : t r with
    | none => rfl
    | some i => exact (h _ ((mem_observations ..).mpr ⟨r,hr,he,rfl⟩)).elim
  · rintro h ⟨i,y⟩ hi
    obtain ⟨r,hr,he,_⟩ := (mem_observations ..).mp hi
    rw [h r hr] at he
    cases he

theorem count_observations (m : Multiset X) (i : Fin b) :
    ((observations t β m).map Prod.fst).count i = (m.map t).count (some i) := by
  induction m using Multiset.induction_on with
  | empty => simp [observations]
  | cons r m ih =>
    unfold observations at ih ⊢
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.count_add, ih]
    cases he : t r <;> simp [he, Multiset.count_cons, Multiset.count_singleton, add_comm]

theorem observations_map (m : Multiset Y) (f : Y → X) :
    observations t β (m.map f) = observations (t ∘ f) (β ∘ f) m := by
  rw [observations, Multiset.bind_map]
  rfl

theorem observations_bind (m : Multiset Y) (f : Y → Multiset X) :
    observations t β (m.bind f) = m.bind (fun y => observations t β (f y)) :=
  Multiset.bind_assoc ..

end

/-! ### Counting soups and tuples of soups -/

namespace Grammar

theorem finite_card_list [Finite X] {f : Y → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).length ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  let read (y : Y) (i : Fin n) := (f y)[i.val]?
  have hi : Injective read := by
    intro y z h
    apply hf
    refine List.ext_getElem? fun i => ?_
    by_cases he : i < n
    · exact congrFun h ⟨i,he⟩
    · simp [List.getElem?_eq_none ((hn y).trans (not_lt.mp he)),
        List.getElem?_eq_none ((hn z).trans (not_lt.mp he))]
  exact ⟨Finite.of_injective _ hi, by simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ hi⟩

theorem finite_card_soup [Finite X] {f : Y → Multiset X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).card ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  have inj : Injective (Multiset.toList (α := X)) :=
    LeftInverse.injective (g := (↑·)) (fun _ => by simp)
  exact finite_card_list (inj.comp hf) fun y => by simpa using hn y

end Grammar

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarReset
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resetting a grammar

Introduce the quantitative invariants for a single grammar and the operation at
the start of each round. Most information is **demoted** to numerical state. We
retain only the "metadata" (structural parameters like temperature and additive
statistics like exponent) on the structural layer and add the local certificates
there. This keeps the structural layer extremely small: the *whole-part descriptions*
for surgery are then affordable.

The precise statement uses a `Kit.Refines` map from the new kit to the old one,
so this operation is exact. On the structural level we may have introduced
configurations with no numerical states, and for later surgery it's crucial to
certify *even those* as good panels with small cuts.

We also give initialization from a slab here.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function

variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

/-- Label cost ceiling for planning the reset. Here `n` controls both panel size
and number of terminals; `e` is a separator label exponent and `d` is the
number of charge dimensions. -/
def overhead (K e n Z d : ℕ) : ℕ :=
  let prof := (n+1) * (2 * ((K+1) * (2*Z+1)^d))
  let label := prof * ((n+n+2)^1000 * (n+2)^e)
  (label * (label * 4)^4 + 2)^K

section

variable [NeZero b]

namespace Reset

/-- Structural data retained from the record. -/
abbrev Profile (b : ℕ) (D : Type) (K Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K+1) × (D → (Finset.Icc (-(Z:ℤ)) (Z:ℤ)))

end Reset
end

/-! ## Initialization -/

/-! ## Accounting across bundles -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarExpand
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce four new charges: volume before replacement, negative previous
  exponent coordinate, scaled low count, and new exponent. On accepted inputs
  of bounded volume the new gate then implements exactly the `Clip` filter.
* The volume accounting ensures shrinkage, to be applied when the high and
  low tails are sparse.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

/-- Fixed parameters across all rounds. `K` is both part cap
and maximal temperature. `a` is the targeted volume shrink factor.
`M` comes from the patch rule. -/
structure Params where
  a : ℕ
  K : ℕ
  M : ℕ
  apos : 0 < a
  kpos : 0 < K

/-- Patch width. -/
def patchBits (w : ℕ) := 2*w

namespace Params

variable (p : Params)

/-- Cut parameter. -/
def rate := 12*p.a

/-- Volume contribution of a record will be `q` to the power of its temperature. -/
def q := 4*p.a*(p.K+1)

/-- Damage allowance for a high or low alternative. -/
def damage := 48*p.a*p.K * p.q^p.K

/-- Density denominator for each exceptional tail. -/
def B := 2*p.damage

/-- Wide state-count and message budget multiplier. -/
def F := 1000*(p.K+1)

/-- Factor cost multiplier including slack for unions over configurations
and boundary data. -/
def C := p.F*(12*p.K) + 2*p.F + 4

/-- Low patch window. -/
def L := max (8*p.B*(p.C+2)) (2*p.M+1)

/-- High patch window. -/
def H := 2*p.B*p.L

/-- Common wide bit bound. -/
def bits (w : ℕ) := p.F * patchBits w

def low (w : ℕ) (e : ℤ) : ℕ :=
  if 2*e ≤ -(p.L:ℤ) * patchBits w then 1 else 0

def high (w : ℕ) (e : ℤ) : ℕ :=
  if 2*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0

end Params

/-! ## Gate extension -/

variable {D : Type}

inductive Field4
  | vol | neg | low | exponent
  deriving DecidableEq

instance instFintypeField4 : Fintype Field4 :=
  ⟨{.vol, .neg, .low, .exponent}, fun x => by cases x <;> simp⟩

abbrev Extended (D : Type) := D ⊕ Field4

def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .neg => n
  | .inr .low => l
  | .inr .exponent => e

namespace Params

variable (p : Params)

/-- Budget paid for exponent depth in this round. -/
def depth (w N : ℕ) := 2*p.L * patchBits w * N

/-! ## Single-window bounds -/

variable {b : ℕ}
  {w Z n : ℕ}

/-! ## Catalog assembly -/

/-! ## Updating local invariants -/

/-- Enough charge headroom on the old side to cleanly state the update. -/
def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w

/-! ## Joint use of local bounds -/

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarStep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify all asymptotic
inequalities, and assemble the compressor.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

/-! ## The round schedule -/

namespace Params

variable (p : Params)

def dim (r : ℕ) := 1 + 4*r

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

/-! ## Comparing costs at large scales -/

open Filter

end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SoupFast
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_HostNetwork
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed verification of traces

We are constructing the diagonalizing host. The state guessed at each
processor will include blocks of records; the global specifications
include sorting and scanning copies of the distributed records. We need
the host tensors to check these specs from data in their immediate
neighborhoods, at bounded costs, and with unique trace witnesses.

Here we formalize this for **networks**. Each layer is given by
an update rule on each entry which can peek at the partner (index
toggling one bit). Records are distributed in blocks at processors
of the hypercube, so layer correctness is checkable locally.

Our networks:

* distributed Batcher sorting from the VP vs VNP release;
* cyclic shift to access predecessor (so we can verify a recurrence
  in a scan of the array).

Thus the traces and their verification can be very simple: logarithmic
or squared-logarithmic layers and direct checks of each update.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

variable {α : Type}
  {b h : ℕ}

/-! ## Layout -/

abbrev Pos (b : ℕ) := Fin (2 ^ b)

abbrev Block (h : ℕ) (α : Type) := Pos h → α

theorem testBit_hi (i : Pos b) {j : ℕ} (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj)

theorem pos_ext {i i' : Pos b} (e : ∀ j, j < b → i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext (Nat.eq_of_testBit_eq (fun j => (lt_or_ge j b).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]))

def bitEquiv (b : ℕ) : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext (fun j hj => congrFun e ⟨j, hj⟩), by simp [Pos]⟩)

variable {σ : Type}
  {w k : ℕ}

/-! ## Networks -/

/-! ## Sorting -/

/-! ## Cyclic shift -/

/-- Predecessor with wraparound. -/
def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩

namespace Shift

open Classical

/-- A borrow enters bit `j` when all lower bits are zero. -/
def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false

def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)

theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩

theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]

end Shift

open Shift

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Jobs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

namespace Jobs

variable {Key Row Job : Type*}

section grouping

/-- Multiset fiber at a tag. -/
def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- Map to additive total of row contributions. -/
def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp

end grouping

/-!
In applications `Key` may group jobs individually (unique key per job).
Allowing multiple jobs of the same key is useful for indexing external
parameters. `Distinct` enforces key uniqueness on a finite set of jobs.
-/

def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)

abbrev Choices (State : Job → Type*) (p : Finset Job) :=
  (j : p) → State j.val

def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row :=
  ∑ j : p, emit j.val (c j)

variable {State : Job → Type*}

structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row) : Prop where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective (emit j)

end Jobs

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

variable {I α : Type*} [Fintype I]

/-- Multiset of the non-padding symbols. -/
def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})

end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchNetwork
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grafting open networks

For building the tree-shaped pieces we use basic operations on open
networks, with lists for the ordered boundaries.

Here we give the grafting operation on the underlying maps, and
verify the disk and connectivity properties; we also define open
evaluation and show the evaluation formula for grafting.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

abbrev Signal := ℕ × ℕ

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder trees

We work on boundary signals of bounded size. A decoder is realized
by a disk, using some list of the boundary inputs and computing a
table indexed by a summary label. Here we provide the leaf and fork
operations on decoders, and compress along cuts with sparse signed
span.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

/-- Bounded signal. -/
abbrev Msg (w : ℕ) := Label w × Label w

/-- Inputs on a list of boundary legs. -/
abbrev Bdy (w s : ℕ) := Fin s → Msg w

variable {w s : ℕ}

def send (a : Msg w) : Signal := (a.1, a.2)
def encode (x : Bdy w s) : Fin s → Signal := send ∘ x
def diag (i : Label w) : Signal := (i,i)

@[simp] theorem diag_swap (i : Label w) : (diag i).swap = diag i := rfl

def Fits (w : ℕ) (x : Signal) : Prop := x.1 < 2^w ∧ x.2 < 2^w

variable {d : ℕ}

/-! ## Cut compression -/

def splice (l : List (Fin s)) (x y : Bdy w s) : Bdy w s :=
  fun i => if i ∈ l then x i else y i

/-- At the given cut, a list of representative inputs generates every
slice with coefficients in {-1,0,1}. -/
def Spanned (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ rep : Label d → Bdy w s, ∀ x, ∃ c : Label d → ℤ,
    (∀ i, |c i| ≤ 1) ∧ ∀ z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * c i

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchCut
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchPolygon
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
open Crossing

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

structure Strand (X : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : Local e.src a
  lb : Local e.tgt b

variable {e : Edge N}

def Strand.Ok (s : Strand X e) (x : X.el) : Prop := s.a x = s.b x

def pack (a b : ℕ) : Label a × Label b ≃ Label (a+b) :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])

/-- Web puts a strand (possibly width zero) on every edge. -/
structure Web (N : ℕ) (X : Space) where
  strand : (e : Edge N) → Strand X e

namespace Web
variable (W : Web N X)

def d (e : Edge N) := (W.strand e).d

def Ok (x : X.el) : Prop := ∀ e, (W.strand e).Ok x

def cost (f : Edge N → ℕ) : ℕ := ∑ e, W.d e * f e

def pull {p : Y.el → X.el} (hp : Preserves p) : Web N Y :=
  ⟨fun e => ⟨_, _, _, (W.strand e).la.pull hp, (W.strand e).lb.pull hp⟩⟩

/-- Read off the labels on all strands crossing the cut. -/
abbrev Tag (S : Slice) :=
  (p : {e : Edge N // e.cuts S}) → Label (W.d p)

variable (S : Slice)

def tag (x : X.el) : W.Tag S :=
  fun p => (W.strand p).a x

variable {S}

/-- Fat strand at width k. -/
def Fat (k a b : ℕ) : Prop :=
  ∃ e, e.src = a ∧ e.tgt = b ∧ k ≤ W.d e

end Web

/-- Incidence weight for load (loops count twice). -/
def inc (i : ℕ) (e : Edge N) : ℕ :=
  (if i = e.src then 1 else 0) + (if i = e.tgt then 1 else 0)

def band (a b : ℕ) : Slice := fun i => decide (a ≤ i ∧ i < b)

/-- Energy per bit on a strand. -/
def potential (e : Edge N) : ℕ :=
  (e.tgt - e.src) * (N - (e.tgt - e.src))

def terminal (w s : ℕ) : Space := Space.family (@Fin.val s) (fun _ => Msg w)

abbrev Joint (w s : ℕ) (X : Space) := (terminal w s).prod X

/-- Polygon with N sites and s terminals. -/
structure Polygon (N w s : ℕ) where
  Ω : Space
  web : Web N (Joint w s Ω)
  g : (Joint w s Ω).el → ℤ
  sep : Separable g

namespace Polygon

variable {w s : ℕ} (P : Polygon N w s)

open Classical in
def eval (x : Bdy w s) : ℤ :=
  ∑ y : P.Ω.el, if P.web.Ok (x,y) then P.g (x,y) else 0

structure Small (C : ℕ) : Prop where
  card : Fintype.card P.Ω.el ≤ 2^(C*w)
  weight : ∀ z, |P.g z| ≤ 2^(C*w)
  load : ∀ i, P.web.cost (inc i) ≤ 32*w

def energy := P.web.cost potential

end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchInitial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
open Crossing

variable {N w : ℕ} {X : Space}

def hit (i : ℕ) (p : ℕ) : ℕ := if i = p then 1 else 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchUncross
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
open Crossing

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

namespace Polygon

variable {P : Polygon N w s}

abbrev All (P : Polygon N w s) := Joint w s P.Ω

structure Spot (P : Polygon N w s) (k : ℕ) where
  q : Quad N
  a : P.All.el → Label k
  b : P.All.el → Label k
  c : P.All.el → Label k
  d : P.All.el → Label k
  la : Local q.a a
  lb : Local q.b b
  lc : Local q.c c
  ld : Local q.d d
  core : Web N P.All
  ok (z) : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost (f) : P.web.cost f = core.cost f + k * q.cross f

namespace Spot
variable (spt : P.Spot k)

open Classical in
def kernel (z : P.All.el) : ℤ := if spt.core.Ok z then P.g z else 0

def test (z : P.All.el) : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0

def resolved (t : Term k) (z : P.All.el) : ℤ :=
  t.contract (spt.a z) (spt.b z) (spt.c z) (spt.d z)

/-! Auxiliary endpoint states, in square order. -/

variable (t : Term k)

abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t

def aux : Space :=
  (Space.atom (Color t) spt.q.a).prod
    ((Space.atom (Color t) spt.q.b).prod
      ((Space.atom (Color t) spt.q.c).prod (Space.atom (Color t) spt.q.d)))

/-- Constraints on new strands. -/
def linked (r : Tuple t) : Prop :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def weight (z : P.All.el) (r : Tuple t) : ℤ :=
  t.t₁ (spt.a z) r.1.1 r.1.2 *
  t.t₂ (spt.b z) r.2.1.1 r.2.1.2 *
  t.t₃ (spt.c z) r.2.2.1.1 r.2.2.1.2 *
  t.t₄ (spt.d z) r.2.2.2.1 r.2.2.2.2

/-! ## The new polygon -/

abbrev AuxΩ := P.Ω.prod (spt.aux t)
abbrev New := Joint w s (spt.AuxΩ t)

def fst (z : (spt.New t).el) : P.All.el := (z.1,z.2.1)
def snd (z : (spt.New t).el) : Tuple t := z.2.2

def newKernel (z : (spt.New t).el) : ℤ :=
  P.g (spt.fst t z) * spt.weight t (spt.fst t z) (spt.snd t z)

end Spot
end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchStraighten
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchFinish
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finishing the patch argument

Clip exponents: for an accurate approximation containing narrow
terms with uncontrolled exponents, simply keep terms in a window.
The residual admits a split into two corrections, each supported on a
short exponent band at an edge of the window. Use wider disks and the
generic decoder lemma to write those corrections exactly. Finally,
extend from the bounded signal alphabet by zero.

This finishes the proof of `CrossingImpliesPatch`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch

variable {K M L H w s : ℕ}

section mask
variable {V : Type}
  (w : ℕ)

def Legal (x : Fin s → ℕ × ℕ) : Prop := ∀ i, Fits w (x i)

end mask

end Patch

open Patch Filter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SocketCharge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Socket balance by soup charges

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {K X : Type}

variable {w : ℕ}
  {k : ℕ}

/-! ## Sparsity across groups -/

theorem sum_filter_post {Y M : Type*} [AddCommMonoid M] (m : Multiset Y)
    (p : Y → Prop) [DecidablePred p] (f : Y → M) :
    ((m.filter p).map f).sum = (m.map (fun y => if p y then f y else 0)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    by_cases h : p y <;> simp [h, ih]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorGraded
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# DSL bookkeeping with coarse grades

Take a sequence of fuel budgets, growing by (at least) a fixed power per
grade. We can infer the cost grade of a DSL expression as we build it up,
and typically only have to insert explicit budget proofs at the leaves,
or when changing grades. Thread width bounds along (for codec lengths, and
bit widths of quantities).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Graded

structure Budget where
  w : ℕ
  fuel : ℕ → ℕ
  big (n : ℕ) : 4096 ≤ fuel n
  pow (n : ℕ) : fuel n ^ 32 ≤ fuel (n+1)

end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorMeso
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

open Graded

set_option exponentiation.threshold 6000

namespace Separator.Fast

abbrev base := (10:ℕ)^24

end Separator.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Dual_Separation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Robust_AmplifierSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Robust_Labels
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Robust_Grid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Robust_Table
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Robust_TablePush
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Separation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

variable {R : A → A → Prop} {u x y z a b : A}

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

/-! ### Normalization in a total preorder -/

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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Simulation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

open Diagonal Crossing Filter

abbrev S := Fin 4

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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_WireGeometry_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_WireGeometry_Realize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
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


