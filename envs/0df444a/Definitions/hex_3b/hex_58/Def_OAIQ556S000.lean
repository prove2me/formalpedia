-- Prove2me | Definitions.hex_3b.hex_58.Def_OAIQ556S000
-- name    : OAIQ556S000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T23:46:23.804718+00:00
-- url     : https://prove2.me/theorems/3b58dd0c-f76b-598b-8d1d-9b41fe992986
-- title:
--   Definitions bundle OAIQ556S000 of the split of OpenAI, The logarithmic exponent of finite Fourier transforms (result families 130 and 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of finite Fourier transforms (result families 130 and 379)*, OpenAI Math Release, November 24, 2026, result family 130, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 556 declarations of OpenAI's Lean: 295 definitions, 13 inductive types or structures, 30 instances and 218 theorems. The definitions and types are `OAI.HyperbolicObstruction.CATZero`, `OAI.HyperbolicObstruction.CATZero.segment`, `OAI.HyperbolicObstruction.IsSegment`, `OAI.HyperbolicObstruction.MetricLimit.Bounded`, `OAI.HyperbolicObstruction.MetricScale.Space`, `OAI.LinearAlgebra.FiniteFourier.Available`, `OAI.LinearAlgebra.FiniteFourier.BatchScaleBounds`, `OAI.LinearAlgebra.FiniteFourier.BinaryGate.rewire`, `OAI.LinearAlgebra.FiniteFourier.Circuit.rewire`, `OAI.LinearAlgebra.FiniteFourier.Circuit.toFeedback`, `OAI.LinearAlgebra.FiniteFourier.Feedback.IsState`, `OAI.LinearAlgebra.FiniteFourier.Feedback.delaySeries`, `OAI.LinearAlgebra.FiniteFourier.Feedback.mapCoeffs`, `OAI.LinearAlgebra.FiniteFourier.Feedback.outputSupport`, `OAI.LinearAlgebra.FiniteFourier.Feedback.rationalTransfer`, `OAI.LinearAlgebra.FiniteFourier.Feedback.signalCoeff`, `OAI.LinearAlgebra.FiniteFourier.Feedback.signalProduct`, `OAI.LinearAlgebra.FiniteFourier.Feedback.signalSeries`, `OAI.LinearAlgebra.FiniteFourier.Feedback.state`, `OAI.LinearAlgebra.FiniteFourier.Feedback.statePencil`, `OAI.LinearAlgebra.FiniteFourier.Feedback.transferDenom`, `OAI.LinearAlgebra.FiniteFourier.Feedback.transferNumer`, `OAI.LinearAlgebra.FiniteFourier.Feedback.walkSupport`, `OAI.LinearAlgebra.FiniteFourier.FourierPlaneLaws`, `OAI.LinearAlgebra.FiniteFourier.Full`, `OAI.LinearAlgebra.FiniteFourier.GroupLeg`, `OAI.LinearAlgebra.FiniteFourier.HasRow`, `OAI.LinearAlgebra.FiniteFourier.InDiameterOneDisk`, `OAI.LinearAlgebra.FiniteFourier.IsNormalizedForce`, `OAI.LinearAlgebra.FiniteFourier.PairLeg`, `OAI.LinearAlgebra.FiniteFourier.PhasePrice`, `OAI.LinearAlgebra.FiniteFourier.Placement`, `OAI.LinearAlgebra.FiniteFourier.Plane`, `OAI.LinearAlgebra.FiniteFourier.PlaneCopying`, `OAI.LinearAlgebra.FiniteFourier.PricesListsAt`, `OAI.LinearAlgebra.FiniteFourier.Program.equations`, `OAI.LinearAlgebra.FiniteFourier.Program.rewire`, `OAI.LinearAlgebra.FiniteFourier.Program.shiftGate`, `OAI.LinearAlgebra.FiniteFourier.Program.wireMap`, `OAI.LinearAlgebra.FiniteFourier.Readout.rewire` and 268 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, lean/OAI/Geometry, lean/OAI/LinearAlgebra, lean/OAI/Probability, in whole or in part: `FiniteFourier_BatchedAugment`, `FiniteFourier_BatchedBlockDetection`, `FiniteFourier_BatchedBorderQuotient`, `FiniteFourier_BatchedDelay`, `FiniteFourier_BatchedDelayBounds`, `FiniteFourier_BatchedGeometry`, `FiniteFourier_BatchedGramValue`, `FiniteFourier_BatchedLargeOrders`, `FiniteFourier_BatchedListBlocks`, `FiniteFourier_BatchedListPrice`, `FiniteFourier_BatchedListTensor`, `FiniteFourier_BatchedPairing`, `FiniteFourier_BatchedQuotient`, `FiniteFourier_BatchedRepetition`, `FiniteFourier_BatchedScales`, `FiniteFourier_BatchedTheorem`, `FiniteFourier_BatchedTwoMinors`, `FiniteFourier_BatchedValuation`, `FiniteFourier_CharacterBasis`, `FiniteFourier_CharacterExtension`, `FiniteFourier_CharacterSaturation`, `FiniteFourier_Circuit`, `FiniteFourier_CircuitComposition`, `FiniteFourier_CircuitParallel`, `FiniteFourier_CircuitReindex`, `FiniteFourier_CircuitToFeedback`, `FiniteFourier_CopySwapCoordinates`, `FiniteFourier_DirectionalPrice`, `FiniteFourier_Endpoint`, `FiniteFourier_Feedback`, `FiniteFourier_FeedbackBorder`, `FiniteFourier_Feedback_FeedbackTransfer`, `FiniteFourier_Feedback_WalkCount`, `FiniteFourier_Force`, `FiniteFourier_ForceLift`, `FiniteFourier_ForceSupport`, `FiniteFourier_Geometry`, `FiniteFourier_GroupReindex`, `FiniteFourier_PhaseCommonLabels`, `FiniteFourier_PhaseContraction`, `FiniteFourier_PhaseKernel`, `FiniteFourier_PhasePrice`, `FiniteFourier_PhaseSublevels`, `FiniteFourier_PhaseValueLaws`, `FiniteFourier_PlaneCopying`, `FiniteFourier_ProgramEquations`, `FiniteFourier_RectangleWidth`, `FiniteFourier_Swap`, `FiniteFourier_SwapPrice`, `FiniteFourier_SwapReweight`, `FiniteFourier_SwapWeights`, `FiniteFourier_TangentPlane`, `FiniteFourier_Transform`, `FiniteFourier_TriangleLabelPrice`, `HyperbolicGroups_Basic`, `HyperbolicGroups_CATZero`, `HyperbolicGroups_MetricHexagon`, `HyperbolicGroups_MetricProduct`, `MatrixMultiplication_AuxiliarySeparation_Convex_FixedPoint`, `MatrixMultiplication_AuxiliarySeparation_Convex_RationalCone`, `MatrixMultiplication_AuxiliarySeparation_Spectrum_Coordinates`, `MatrixMultiplication_AuxiliarySeparation_Spectrum_MultiplicativeStates`, `MatrixMultiplication_AuxiliarySeparation_Spectrum_NormalizedStates`, `MatrixMultiplication_AuxiliarySeparation_Spectrum_StateObstruction`, `MatrixMultiplication_Tensor_ComplexMatrixTensor`, `MatrixMultiplication_Tensor_ComplexTensor`, `MatrixMultiplication_Tensor_ComplexTensorBatching`, `Perceptron_Cascade_PoissonWeightedTotal`, `Perceptron_Cascade_WeightedTotalBiasedLaw`, `Perceptron_Variational_FocusedShapeProbability`, `SpectralBooks_BlockDiagRank`, `SpectralBooks_BookFlat`, `SpectralBooks_ClassComparison`, `SpectralBooks_ComparisonPreorder`, `SpectralBooks_ConcreteSpectrum`, `SpectralBooks_CopyLabelContraction`, `SpectralBooks_CopyLabelOutput`, `SpectralBooks_CopyLabelPower`, `SpectralBooks_CopyLabelTensor`, `SpectralBooks_Crossing`, `SpectralBooks_CutSpectrum`, `SpectralBooks_DiagonalRestriction`, `SpectralBooks_EuclideanPrice`, `SpectralBooks_FlatPatch`, `SpectralBooks_GeodesicExtensionTower`, `SpectralBooks_GridCubeExtension`, `SpectralBooks_GridPriceRealization`, `SpectralBooks_GroupedPower`, `SpectralBooks_Increment`, `SpectralBooks_IncrementFormat`, `SpectralBooks_IncrementMasks`, `SpectralBooks_IncrementRestriction`, `SpectralBooks_InterpolationSupport`, `SpectralBooks_IntersectingSubmodularity`, `SpectralBooks_IntervalPlacement`, `SpectralBooks_KroneckerRank`, `SpectralBooks_LocalPatch`, `SpectralBooks_MaskDiagonal`, `SpectralBooks_MaskDiagonalPrice`, `SpectralBooks_MinkowskiDensity`, `SpectralBooks_MinkowskiSupport`, `SpectralBooks_OldSiteEmbedding`, `SpectralBooks_PatchPrice`, `SpectralBooks_PlacementConvexity`, `SpectralBooks_PowerSpan`, `SpectralBooks_PriceBlowup`, `SpectralBooks_PriceLimit`, `SpectralBooks_PriceOrdinary`, `SpectralBooks_PriceSelection`, `SpectralBooks_Prices`, `SpectralBooks_PrivateProducts`, `SpectralBooks_RawLogPrice`, `SpectralBooks_RawPriceTransport`, `SpectralBooks_RestrictionProfiles`, `SpectralBooks_ScalarExtensionSpectrum`, `SpectralBooks_SegmentAdditivity`, `SpectralBooks_SiteFlattening`, `SpectralBooks_SiteFlatteningOperations`, `SpectralBooks_SiteFlatteningProduct`, `SpectralBooks_SiteRankFunctional`, `SpectralBooks_SiteSpectrum`, `SpectralBooks_SiteTensor_AddLaws`, `SpectralBooks_SiteTensor_Diagonal`, `SpectralBooks_SiteTensor_DiagonalRaw`, `SpectralBooks_SiteTensor_Distrib`, `SpectralBooks_SiteTensor_MulLaws`, `SpectralBooks_SiteTensor_Nonzero`, `SpectralBooks_SiteTensor_Ops`, `SpectralBooks_SiteTensor_Product`, `SpectralBooks_SiteTensor_Push`, `SpectralBooks_SiteTensor_Quotient`, `SpectralBooks_SiteTensor_Raw`, `SpectralBooks_SiteTensor_Restriction`, `SpectralBooks_SiteTensor_Sum`, `SpectralBooks_SiteTensor_SumDef`, `SpectralBooks_SiteTensor_TensorGrouping`, `SpectralBooks_SiteWireClasses`, `SpectralBooks_SourceRestrictions`, `SpectralBooks_SpectralDiagonal`, `SpectralBooks_SpectralFlatLaw`, `SpectralBooks_SpectralPoint`, `SpectralBooks_SpectralSpace`, `SpectralBooks_Spectrum`, `SpectralBooks_StretchClassPrice`, `SpectralBooks_Tensor`, `SpectralBooks_TensorGroupAdd`, `SpectralBooks_TensorGroupRaw`, `SpectralBooks_TensorSemiring`, `SpectralBooks_TriangleAPDegeneration`, `SpectralBooks_TriangleAPDiagonal`, `SpectralBooks_TriangleAPFormat`, `SpectralBooks_TriangleDensity`, `SpectralBooks_Width`, `SpectralBooks_WidthPartition`, `SpectralBooks_WireProduct`, `SpectralBooks_ZariskiCurve`.
--
--   **Imports.** It imports the published bundle `Def_FiniteFourierExponent`.
--
--   **Imported by** (directly, in this split): the statement `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane`; the proof of `OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity`.
-- source:
--   OpenAI, The logarithmic exponent of finite Fourier transforms (result families 130 and 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 130; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis, lean/OAI/Geometry, lean/OAI/LinearAlgebra, lean/OAI/Probability at commit 3344da5

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Shrink
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimeField
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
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
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Lattice.Nat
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_5e.hex_70.Def_FiniteFourierExponent

section
-- module Solutions.OAIQ556.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h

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
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Circuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unrestricted binary linear circuits

Inputs and earlier registers may be reused. Each gate computes one linear combination
of two available scalars. Output wires have free scaling, and zero outputs are free.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section Existence

variable {K I O : Type*} [Semiring K]

/-- A row obtainable from the current registers by a free readout. -/
def HasRow {r : ℕ} (p : Program K I r) (f : (I → K) → K) : Prop :=
  ∃ z : Readout K (I ⊕ Fin r), ∀ x, z.eval (Sum.elim x (p.value x)) = (f x)

end Existence

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CircuitComposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition and shared inputs for binary linear circuits

Readouts, including zero readouts, can be substituted into later gates.
The old registers remain available throughout the simulation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P : Type*}

section Semiring

variable [Semiring K]

/-- A freely readable scalar-valued function of the inputs. -/
def Available {r : ℕ} (p : Program K I r) (f : (I → K) → K) : Prop :=
  ∃ z : Readout K (I ⊕ Fin r), ∀ x, z.eval (Sum.elim x (p.value x)) = f x

end Semiring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CircuitReindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Free reindexing and diagonal scalings

A scaled input can be absorbed into the coefficient of each incident wire. A scaled
output uses the circuit's free readout. In particular a change of order on either
index and multiplication of any input or output by a unit preserve complexity.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I I' O O' W W' : Type*}

section Semiring

variable [Semiring K]

/-- Substitute a scaled wire at both sources of a gate. -/
def BinaryGate.rewire (g : BinaryGate K W) (f : W → K × W') : BinaryGate K W' where
  left := (f g.left).2
  right := (f g.right).2
  leftCoeff := g.leftCoeff * (f g.left).1
  rightCoeff := g.rightCoeff * (f g.right).1

/-- Substitute at the source of a free readout and multiply its coefficient. -/
def Readout.rewire (r : Readout K W) (z : K) (f : W → K × W') : Readout K W' :=
  match r with
  | .zero => .zero
  | .scaled c w => .scaled (z * c * (f w).1) (f w).2

/-- A substitution on inputs acts identically on internal state wires. -/
def Program.wireMap {r : ℕ} (f : I → K × I') : I ⊕ Fin r → K × (I' ⊕ Fin r)
  | .inl i => ((f i).1, .inl (f i).2)
  | .inr j => (1, .inr j)

/-- Relabel and scale input wires, at identical gate count. -/
def Program.rewire (f : I → K × I') : {r : ℕ} → Program K I r → Program K I' r
  | _, .nil => .nil
  | _, .step p g => .step (p.rewire f) (g.rewire (wireMap f))

/-- A circuit with relabeled, scaled inputs and relabeled, scaled outputs. -/
def Circuit.rewire {s : ℕ} (p : Circuit K I O s) (f : I → K × I') (g : O' → K × O) :
    Circuit K I' O' s where
  program := p.program.rewire f
  output o := (p.output (g o).2).rewire (g o).1 (Program.wireMap f)

end Semiring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CircuitParallel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parallel copies of binary linear circuits -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P T : Type*}

section Semiring

variable [Semiring K]

def liftInputs {s : ℕ} (p : Circuit K I O s) (f : I → J) : Circuit K J O s :=
  p.rewire (fun i => (1, f i)) (fun o => (1, o))

end Semiring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Feedback
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary feedback systems

Each state reads two wires from the disjoint union of the inputs and all states.
Repeated wires and zero coefficients are allowed. The inverse matrix formula
agrees with the unique solution of the simultaneous scalar equations.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
noncomputable section

namespace Feedback

variable {K I O : Type*} [Field K] {s : ℕ}

variable (F : Feedback K I O s)

variable [Fintype I]

/-- The state equation for an input `x` and a candidate state vector `v`. -/
def IsState (x : I → K) (v : Fin s → K) : Prop :=
  v = F.stateMatrix *ᵥ v + F.inputMatrix *ᵥ x

/-- The solution of the feedback equations at a regular point. -/
def state (x : I → K) : Fin s → K :=
  (1 - F.stateMatrix)⁻¹ *ᵥ (F.inputMatrix *ᵥ x)

end Feedback
end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_FeedbackBorder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometric border of binary feedback systems

We take the affine Zariski closure of all regular binary feedback systems of bounded
size over the algebraic closure. Equivalently, every polynomial that vanishes on
the locus of their transfer matrices must also vanish on the candidate matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

variable {K L I O : Type*} [Field K] [Field L] {s : ℕ}

def mapReadout {W : Type*} (f : K →+* L) : Readout K W → Readout L W
  | .zero => .zero
  | .scaled c w => .scaled (f c) w

namespace Feedback

/-- Keep all wires and extend their weights along a field embedding. -/
def mapCoeffs (F : Feedback K I O s) (f : K →+* L) : Feedback L I O s where
  equation i :=
    let g := F.equation i
    ⟨g.left, g.right, f g.leftCoeff, f g.rightCoeff⟩
  output o := mapReadout f (F.output o)

end Feedback

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Transform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character transforms over splitting fields

The character table has characters as rows and group elements as columns.
The inverse uses the negative group element and divides by the group order.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable (G K : Type*) [AddCommGroup G] [Field K]

variable [Fintype G]

/-- Under the splitting hypothesis the character group has the same order as the group. -/
theorem card_character (h : Admissible G K) : Fintype.card (Character G K) = Fintype.card G := by
  let : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
    ⟨h.2, rootsOfUnity.isCyclic _ _⟩
  simpa [Nat.card_eq_fintype_card] using
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative G) K

variable {G K}

theorem character_orthogonality (χ ψ : Character G K) [Decidable (χ = ψ)] :
    ∑ g : G, (χ (Multiplicative.ofAdd g) : K) * (ψ (Multiplicative.ofAdd (-g)) : K) =
      if χ = ψ then (Fintype.card G : K) else 0 := by
  classical
  let f : Multiplicative G →* K := (Units.coeHom K).comp (χ / ψ)
  have hsum := sum_hom_units f
  have heval (g : G) : f (Multiplicative.ofAdd g) =
      (χ (Multiplicative.ofAdd g) : K) * (ψ (Multiplicative.ofAdd (-g)) : K) := by
    change (↑(χ (Multiplicative.ofAdd g) / ψ (Multiplicative.ofAdd g)) : K) =
      _ * ↑(ψ (Multiplicative.ofAdd g)⁻¹)
    simp [div_eq_mul_inv]
  have hequiv : f = 1 ↔ χ = ψ := by
    constructor
    · intro hf
      apply DFunLike.ext
      intro g
      apply Units.ext
      have hval := DFunLike.congr_fun hf g
      change (↑(χ g / ψ g) : K) = 1 at hval
      exact (div_eq_one_iff_eq (Units.ne_zero (ψ g))).mp (by simpa using hval)
    · rintro rfl
      ext g
      simp [f]
  convert hsum using 1
  · rw [← Multiplicative.ofAdd.sum_comp f]
    exact Finset.sum_congr rfl (fun g _ => (heval g).symm)
  · by_cases h : χ = ψ <;> simp [h, hequiv]

variable (G K)

theorem fourier_mul_inverse_of_card_ne_zero [DecidableEq (Character G K)]
    (hN : (Fintype.card G : K) ≠ 0) :
    fourierMatrix G K * inverseFourierMatrix G K = 1 := by
  ext χ ψ
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [fourierMatrix, inverseFourierMatrix, Matrix.of_apply,
    mul_left_comm (↑(χ _) : K), ← Finset.mul_sum, character_orthogonality]
  split <;> simp_all

theorem fourier_mul_inverse [DecidableEq (Character G K)] (h : Admissible G K) :
    fourierMatrix G K * inverseFourierMatrix G K = 1 :=
  fourier_mul_inverse_of_card_ne_zero G K h.1

theorem inverse_mul_fourier [DecidableEq G] (h : Admissible G K) :
    inverseFourierMatrix G K * fourierMatrix G K = 1 := by
  classical
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (card_character G K h))).mp
    (fourier_mul_inverse G K h)

/-- Applying the character transform to the coefficient vector of a group function. -/
def transform (x : G → K) : Character G K → K := (fourierMatrix G K).mulVec x

/-- Applying the normalized negative-character transform. -/
def inverseTransform (y : Character G K → K) : G → K := (inverseFourierMatrix G K).mulVec y

theorem inverseTransform_transform (h : Admissible G K) (x : G → K) :
    inverseTransform G K (transform G K x) = x := by
  classical
  rw [inverseTransform, transform, Matrix.mulVec_mulVec, inverse_mul_fourier _ _ h, Matrix.one_mulVec]

theorem transform_inverseTransform (h : Admissible G K) (y : Character G K → K) :
    transform G K (inverseTransform G K y) = y := by
  classical
  rw [transform, inverseTransform, Matrix.mulVec_mulVec, fourier_mul_inverse _ _ h, Matrix.one_mulVec]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CharacterBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Character bases for translations

The positive Fourier transform diagonalizes every additive translation of a finite abelian
group. A symmetric identification of a group with its character group lets the same character
table act with either register as control in the two-phase construction.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable (G K : Type*) [AddCommGroup G] [Field K] [Fintype G]

/-- Fourier change of coordinates between the standard basis and the character basis. -/
def fourierEquiv (h : Admissible G K) : (G → K) ≃ₗ[K] (Character G K → K) :=
  { (fourierMatrix G K).mulVecLin with
    invFun := inverseTransform G K
    left_inv := inverseTransform_transform G K h
    right_inv := transform_inverseTransform G K h }

/-- In coordinates the translation sending the standard vector at `y` to the vector at
`y + x` pulls a coefficient function back along subtraction of `x`. -/
def translate (x : G) : (G → K) ≃ₗ[K] (G → K) :=
  LinearEquiv.funCongrLeft K K (Equiv.subRight x)

omit [Fintype G] in
@[simp] theorem translate_apply (x : G) (v : G → K) (y : G) :
    translate G K x v y = v (y - x) := rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Swap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two character-table phases implement a weighted swap

A state is its coefficient function on the ordered pair of register labels.
Each local map below is a product of two invertible changes of coordinates.
The controlled phase acts diagonally by the entries of its matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable {G K : Type*} [Field K]

/-- Apply a change of coordinates to the first register. -/
def onFirst (Q : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) (p : G × G) : K :=
  Q (fun x ↦ v (x, p.2)) p.1

/-- Apply a change of coordinates to the second register. -/
def onSecond (Q : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) (p : G × G) : K :=
  Q (fun y ↦ v (p.1, y)) p.2

/-- The product of independent maps on the two registers. -/
def localProduct (A B : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) : G × G → K :=
  onSecond B (onFirst A v)

/-- The controlled diagonal phase of a matrix. -/
def controlledPhase (M : Matrix G G K) (v : G × G → K) (p : G × G) : K :=
  M p.1 p.2 * v p

/-- Two occurrences of the indicated phase, interleaved with local products,
send each standard basis vector to a nonzero multiple of its swapped vector. -/
def TwoPhasesGiveWeightedSwap (M : Matrix G G K) : Prop :=
  ∃ (A₀ B₀ A₁ B₁ A₂ B₂ : (G → K) ≃ₗ[K] (G → K)) (w : G × G → Kˣ),
    ∀ (v : G × G → K) (p : G × G),
      localProduct A₂ B₂ (controlledPhase M
        (localProduct A₁ B₁ (controlledPhase M (localProduct A₀ B₀ v)))) p =
        (w p : K) * v p.swap

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_Tensor_ComplexTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation

abbrev Tensor (K X Y Z : Type*) := X → Y → Z → K

namespace Tensor

section Algebra

variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K]

def restrict [Fintype X] [Fintype Y] [Fintype Z]
    (A : X' → X → K) (B : Y' → Y → K) (C : Z' → Z → K)
    (T : Tensor K X Y Z) : Tensor K X' Y' Z' :=
  fun x' y' z' => ∑ x, ∑ y, ∑ z,
    A x' x * B y' y * C z' z * T x y z

def product {U V W : Type*} (T : Tensor K X Y Z) (S : Tensor K U V W) :
    Tensor K (X × U) (Y × V) (Z × W) :=
  fun x y z => T x.1 y.1 z.1 * S x.2 y.2 z.2

end Algebra

section Pullback
variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K]

def pullback (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z)
    (T : Tensor K X Y Z) : Tensor K X' Y' Z' :=
  fun x y z => T (fx x) (fy y) (fz z)

end Pullback

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Endpoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two collapsed rectangles of a controlled phase

At height zero the two copies of each register are at the same site, so
its flattening is the original matrix on the two diagonal subspaces. At
width zero it is a diagonal matrix indexed by pairs of register values.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {O I K : Type*} [Field K]

/-- The four-leg coefficient with its output pair and input pair written
separately. The left label is repeated at both left sites, and the right
label is repeated at both right sites. -/
def phaseEntry (M : Matrix O I K) (x : O) (y : I) (x' : O) (y' : I) : K :=
  if x = x' ∧ y = y' then M x y else 0

/-- Width zero groups both input legs and both output legs. -/
def phaseWidthZero (M : Matrix O I K) : Matrix (O × I) (O × I) K :=
  fun p q ↦ phaseEntry M p.1 p.2 q.1 q.2

open MatrixMultiplication.Foundation

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Geometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral prices at rectangle placements

The four sites are the top left, top right, bottom left and bottom right
corners. The row label joins the two left corners and the column label joins
the two right corners. The two-triangle upper bound and the four-leg
first-phase lower bound coincide on every rectangle. Splitting a rectangle
at a collapsed width or height gives the rank and sparsity estimates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The four-site price for a family of controlled diagonal operators. -/
abbrev PhasePrice (T : Type*) := T → (Fin 4 → Plane) → ℝ

/-- Four corners in the order of the input legs and then their output partners. -/
def rectangleSites (L W : ℝ) : Fin 4 → Plane :=
  ![WithLp.toLp 2 ![-W/2, L/2], WithLp.toLp 2 ![W/2, L/2],
    WithLp.toLp 2 ![-W/2, -L/2], WithLp.toLp 2 ![W/2, -L/2]]

def rectanglePrice {T : Type*} (P : PhasePrice T) (M : T) (L W : ℝ) : ℝ :=
  P M (rectangleSites L W)

def rectangleDiagonal (L W : ℝ) := Real.sqrt (L^2 + W^2)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Spectrum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compactness of the normalized spectrum

The direct sum and tensor product of restriction classes give a semiring. It suffices here that
each class is a restriction of a natural number, represented by a diagonal tensor. We view a
point as a function into the nonnegative reals with the topology of pointwise convergence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set NNReal

variable {S : Type*} [Semiring S]

/-- Normalized restriction-monotone semiring homomorphisms, as their pointwise evaluations. -/
def normalizedSpectrum (restricts : S → S → Prop) : Set (S → ℝ≥0) :=
  {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    (∀ x y, f (x * y) = f x * f y) ∧ ∀ x y, restricts x y → f x ≤ f y}

/-- A spectral point preserves the semiring operations. -/
def normalizedSpectrum.toRingHom {restricts : S → S → Prop}
    (f : normalizedSpectrum restricts) : S →+* ℝ≥0 where
  toFun := f.1
  map_zero' := f.2.1
  map_one' := f.2.2.1
  map_add' := f.2.2.2.1
  map_mul' := f.2.2.2.2.1

/-- Pointwise limits preserve all the spectral axioms, including every restriction comparison. -/
theorem isClosed_normalizedSpectrum (restricts : S → S → Prop) :
    IsClosed (normalizedSpectrum restricts) := by
  have hmono : IsClosed {f : S → ℝ≥0 | ∀ x y, restricts x y → f x ≤ f y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply x) (continuous_apply y)
  exact (isClosed_setOfPred_map_zero S ℝ≥0).inter <|
    (isClosed_setOfPred_map_one S ℝ≥0).inter <|
    (isClosed_setOfPred_map_add S ℝ≥0).inter ((isClosed_setOfPred_map_mul S ℝ≥0).inter hmono)

/-- Finite tensor rank bounds every coordinate of the normalized spectrum. -/
theorem isCompact_normalizedSpectrum (restricts : S → S → Prop)
    (hfinite : ∀ x : S, ∃ r : ℕ, restricts x r) : IsCompact (normalizedSpectrum restricts) := by
  choose r hr using hfinite
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun x ↦ isCompact_Icc (a := (0 : ℝ≥0)) (b := (r x : ℝ≥0))))
    (isClosed_normalizedSpectrum restricts)
  intro f hf x _
  have hle := hf.2.2.2.2 x _ (hr x)
  have hcast : f (r x : S) = (r x : ℝ≥0) := map_natCast (normalizedSpectrum.toRingHom ⟨f, hf⟩) _
  exact ⟨bot_le, hle.trans_eq hcast⟩

/-- On any tensor admitting a restriction to the unit, normalized logarithmic price is
continuous on the entire spectrum. -/
theorem continuous_log_price {restricts : S → S → Prop} {x : S} (hx : restricts 1 x) :
    Continuous (fun f : normalizedSpectrum restricts ↦ Real.logb 2 (f.val x : ℝ)) := by
  apply (continuous_subtype_val.comp ((continuous_apply x).comp continuous_subtype_val)).logb
  intro f
  have hone := f.2.2.2.2.2 1 x hx
  rw [f.2.2.1] at hone
  change (f.val x : ℝ) ≠ 0
  exact_mod_cast (zero_lt_one.trans_le hone).ne'

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PriceSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Doubling via the normalized spectrum

The rank bound makes the space of normalized spectral points compact. On the
multiplicative monoid of nonzero tensors, taking logarithms gives additive
real-valued maps. The subsequent selection argument uses the restriction
expansion from strict comparison and the permutation-stretch estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section
open scoped NNReal

variable {A : Type*} [CommSemiring A] {res : A → A → Prop} {P : Submonoid A}

/-- The log price is nonnegative because every nonzero tensor restricts to the unit. -/
theorem one_le_spectral_value (f : normalizedSpectrum res) {t : A} (ht : res 1 t) :
    1 ≤ f.val t := by
  simpa only [f.property.2.1] using f.property.2.2.2.2 1 t ht

/-- The nonzero tensor classes use tensor product as their additive operation.
The logarithm is base two, as in the manuscript. -/
def spectralLogHom (hunit : ∀ t : P, res 1 t) (f : normalizedSpectrum res) :
    Additive P →+ ℝ where
  toFun x := Real.logb 2 (f.val x.toMul.val : ℝ)
  map_zero' := by simp [f.property.2.1]
  map_add' x y := by
    have hpos (t : P) : (f.val t.val : ℝ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans_le (one_le_spectral_value f (hunit t))).ne'
    simp only [toMul_add, Submonoid.coe_mul, f.property.2.2.2.1, NNReal.coe_mul]
    exact Real.logb_mul (hpos x.toMul) (hpos y.toMul)

/-- A spectral price is a common positive multiple of a normalized log
evaluation, or the zero price of a collapsed placement. -/
def IsSpectralPrice (hunit : ∀ t : P, res 1 t) (g : Additive P →+ ℝ) : Prop :=
  g = 0 ∨ ∃ (f : normalizedSpectrum res) (c : ℝ), 0 < c ∧ g = c • spectralLogHom hunit f

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Crossing
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding a restriction of a power of a direct sum of wires

A wire is given by the sum of the coordinate basis tensors indexed by its possible
bit strings. Direct sum tags those basis tensors at every site, while tensor power
takes tuples of independently chosen basis tensors. We expand arbitrary local linear
images of these tensors into an ordinary sum of networks with the same output legs.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

noncomputable section

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]

/-- Coefficients of a tensor presented as a finite sum of coordinate basis tensors. -/
def basisTensor {A : I → Type*} {S : Type*} [Fintype S]
    (term : S → ∀ i, A i) (x : ∀ i, A i) : F :=
  ∑ s, if x = term s then 1 else 0

/-- The matrix-coefficient definition of restriction by local linear maps. -/
def IsRestriction {A B : I → Type*} [∀ i, Fintype (A i)]
    (X : (∀ i, B i) → F) (Y : (∀ i, A i) → F) : Prop :=
  ∃ M : ∀ i, B i → A i → F, ∀ x,
    X x = ∑ a, Y a * ∏ i, M i (x i) (a i)

/-- Applying matrices to a sum of basis tensors sums the transformed pure tensors. -/
theorem restriction_basisTensor_iff {A B : I → Type*} [∀ i, Fintype (A i)]
    {S : Type*} [Fintype S] (term : S → ∀ i, A i) (X : (∀ i, B i) → F) :
    IsRestriction X (basisTensor term) ↔
      ∃ M : ∀ i, B i → A i → F, ∀ x, X x = ∑ s, ∏ i, M i (x i) (term s i) := by
  unfold IsRestriction basisTensor
  congr! 3 with M x
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Restriction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition and reindexing of tensor restrictions
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]
variable {A B C : I → Type*} [∀ i, Fintype (A i)]

/-- Relabeling the coordinate basis at each site gives a restriction. -/
theorem restrict_of_equiv {X : (∀ i, B i) → F} {Y : (∀ i, A i) → F}
    (e : ∀ i, B i ≃ A i) (h : ∀ x, X x = Y (fun i => e i (x i))) :
    IsRestriction X Y := by
  classical
  refine ⟨fun i b a => if a = e i b then 1 else 0, fun x => ?_⟩
  rw [h x]
  simp_rw [Fintype.prod_boole]
  have heq (a : ∀ i, A i) : (∀ i, a i = e i (x i)) ↔ a = fun i => e i (x i) :=
    funext_iff.symm
  simp [heq, mul_ite]

/-- Identity matrices give the reflexive restriction. -/
theorem restrict_refl (X : (∀ i, A i) → F) : IsRestriction X X :=
  restrict_of_equiv (fun i => Equiv.refl (A i)) fun _ => rfl

/-- Local matrix multiplication composes two restrictions. -/
theorem restrict_trans [∀ i, Fintype (B i)] {X : (∀ i, C i) → F}
    {Y : (∀ i, B i) → F} {Z : (∀ i, A i) → F}
    (hXY : IsRestriction X Y) (hYZ : IsRestriction Y Z) : IsRestriction X Z := by
  classical
  obtain ⟨M, hM⟩ := hXY
  obtain ⟨N, hN⟩ := hYZ
  refine ⟨fun i c a => ∑ b, N i b a * M i c b, fun x => ?_⟩
  rw [hM x]
  simp_rw [hN, Finset.sum_mul, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib,
    mul_assoc]
  exact Finset.sum_comm

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Raw
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite coefficient tensors and local restriction

The coordinate type at each site is arbitrary and finite. Keeping the local
types in the format lets the tensor product use pairs of basis indices and the
direct sum use disjoint unions. Mutual restriction identifies changes of basis
and redundant local dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

/-- A finite local format, together with the tensor's coefficients. -/
structure Raw (I : Type u) (K : Type w) where
  Leg : I → Type v
  finiteLeg : ∀ i, Fintype (Leg i)
  coeff : (∀ i, Leg i) → K

attribute [instance] Raw.finiteLeg

namespace Raw

variable {I : Type u} {K : Type w}

noncomputable section
open scoped Classical

/-- Restriction by one matrix at each site, expressed in the chosen bases. -/
abbrev Restricts [Fintype I] [CommSemiring K] (X Y : Raw.{v} I K) :=
  Crossing.IsRestriction X.coeff Y.coeff

/-- The equivalence relation used to form the tensor semiring. -/
def Equivalent [Fintype I] [CommSemiring K] (X Y : Raw.{v} I K) : Prop :=
  X.Restricts Y ∧ Y.Restricts X

/-- Mutual restriction is a setoid by composition of local matrices. -/
def setoid (I : Type u) (K : Type w) [Fintype I] [CommSemiring K] : Setoid (Raw.{v} I K) where
  r := Equivalent
  iseqv := ⟨fun X => ⟨restrict_refl X.coeff, restrict_refl X.coeff⟩,
    fun h => And.symm h, fun h g => ⟨restrict_trans h.1 g.1, restrict_trans g.2 h.2⟩⟩

/-- Relabeling each coordinate basis by a bijection preserves mutual restriction. -/
theorem reindex_equivalent [Fintype I] [CommSemiring K] {X Y : Raw.{v} I K}
    (e : ∀ i, X.Leg i ≃ Y.Leg i) (h : ∀ x, X.coeff x = Y.coeff (fun i => e i (x i))) :
    X.Equivalent Y := by
  refine ⟨restrict_of_equiv e h, restrict_of_equiv (fun i => (e i).symm) ?_⟩
  intro y
  simpa using (h (fun i => (e i).symm (y i))).symm

/-- The empty local format represents the additive identity. -/
def zero (I : Type u) (K : Type w) [Zero K] : Raw.{v} I K :=
  ⟨fun _ => PEmpty, fun _ => inferInstance, fun _ => 0⟩

/-- The scalar unit has one basis vector at each site. -/
def one (I : Type u) (K : Type w) [One K] : Raw.{v} I K :=
  ⟨fun _ => PUnit, fun _ => inferInstance, fun _ => 1⟩

/-- Tensor multiplication groups the two local factors at each site. -/
def mul [Mul K] (X Y : Raw.{v} I K) : Raw.{v} I K :=
  ⟨fun i => X.Leg i × Y.Leg i, fun _ => inferInstance,
    fun x => X.coeff (fun i => (x i).1) * Y.coeff (fun i => (x i).2)⟩

/-- The common-label diagonal, with one summand per label. -/
def diagonal (I : Type u) (K : Type w) (α : Type v) [Fintype α] [CommSemiring K] : Raw.{v} I K :=
  ⟨fun _ => α, fun _ => inferInstance, fun x => ∑ a : α, if x = fun _ => a then 1 else 0⟩

end
end Raw

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite-party diagonal bounds and simultaneous extension constraints

Each coordinate tensor is a restriction of the full diagonal indexed by its
coordinate positions. Conversely a nonzero coefficient supplies a restriction
to the scalar unit. The resulting bounds give compactness for spectral
evaluations, which lets the old tensor prices in a site extension be prescribed
simultaneously once every finite list can be matched.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

section

namespace Crossing

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {B : I → Type*} [∀ i, Fintype (B i)]

/-- Expand a tensor in the local coordinate bases. A common diagonal label
selects the entire coordinate tuple. A distinguished site supplies its coefficient. -/
theorem restricts_from_coordinate_diagonal_equiv {L : Type*} [Fintype L]
    (e : L ≃ (∀ i, B i)) (T : (∀ i, B i) → K) :
    IsRestriction T (basisTensor (I := I) (fun (l : L) _ ↦ l)) := by
  classical
  let o : I := Classical.choice inferInstance
  let M (i : I) (b : B i) (a : ∀ i, B i) : K :=
    (if b = a i then 1 else 0) * (if i = o then T a else 1)
  apply (restriction_basisTensor_iff _ _).mpr
  refine ⟨fun i b l ↦ M i b (e l), fun b ↦ ?_⟩
  have hprod (a : ∀ i, B i) :
      (∏ i, M i (b i) a) = if b = a then T a else 0 := by
    simp only [M, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
    simp
  rw [e.sum_comp (fun a ↦ ∏ i, M i (b i) a)]
  simp [hprod]

/-- A single nonzero coefficient makes the scalar unit a local linear image. -/
theorem unit_restricts_of_nonzero {T : (∀ i, B i) → K} (h : T ≠ 0) :
    IsRestriction (fun _ : I → PUnit ↦ (1 : K)) T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T a ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  let o : I := Classical.choice inferInstance
  let M (i : I) (_ : PUnit) (b : B i) : K :=
    (if b = a i then 1 else 0) * (if i = o then (T a)⁻¹ else 1)
  refine ⟨M, fun _ ↦ ?_⟩
  have hprod (b : ∀ i, B i) :
      (∏ i, M i PUnit.unit (b i)) = if b = a then (T a)⁻¹ else 0 := by
    simp only [M, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
    simp
  simp [hprod, mul_ite, ha]

end Crossing

namespace SiteTensor.Raw

universe v

/-- A concrete diagonal of finite size supplies every coefficient array,
even if the coordinate spaces and the set of sites use different universes. -/
theorem restricts_diagonal (I : Type*) [Fintype I] [Nonempty I]
    {K : Type*} [Field K] (X : Raw.{v} I K) :
    X.Restricts (diagonal I K (ULift.{v} (Fin (Fintype.card (∀ i, X.Leg i))))) := by
  classical
  let e : ULift.{v} (Fin (Fintype.card (∀ i, X.Leg i))) ≃ (∀ i, X.Leg i) :=
    Equiv.ulift.trans (Fintype.equivFin _).symm
  have h := Crossing.restricts_from_coordinate_diagonal_equiv e X.coeff
  unfold Crossing.basisTensor at h
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  simp only [diagonal]
  congr 1
  funext a
  split_ifs <;> simp_all

/-- Conversely the multiplicative unit is a restriction of every nonzero tensor. -/
theorem one_restricts_of_nonzero {I : Type*} [Fintype I] [Nonempty I]
    {K : Type*} [Field K] (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    (one I K).Restricts X :=
  Crossing.unit_restricts_of_nonzero h

end SiteTensor.Raw

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_SumDef
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct sums in coordinates

The direct sum of tensors extends their coefficient functions by zero along the
two summand inclusions at every site and adds the resulting coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

noncomputable section

variable {X Y Z K : Type*} [Fintype X]

/-- Push coefficients forward by summing on fibers. -/
def pushCoeff [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ x, if f x = y then T x else 0

/-- Successive pushes sum over the fibers of the composite. -/
theorem pushCoeff_comp [AddCommMonoid K] [Fintype Y]
    (g : Y → Z) (f : X → Y) (T : X → K) :
    pushCoeff g (pushCoeff f T) = pushCoeff (g ∘ f) T := by
  funext z
  unfold pushCoeff
  have hs (y : Y) : (if g y = z then ∑ x, if f x = y then T x else 0 else 0) =
      ∑ x, if g y = z then if f x = y then T x else 0 else 0 := by
    by_cases h : g y = z <;> simp [h]
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- Fiberwise summation preserves addition. -/
theorem pushCoeff_add [AddCommMonoid K] (f : X → Y) (T U : X → K) :
    pushCoeff f (T + U) = pushCoeff f T + pushCoeff f U := by
  funext y
  simp only [pushCoeff, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp

/-- A bijection transports each coefficient to its new index. -/
theorem pushCoeff_equiv [AddCommMonoid K] (e : X ≃ Y) (T : X → K) (y : Y) :
    pushCoeff e T y = T (e.symm y) := by
  simp [pushCoeff, ← e.eq_symm_apply]

/-- Contracting a pushed tensor pulls the test coefficients back. -/
theorem sum_pushCoeff_mul [Semiring K] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, pushCoeff f T y * g y = ∑ x, T x * g (f x) := by
  simp only [pushCoeff, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

variable {I : Type*} [Fintype I] {A B : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [AddCommMonoid K]

/-- Block direct sum, with a copy of the summand label at every site. -/
def sumCoeff (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (y : ∀ i, A i ⊕ B i) : K :=
  pushCoeff (fun x i => Sum.inl (x i)) T y + pushCoeff (fun x i => Sum.inr (x i)) U y

/-- The all-left block carries the first tensor. -/
theorem sumCoeff_inl [Nonempty I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, A i) : sumCoeff T U (fun i => Sum.inl (x i)) = T x := by
  have hl (y : ∀ i, A i) : (fun i => (Sum.inl (y i) : A i ⊕ B i)) =
      (fun i => Sum.inl (x i)) ↔ y = x := by
    simp [funext_iff]
  have hr (y : ∀ i, B i) : (fun i => (Sum.inr (y i) : A i ⊕ B i)) ≠
      (fun i => Sum.inl (x i)) := by
    intro h
    cases congrFun h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- The all-right block carries the second tensor. -/
theorem sumCoeff_inr [Nonempty I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, B i) : sumCoeff T U (fun i => Sum.inr (x i)) = U x := by
  have hr (y : ∀ i, B i) : (fun i => (Sum.inr (y i) : A i ⊕ B i)) =
      (fun i => Sum.inr (x i)) ↔ y = x := by
    simp [funext_iff]
  have hl (y : ∀ i, A i) : (fun i => (Sum.inl (y i) : A i ⊕ B i)) ≠
      (fun i => Sum.inr (x i)) := by
    intro h
    cases congrFun h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- Every mixed block has zero coefficient. -/
theorem sumCoeff_mixed (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (y : ∀ i, A i ⊕ B i)
    (hl : ∀ x : ∀ i, A i, (fun i => Sum.inl (x i)) ≠ y)
    (hr : ∀ x : ∀ i, B i, (fun i => Sum.inr (x i)) ≠ y) :
    sumCoeff T U y = 0 := by
  simp [sumCoeff, pushCoeff, hl, hr]

end

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_AddLaws
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relabeling laws for direct sums of site tensors
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

variable {I K : Type*} [Fintype I] [AddCommMonoid K]
variable {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]

theorem pushCoeff_relabel {X Y Z : Type*} [Fintype X]
    (e : Y ≃ Z) (f : X → Y) (g : X → Z) (h : ∀ x, e (f x) = g x)
    (T : X → K) (y : Y) : pushCoeff f T y = pushCoeff g T (e y) := by
  classical
  unfold pushCoeff
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← h, e.injective.eq_iff]

theorem pushCoeff_add_apply {X Y : Type*} [Fintype X]
    (f : X → Y) (T U : X → K) (y : Y) :
    pushCoeff f (fun x => T x + U x) y = pushCoeff f T y + pushCoeff f U y :=
  congrFun (pushCoeff_add f T U) y

/-- Interchanging the two summands interchanges their tags at every site. -/
theorem sumCoeff_comm (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, A i ⊕ B i) :
    sumCoeff T U x = sumCoeff U T (fun i => Equiv.sumComm _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumComm (A i) (B i)
  unfold sumCoeff
  rw [add_comm]
  exact congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) U x)
    (pushCoeff_relabel e _ _ (fun _ => rfl) T x)

/-- Reassociating three direct summands reassociates their tags site by site. -/
theorem sumCoeff_assoc (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (V : (∀ i, C i) → K)
    (x : ∀ i, (A i ⊕ B i) ⊕ C i) :
    sumCoeff (sumCoeff T U) V x =
      sumCoeff T (sumCoeff U V) (fun i => Equiv.sumAssoc _ _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumAssoc (A i) (B i) (C i)
  unfold sumCoeff
  simp_rw [pushCoeff_add_apply, pushCoeff_comp, add_assoc]
  exact congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) T x)
    (congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) U x)
      (pushCoeff_relabel e _ _ (fun _ => rfl) V x))

/-- Adding the tensor with empty local bases on the right preserves coefficients. -/
theorem sumCoeff_zero [∀ i, IsEmpty (B i)] (T : (∀ i, A i) → K) (x : ∀ i, A i ⊕ B i) :
    sumCoeff T (0 : (∀ i, B i) → K) x = T (fun i => Equiv.sumEmpty _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumEmpty (A i) (B i)
  unfold sumCoeff
  rw [pushCoeff_relabel e _ (Equiv.refl _) (fun _ => rfl) T, pushCoeff_equiv]
  simp only [pushCoeff, Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
  rfl

/-- Adding the tensor with empty local bases on the left preserves coefficients. -/
theorem zero_sumCoeff [∀ i, IsEmpty (A i)] (U : (∀ i, B i) → K) (x : ∀ i, A i ⊕ B i) :
    sumCoeff (0 : (∀ i, A i) → K) U x = U (fun i => Equiv.emptySum _ _ (x i)) := by
  rw [sumCoeff_comm, sumCoeff_zero]
  rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Distrib
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor product distributes over the direct sum

The relabeling at each site sends a paired index with a left (respectively,
right) tag to a left (respectively, right) tagged pair. All sites must choose
the same tag for a coefficient of the direct sum to contribute.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {I K : Type*} [Fintype I] [Nonempty I] [CommSemiring K]
  {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]

/-- Left distributivity of the coefficient tensor product over the direct
sum, up to the canonical relabeling at each site. -/
theorem sumCoeff_product_distrib (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (V : (∀ i, C i) → K) (x : ∀ i, A i × (B i ⊕ C i)) :
    T (fun i => (x i).1) * sumCoeff U V (fun i => (x i).2) =
      sumCoeff (fun y : ∀ i, A i × B i => T (fun i => (y i).1) * U (fun i => (y i).2))
        (fun y : ∀ i, A i × C i => T (fun i => (y i).1) * V (fun i => (y i).2))
        (fun i => Equiv.prodSumDistrib _ _ _ (x i)) := by
  classical
  let u (i : I) := (x i).1
  let v (i : I) := (x i).2
  change T u * sumCoeff U V v = sumCoeff _ _ (fun i => Equiv.prodSumDistrib _ _ _ (u i, v i))
  generalize v = w
  by_cases hl : ∃ y : ∀ i, B i, (fun i => Sum.inl (y i)) = w
  · obtain ⟨y, rfl⟩ := hl
    simp only [Equiv.prodSumDistrib_apply_left, sumCoeff_inl]
  by_cases hr : ∃ y : ∀ i, C i, (fun i => Sum.inr (y i)) = w
  · obtain ⟨y, rfl⟩ := hr
    simp only [Equiv.prodSumDistrib_apply_right, sumCoeff_inr]
  have hleft (z : ∀ i, A i × B i) :
      (fun i => Sum.inl (z i)) ≠ (fun i => Equiv.prodSumDistrib _ _ _ (u i, w i)) := by
    intro eq
    refine hl ⟨fun i => (z i).2, funext fun i => ?_⟩
    have h := congrArg (fun t => ((Equiv.prodSumDistrib (A i) (B i) (C i)).symm t).2)
      (congrFun eq i)
    simpa using h
  have hright (z : ∀ i, A i × C i) :
      (fun i => Sum.inr (z i)) ≠ (fun i => Equiv.prodSumDistrib _ _ _ (u i, w i)) := by
    intro eq
    refine hr ⟨fun i => (z i).2, funext fun i => ?_⟩
    have h := congrArg (fun t => ((Equiv.prodSumDistrib (A i) (B i) (C i)).symm t).2)
      (congrFun eq i)
    simpa using h
  rw [sumCoeff_mixed _ _ _ (not_exists.mp hl) (not_exists.mp hr),
    sumCoeff_mixed _ _ _ hleft hright, mul_zero]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_MulLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplication laws for finite tensors up to mutual restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I K : Type*} [Fintype I] [CommSemiring K]

/-- The tensor product is associative after relabeling the paired bases. -/
theorem mul_assoc_equivalent (X Y Z : Raw I K) :
    ((X.mul Y).mul Z).Equivalent (X.mul (Y.mul Z)) := by
  apply reindex_equivalent (fun _ => Equiv.prodAssoc _ _ _)
  intro x
  apply mul_assoc

/-- Swapping the local product factors commutes the tensor product. -/
theorem mul_comm_equivalent (X Y : Raw I K) :
    (X.mul Y).Equivalent (Y.mul X) := by
  apply reindex_equivalent (fun _ => Equiv.prodComm _ _)
  intro x
  apply mul_comm

/-- Dropping the singleton basis index identifies a unit product with its other factor. -/
theorem one_mul_equivalent (X : Raw I K) : ((one I K).mul X).Equivalent X := by
  apply reindex_equivalent (fun _ => Equiv.punitProd _)
  intro x
  apply one_mul

/-- Tensoring with the empty tensor gives an empty basis at each site. -/
theorem zero_mul_equivalent [Nonempty I] (X : Raw I K) :
    ((zero I K).mul X).Equivalent (zero I K) := by
  apply reindex_equivalent (fun _ => Equiv.pemptyProd _)
  intro x
  exact (x (Classical.arbitrary I)).1.elim

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Product
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Products preserve tensor restriction

The site matrices for two restrictions act on paired basis indices by their
Kronecker products.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

variable {I F : Type*} [Fintype I] [CommSemiring F]
  {A B C D : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- The tensor product of two local restrictions is a local restriction. -/
theorem restrict_product
    {X : (∀ i, A i) → F} {Y : (∀ i, B i) → F}
    {X' : (∀ i, C i) → F} {Y' : (∀ i, D i) → F}
    (hX : Crossing.IsRestriction X' X) (hY : Crossing.IsRestriction Y' Y) :
    Crossing.IsRestriction
      (fun a : ∀ i, C i × D i => X' (fun i => (a i).1) * Y' (fun i => (a i).2))
      (fun a : ∀ i, A i × B i => X (fun i => (a i).1) * Y (fun i => (a i).2)) := by
  classical
  obtain ⟨M, hM⟩ := hX
  obtain ⟨N, hN⟩ := hY
  refine ⟨fun i x a => M i x.1 a.1 * N i x.2 a.2, fun x => ?_⟩
  dsimp
  rw [hM, hN, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I A B).symm _ _ fun a => ?_
  simp only [Finset.prod_mul_distrib]
  ac_rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Ops
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct sum of finite coefficient tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe v u w

variable {I : Type u} {K : Type w} [Fintype I]

/-- The direct sum uses a disjoint union at every site. -/
noncomputable def add [AddCommMonoid K] (X Y : Raw.{v} I K) : Raw.{v} I K :=
  ⟨fun i => X.Leg i ⊕ Y.Leg i, fun _ => inferInstance, sumCoeff X.coeff Y.coeff⟩

/-- Tensoring the local restricting maps restricts a product. -/
theorem mul_restricts [CommSemiring K] {X Y U V : Raw.{v} I K}
    (h : X.Restricts Y) (h' : U.Restricts V) : (X.mul U).Restricts (Y.mul V) :=
  restrict_product h h'

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Quotient
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor classes ordered by restriction

Mutual restriction identifies precisely those tensors with the same upper and lower
bounds in the local restriction preorder.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

/-- Finite site tensors up to mutual restriction. -/
def TensorClass (I : Type u) (K : Type w) [Fintype I] [CommSemiring K] :=
  Quotient (Raw.setoid.{v} I K)

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

/-- Pass a coefficient tensor to its class under mutual restriction. -/
def ofRaw (X : Raw.{v} I K) : TensorClass.{v} I K :=
  Quotient.mk _ X

@[simp] theorem ofRaw_eq_iff {X Y : Raw.{v} I K} :
    ofRaw X = ofRaw Y ↔ X.Equivalent Y := Quotient.eq

instance instLETensorClass : LE (TensorClass.{v} I K) where
  le := Quotient.lift₂ Raw.Restricts fun _ _ _ _ hX hY => propext
    ⟨fun h => restrict_trans hX.2 (restrict_trans h hY.1),
     fun h => restrict_trans hX.1 (restrict_trans h hY.2)⟩

@[simp] theorem ofRaw_le_iff {X Y : Raw.{v} I K} :
    ofRaw X ≤ ofRaw Y ↔ X.Restricts Y := Iff.rfl

instance instPartialOrderTensorClass : PartialOrder (TensorClass.{v} I K) where
  le_refl X := Quotient.inductionOn X fun x => restrict_refl x.coeff
  le_trans X Y Z := Quotient.inductionOn₃ X Y Z fun _ _ _ => restrict_trans
  le_antisymm X Y := Quotient.inductionOn₂ X Y fun _ _ h g => Quotient.sound ⟨h, g⟩

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Sum
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct sums preserve tensor restrictions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I : Type*} [Fintype I] {K : Type*} [CommSemiring K]
variable {A B C D : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Fintype (C i)] [∀ i, Fintype (D i)]

omit [∀ i, Fintype (C i)] in
/-- Pushing output indices after a restriction sums the rows of each local matrix
over the corresponding fibers. -/
theorem pushCoeff_restriction {X : (∀ i, B i) → K} {T : (∀ i, A i) → K}
    (M : ∀ i, B i → A i → K)
    (hM : ∀ x, X x = ∑ a, T a * ∏ i, M i (x i) (a i))
    (f : ∀ i, B i → C i) (y : ∀ i, C i) :
    pushCoeff (fun x i => f i (x i)) X y =
      ∑ a, T a * ∏ i, ∑ b, if f i b = y i then M i b (a i) else 0 := by
  simp only [Fintype.prod_sum, Finset.mul_sum, Fintype.prod_ite_zero, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  unfold pushCoeff
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hM x, funext_iff]
  split <;> simp [*]

/-- Apply the two given restrictions on their respective diagonal blocks. -/
theorem restrict_sum {X : (∀ i, B i) → K} {Y : (∀ i, D i) → K}
    {T : (∀ i, A i) → K} {U : (∀ i, C i) → K}
    (h : IsRestriction X T) (h' : IsRestriction Y U) :
    IsRestriction (sumCoeff X Y) (sumCoeff T U) := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨N, hN⟩ := h'
  let L (i : I) : B i ⊕ D i → A i ⊕ C i → K
    | .inl b, .inl a => M i b a
    | .inr d, .inr c => N i d c
    | _, _ => 0
  refine ⟨L, fun y => ?_⟩
  simp only [sumCoeff, add_mul, Finset.sum_add_distrib, sum_pushCoeff_mul]
  rw [pushCoeff_restriction M hM, pushCoeff_restriction N hN]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => congrArg (T a * ·) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    cases y i <;> simp [L]
  · refine Finset.sum_congr rfl fun c _ => congrArg (U c * ·) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    cases y i <;> simp [L]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorSemiring
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The semiring of tensors up to mutual restriction

The sites, coefficient semiring, and finite coordinate spaces at each site
are arbitrary. Addition is the block direct sum and multiplication is the
tensor product grouped at each site. Both operations preserve local restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

noncomputable section

instance instAddTensorClass : Add (TensorClass.{v} I K) where
  add := Quotient.map₂ Raw.add fun _ _ h _ _ g =>
    ⟨restrict_sum h.1 g.1, restrict_sum h.2 g.2⟩

instance instMulTensorClass : Mul (TensorClass.{v} I K) where
  mul := Quotient.map₂ Raw.mul fun _ _ h _ _ g =>
    ⟨Raw.mul_restricts h.1 g.1, Raw.mul_restricts h.2 g.2⟩

instance instZeroTensorClass : Zero (TensorClass.{v} I K) := ⟨ofRaw (Raw.zero I K)⟩
instance instOneTensorClass : One (TensorClass.{v} I K) := ⟨ofRaw (Raw.one I K)⟩

@[simp] theorem ofRaw_add (X Y : Raw.{v} I K) : ofRaw (X.add Y) = ofRaw X + ofRaw Y := rfl

@[simp] theorem ofRaw_mul (X Y : Raw.{v} I K) : ofRaw (X.mul Y) = ofRaw X * ofRaw Y := rfl

@[simp] theorem ofRaw_zero : ofRaw (Raw.zero.{v} I K) = 0 := rfl

@[simp] theorem ofRaw_one : ofRaw (Raw.one.{v} I K) = 1 := rfl

theorem class_add_comm (X Y : TensorClass.{v} I K) : X + Y = Y + X :=
  Quotient.inductionOn₂ X Y fun x y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.sumComm _ _) (sumCoeff_comm x.coeff y.coeff)

theorem class_zero_add (X : TensorClass.{v} I K) : 0 + X = X := by
  let (i : I) : IsEmpty ((Raw.zero.{v} I K).Leg i) := inferInstanceAs (IsEmpty PEmpty)
  exact
  Quotient.inductionOn X fun x => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.emptySum _ _) (zero_sumCoeff x.coeff)

theorem class_mul_comm (X Y : TensorClass.{v} I K) : X * Y = Y * X :=
  Quotient.inductionOn₂ X Y fun x y => Quotient.sound (x.mul_comm_equivalent y)

theorem class_one_mul (X : TensorClass.{v} I K) : 1 * X = X :=
  Quotient.inductionOn X fun x => Quotient.sound (x.one_mul_equivalent)

variable [Nonempty I]

theorem class_zero_mul (X : TensorClass.{v} I K) : 0 * X = 0 :=
  Quotient.inductionOn X fun x => Quotient.sound (x.zero_mul_equivalent)

theorem class_left_distrib (X Y Z : TensorClass.{v} I K) :
    X * (Y + Z) = X * Y + X * Z :=
  Quotient.inductionOn₃ X Y Z fun x y z => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.prodSumDistrib _ _ _)
      (sumCoeff_product_distrib x.coeff y.coeff z.coeff)

/-- The restriction classes form the tensor semiring of the manuscript. -/
instance instCommSemiringTensorClass : CommSemiring (TensorClass.{v} I K) where
  add_assoc X Y Z := Quotient.inductionOn₃ X Y Z fun x y z => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.sumAssoc _ _ _) (sumCoeff_assoc x.coeff y.coeff z.coeff)
  add_comm := class_add_comm
  zero_add := class_zero_add
  add_zero X := (class_add_comm X 0).trans (class_zero_add X)
  nsmul := nsmulRec
  mul_assoc X Y Z := Quotient.inductionOn₃ X Y Z fun x y z =>
    Quotient.sound (x.mul_assoc_equivalent y z)
  mul_comm := class_mul_comm
  one_mul := class_one_mul
  mul_one X := (class_mul_comm X 1).trans (class_one_mul X)
  zero_mul := class_zero_mul
  mul_zero X := (class_mul_comm X 0).trans (class_zero_mul X)
  left_distrib := class_left_distrib
  right_distrib X Y Z := by rw [class_mul_comm, class_left_distrib, class_mul_comm Z X, class_mul_comm Z Y]

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Nonzero
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Nonzero tensors up to restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} [Fintype I] {K : Type w}

section Semiring

variable [CommSemiring K]

/-- A tensor represents zero precisely when every coefficient vanishes. -/
theorem ofRaw_eq_zero_iff (X : Raw.{v} I K) : ofRaw X = 0 ↔ X.coeff = 0 := by
  change ofRaw X = ofRaw (Raw.zero I K) ↔ _
  rw [ofRaw_eq_iff]
  constructor
  · rintro ⟨⟨M, hM⟩, _⟩
    funext x
    simpa [Raw.zero] using hM x
  · intro h
    constructor
    · refine ⟨fun _ _ _ => 0, fun x => ?_⟩
      simp [Raw.zero, h]
    · refine ⟨fun _ _ _ => 0, fun y => ?_⟩
      simp [Raw.zero, h]

instance instNontrivialTensorClassOfNonempty [Nonempty I] [Nontrivial K] : Nontrivial (TensorClass.{v} I K) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h' := (ofRaw_eq_zero_iff (Raw.one.{v} I K)).mp h
  exact one_ne_zero (congrFun h' (fun _ => PUnit.unit))

instance instNoZeroDivisorsTensorClassOfNonempty [Nonempty I] [NoZeroDivisors K] : NoZeroDivisors (TensorClass.{v} I K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} := by
    induction a using Quotient.inductionOn with | h X =>
    induction b using Quotient.inductionOn with | h Y =>
    change ofRaw (X.mul Y) = 0 → ofRaw X = 0 ∨ ofRaw Y = 0
    simp only [ofRaw_eq_zero_iff]
    intro h
    by_cases hX : X.coeff = 0
    · exact Or.inl hX
    · apply Or.inr
      obtain ⟨x, hx⟩ : ∃ x, X.coeff x ≠ 0 := by
        by_contra! h0
        exact hX (funext h0)
      funext y
      exact (mul_eq_zero.mp (congrFun h (fun i => (x i, y i)))).resolve_left hx

end Semiring

/-- A nonzero class dominates the unit, by contracting onto a nonzero coefficient. -/
theorem one_le_of_ne_zero [Nonempty I] [Field K] {X : TensorClass.{v} I K}
    (h : X ≠ 0) : 1 ≤ X := by
  induction X using Quotient.inductionOn with
  | h x =>
    exact x.one_restricts_of_nonzero (fun h0 => h ((ofRaw_eq_zero_iff x).mpr h0))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_RawLogPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scaled logarithmic prices on finite-site tensor classes

A nonzero field tensor restricts to the scalar unit, so every normalized point takes
values in `{0} ∪ [1,∞)`. Lean's convention `log 0 = 0` therefore extends a log
price monotonically to the zero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))

/-- The price of a raw tensor at a normalized spectral point and a common scale. -/
def rawLogPrice (c : ℝ) (X : Raw.{v} I K) : ℝ :=
  c * Real.logb 2 (φ.val (ofRaw X) : ℝ)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_DiagonalRaw
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal tensors and their direct sums -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe v
variable (I K : Type*) [Fintype I] [CommSemiring K]

/-- The common-label diagonal only depends on the label type up to equivalence. -/
theorem diagonal_equiv {α β : Type v} [Fintype α] [Fintype β] (e : α ≃ β) :
    (diagonal I K α).Equivalent (diagonal I K β) := by
  classical
  apply reindex_equivalent (fun _ => e)
  intro (x : I → α)
  simp only [diagonal]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have h : (fun i => e (x i)) = (fun _ => e a) ↔ x = (fun _ => a) := by
    simp [funext_iff]
  congr! 1
  exact h.symm

/-- The empty diagonal is the zero tensor. -/
theorem diagonal_empty_equivalent :
    (diagonal I K PEmpty.{v + 1}).Equivalent (zero I K) := by
  classical
  apply reindex_equivalent (fun _ => Equiv.refl _)
  intro x
  simp [diagonal]

/-- The one-label diagonal is the scalar unit. -/
theorem diagonal_unit_equivalent :
    (diagonal I K PUnit.{v + 1}).Equivalent (one I K) := by
  classical
  apply reindex_equivalent (X := diagonal I K _) (Y := one I K) (fun _ => Equiv.refl _)
  intro (x : I → PUnit.{v + 1})
  simp [diagonal, one, Subsingleton.elim x (fun _ => PUnit.unit)]

theorem push_constant_labels (α : Type v) [Fintype α] {Y : Type*}
    (f : (I → α) → Y) (y : Y) :
    pushCoeff f (diagonal I K α).coeff y =
      ∑ a : α, if f (fun _ => a) = y then 1 else 0 := by
  classical
  let c (a : α) : I → α := fun _ => a
  have hc : (diagonal I K α).coeff = pushCoeff c (fun _ => 1) := by
    funext x
    apply Finset.sum_congr rfl
    intro a _
    change (if x = c a then (1 : K) else 0) = (if c a = x then 1 else 0)
    congr! 1
    exact eq_comm
  rw [hc, pushCoeff_comp]
  rfl

/-- A direct sum of diagonals has all the labels of the disjoint union. -/
theorem diagonal_sum_equivalent (α β : Type v) [Fintype α] [Fintype β] :
    ((diagonal I K α).add (diagonal I K β)).Equivalent (diagonal I K (α ⊕ β)) := by
  classical
  apply reindex_equivalent (X := (diagonal I K α).add (diagonal I K β))
    (Y := diagonal I K (α ⊕ β)) (fun _ => Equiv.refl _)
  intro (x : I → α ⊕ β)
  let f (y : I → α) (i : I) : α ⊕ β := Sum.inl (y i)
  let g (y : I → β) (i : I) : α ⊕ β := Sum.inr (y i)
  change pushCoeff f (diagonal I K α).coeff x +
    pushCoeff g (diagonal I K β).coeff x = (diagonal I K (α ⊕ β)).coeff x
  rw [push_constant_labels I K α, push_constant_labels I K β]
  simp only [diagonal, Fintype.sum_sum_type]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro a _ <;>
    congr! 1 <;> exact eq_comm

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Diagonal
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural numbers in the tensor semiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [CommSemiring K]

/-- A natural number in the tensor semiring is the class of the common-label
diagonal of that size. -/
@[simp] theorem ofRaw_diagonal_eq_natCast (α : Type v) [Fintype α] :
    ofRaw (Raw.diagonal I K α) = (Fintype.card α : TensorClass.{v} I K) := by
  classical
  refine Fintype.induction_empty_option (P := fun β _ =>
    ofRaw (Raw.diagonal I K β) = (Fintype.card β : TensorClass.{v} I K)) ?_ ?_ ?_ α
  · intro β γ _ e ih
    let := Fintype.ofEquiv γ e.symm
    rw [← Fintype.card_congr e, ← ih]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_equiv I K e.symm)
  · rw [Fintype.card_pempty, Nat.cast_zero, ← ofRaw_zero]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_empty_equivalent I K)
  · intro β _ ih
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, ← ih, ← ofRaw_one]
    have h := Raw.diagonal_equiv I K (Equiv.optionEquivSumPUnit.{v} β)
    rw [ofRaw_eq_iff.mpr h, ← ofRaw_eq_iff.mpr (Raw.diagonal_sum_equivalent I K β PUnit.{v + 1}),
      ofRaw_add, ofRaw_eq_iff.mpr (Raw.diagonal_unit_equivalent I K)]

@[simp] theorem ofRaw_diagonal_fin_eq_natCast (n : ℕ) :
    ofRaw (Raw.diagonal I K (Fin n)) = (n : TensorClass.{0} I K) := by
  simpa only [Fintype.card_fin] using ofRaw_diagonal_eq_natCast I K (Fin n)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_Push
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Padding the local coordinate spaces with zeros -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I K : Type*} [Fintype I] [CommSemiring K]
variable {A B : I → Type*} [∀ i, Fintype (A i)]

/-- Pushing the coefficients along local functions is a restriction, with each
basis vector sent to the basis vector indexed by its image. -/
theorem pushCoeff_restricts (f : ∀ i, A i → B i) (X : (∀ i, A i) → K) :
    IsRestriction (pushCoeff (fun x i => f i (x i)) X) X := by
  refine ⟨fun i b a => if f i a = b then 1 else 0, fun x => ?_⟩
  simp only [pushCoeff, Fintype.prod_boole, ← funext_iff, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp_all

/-- An injection of basis indices at each site pads a tensor with zeros.
The coordinate projections restrict the padded tensor back to the original. -/
theorem equivalent_pushCoeff [∀ i, Fintype (B i)] (f : ∀ i, A i ↪ B i)
    (X : (∀ i, A i) → K) :
    IsRestriction X (pushCoeff (fun x i => f i (x i)) X) ∧
    IsRestriction (pushCoeff (fun x i => f i (x i)) X) X := by
  refine ⟨?_, pushCoeff_restricts (fun i => f i) X⟩
  refine ⟨fun i a b => if b = f i a then 1 else 0, fun x => ?_⟩
  rw [sum_pushCoeff_mul]
  simp [Fintype.prod_boole, ← funext_iff, mul_ite]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralSpace
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices of tensors placed in a metric space

Each tensor has one finite-dimensional coordinate space per index. A map of the
indices groups all factors in each fiber at one site, including the scalar slot
of an empty fiber. Thus prices indexed by arbitrary lists of sites also handle
collisions, relabelings and insertion of trivial slots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
section

namespace SiteTensor.Raw

variable {I J K : Type*} [Fintype I]

/-- Group the local coordinates over the fibers of a placement. -/
def group (T : SiteTensor.Raw I K) (σ : I → J) : SiteTensor.Raw J K where
  Leg := fun j => (i : {i : I // σ i = j}) → T.Leg i.1
  finiteLeg := fun _ => inferInstance
  coeff := fun x => T.coeff (fun i => x (σ i) ⟨i, rfl⟩)

/-- Grouping sites preserves the underlying array of coefficients up to a bijection. -/
theorem group_ne_zero_iff [Zero K] (T : SiteTensor.Raw I K) (σ : I → J) :
    (T.group σ).coeff ≠ 0 ↔ T.coeff ≠ 0 := by
  constructor
  · intro h hzero
    exact h (funext fun x => congrFun hzero _)
  · intro h hzero
    apply h
    exact funext fun x => congrFun hzero (fun _ i => x i.1)

end SiteTensor.Raw

open SiteTensor

/-- Prices of finite nonzero placed tensors over a fixed field, with the price at
the zero tensor extended by zero. The normalization is the price of the binary
diagonal on the occupied sites. The transport and diameter bounds are the
corresponding estimates in the manuscript's preliminaries. -/
structure SpectralPlacementPrices (K : Type*) [Field K] (X : Type*) [PseudoMetricSpace X] where
  price {I : Type} [Fintype I] (T : Raw.{0} I K) (x : I → X) : ℝ
  zero_tensor {I : Type} [Fintype I] (T : Raw.{0} I K) (h : T.coeff = 0) (x : I → X) :
    price T x = 0
  collapsed {I : Type} [Fintype I] (T : Raw.{0} I K) (p : X) : price T (fun _ => p) = 0
  group {I J : Type} [Fintype I] [Fintype J] (T : Raw.{0} I K) (σ : I → J) (x : J → X) :
    price T (x ∘ σ) = price (T.group σ) x
  wire (x : Fin 2 → X) : price (Raw.diagonal (Fin 2) K (Fin 2)) x = dist (x 0) (x 1)
  transport {I : Type} [Fintype I] (T : Raw.{0} I K) (x y : I → X) :
    dist (price T x) (price T y) ≤ ∑ i, dist (x i) (y i) * Real.logb 2 (Fintype.card (T.Leg i))
  dist_le_diagonal {I : Type} [Fintype I] (x : I → X) (i j : I) :
    dist (x i) (x j) ≤ price (Raw.diagonal I K (Fin 2)) x
  normalized {I : Type} [Fintype I] [Nontrivial I] (x : I ↪ X) :
    ∃ φ : normalizedSpectrum (fun a b : TensorClass.{0} I K => a ≤ b), ∀ T : Raw.{0} I K,
      T.coeff ≠ 0 → price T x =
        price (Raw.diagonal I K (Fin 2)) x * Real.logb 2 (φ.val (ofRaw T) : ℝ)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorGroupRaw
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping local indices along a placement

A matrix acting at an occupied site is the tensor product of the matrices
on its preimages. This makes grouping monotone for arbitrary placements.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

/-- Regrouping a coordinate tuple over the fibers of a placement is a bijection. -/
def groupIndexEquiv {I J : Type*} (σ : I → J) (A : I → Type*) :
    (∀ i, A i) ≃ (∀ j, (t : {i // σ i = j}) → A t.1) :=
  Equiv.piCongrFiberwise (fun _ => Equiv.refl _)

@[simp] theorem groupIndexEquiv_apply {I J : Type*} (σ : I → J) (A : I → Type*)
    (a : ∀ i, A i) (j : J) (t : {i // σ i = j}) : groupIndexEquiv σ A a j t = a t.1 := rfl

@[simp] theorem groupIndexEquiv_symm_apply {I J : Type*} (σ : I → J) (A : I → Type*)
    (a : ∀ j, (t : {i // σ i = j}) → A t.1) (i : I) :
    (groupIndexEquiv σ A).symm a i = a (σ i) ⟨i, rfl⟩ := rfl

namespace Raw

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]

/-- Grouped matrices are Kronecker products inside each fiber of the placement. -/
theorem group_restricts (σ : I → J) {X Y : Raw I K} (h : X.Restricts Y) :
    (X.group σ).Restricts (Y.group σ) := by
  classical
  obtain ⟨M, hM⟩ := h
  refine ⟨fun j b a => ∏ i : {i // σ i = j}, M i.1 (b i) (a i), fun x => ?_⟩
  change X.coeff ((groupIndexEquiv σ X.Leg).symm x) = _
  rw [hM]
  refine Fintype.sum_equiv (groupIndexEquiv σ Y.Leg) _ _ fun a => ?_
  apply congrArg (Y.coeff a * ·)
  let w (p : Σ j, {i // σ i = j}) := M p.2.1 (x p.1 p.2) (a p.2.1)
  calc
    _ = ∏ p, w p := Fintype.prod_equiv (Equiv.sigmaFiberEquiv σ).symm _ _ (fun i => rfl)
    _ = _ := Fintype.prod_sigma w

/-- Grouping commutes with the tensor product by collecting first and second coordinates. -/
theorem group_mul_equivalent (σ : I → J) (X Y : Raw I K) :
    ((X.mul Y).group σ).Equivalent ((X.group σ).mul (Y.group σ)) := by
  apply reindex_equivalent (fun j =>
    Equiv.arrowProdEquivProdArrow {i // σ i = j} (fun i => X.Leg i.1) (fun i => Y.Leg i.1))
  intro x
  rfl

/-- A grouped product of singleton bases still represents the scalar unit. -/
theorem group_one_equivalent (σ : I → J) :
    ((one I K).group σ).Equivalent (one J K) := by
  let (j : J) : Unique (((one I K).group σ).Leg j) := inferInstanceAs (Unique (∀ _ : {i // σ i = j}, PUnit))
  apply reindex_equivalent (fun _ => Equiv.equivPUnit _)
  intro x
  rfl

/-- A nonempty fiber contains an empty factor when every original leg is empty. -/
theorem group_zero_equivalent (σ : I → J) (hs : Function.Surjective σ) :
    ((zero I K).group σ).Equivalent (zero J K) := by
  classical
  have (j : J) : IsEmpty (((zero I K).group σ).Leg j) := by
    obtain ⟨i, hi⟩ := hs j
    exact ⟨fun x => (x ⟨i, hi⟩).elim⟩
  apply reindex_equivalent (fun _ => Equiv.equivPEmpty _)
  intro x
  rfl

end Raw
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TensorGroupAdd
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping a direct sum over occupied sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

namespace SiteTensor.Raw

universe v

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]

/-- Grouping sends uniform summand tags to uniform tags at every old site in a fiber.
Surjectivity ensures at least one old site is available to distinguish the tags. -/
def groupedTags (σ : I → J) (hs : Function.Surjective σ) (A B : I → Type v) (j : J) :
    ((∀ t : {i // σ i = j}, A t.1) ⊕ (∀ t : {i // σ i = j}, B t.1)) ↪
      (∀ t : {i // σ i = j}, A t.1 ⊕ B t.1) where
  toFun := Sum.elim (fun a t => Sum.inl (a t)) (fun b t => Sum.inr (b t))
  inj' := by
    obtain ⟨i, hi⟩ := hs j
    intro a b h
    cases a <;> cases b
    · congr 1
      funext t
      exact Sum.inl.inj (congrFun h t)
    · cases congrFun h ⟨i, hi⟩
    · cases congrFun h ⟨i, hi⟩
    · congr 1
      funext t
      exact Sum.inr.inj (congrFun h t)

omit [Fintype J] in
theorem group_eq_push (σ : I → J) (X : Raw.{v} I K) :
    (X.group σ).coeff = pushCoeff (groupIndexEquiv σ X.Leg) X.coeff := by
  funext x
  exact (pushCoeff_equiv (groupIndexEquiv σ X.Leg) X.coeff x).symm

/-- Grouping sites along a surjection preserves direct sums up to local restriction. -/
theorem group_add_equivalent (σ : I → J) (hs : Function.Surjective σ) (X Y : Raw.{v} I K) :
    ((X.add Y).group σ).Equivalent ((X.group σ).add (Y.group σ)) := by
  let g := groupedTags σ hs X.Leg Y.Leg
  let e := groupIndexEquiv σ (fun i => X.Leg i ⊕ Y.Leg i)
  let S := (X.group σ).add (Y.group σ)
  have h : ((X.add Y).group σ).coeff = pushCoeff (fun x j => g j (x j)) S.coeff := by
    rw [group_eq_push]
    change pushCoeff e (pushCoeff (fun x i => Sum.inl (x i)) X.coeff +
      pushCoeff (fun y i => Sum.inr (y i)) Y.coeff) =
      pushCoeff (fun (x : ∀ j, (X.group σ).Leg j ⊕ (Y.group σ).Leg j) j => g j (x j)) (pushCoeff (fun x j => Sum.inl (x j)) (X.group σ).coeff +
        pushCoeff (fun y j => Sum.inr (y j)) (Y.group σ).coeff)
    rw [group_eq_push, group_eq_push, pushCoeff_add, pushCoeff_add]
    congr 1 <;> (erw [pushCoeff_comp, pushCoeff_comp, pushCoeff_comp]) <;> rfl
  have hg := equivalent_pushCoeff g S.coeff
  unfold Equivalent Restricts
  rw [h]
  exact ⟨hg.2, hg.1⟩

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteTensor_TensorGrouping
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping placed tensors on restriction classes

Even with unoccupied sites, grouping commutes with tensor products and is
monotone for restriction. Applied to a diagonal of arbitrary label dimension,
any normalized spectral point therefore evaluates a power of that dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

universe v u u' w
variable {I : Type u} {J : Type u'} {K : Type w} [Fintype I] [Fintype J] [CommSemiring K]

/-- Group local indices over the fibers of a placement at the level of tensor classes. -/
def groupClass (σ : I → J) : TensorClass.{v} I K → TensorClass.{max u v} J K :=
  Quotient.map (fun X => X.group σ) fun _ _ h =>
    ⟨Raw.group_restricts σ h.1, Raw.group_restricts σ h.2⟩

@[simp] theorem groupClass_ofRaw (σ : I → J) (X : Raw.{v} I K) :
    groupClass σ (ofRaw X) = ofRaw (X.group σ) := rfl

theorem groupClass_mono (σ : I → J) : Monotone (groupClass (K := K) σ) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ => Raw.group_restricts σ

/-- Arbitrary (possibly colliding) placements preserve products and the scalar unit. -/
def groupMulHom [Nonempty I] [Nonempty J] (σ : I → J) :
    TensorClass.{v} I K →* TensorClass.{max u v} J K where
  toFun := groupClass σ
  map_one' := ofRaw_eq_iff.mpr (Raw.group_one_equivalent σ)
  map_mul' X Y := Quotient.inductionOn₂ X Y fun x y =>
    ofRaw_eq_iff.mpr (Raw.group_mul_equivalent σ x y)

/-- Grouping along a surjection also preserves direct sums, because each grouped
site can distinguish the two uniform tags. -/
def groupRingHom [Nonempty I] [Nonempty J] (σ : I → J) (hs : Function.Surjective σ) :
    TensorClass.{v} I K →+* TensorClass.{max u v} J K where
  __ := groupMulHom σ
  map_zero' := ofRaw_eq_iff.mpr (Raw.group_zero_equivalent σ hs)
  map_add' X Y := Quotient.inductionOn₂ X Y fun x y =>
    ofRaw_eq_iff.mpr (Raw.group_add_equivalent σ hs x y)

/-- Pull back a normalized spectral point when sites have been identified. -/
def groupSpectralPoint [Nonempty I] [Nonempty J] (σ : I → J) (hs : Function.Surjective σ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{max u v} J K → _ → Prop)) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop) := by
  let ψ := (normalizedSpectrum.toRingHom φ).comp (groupRingHom σ hs)
  exact ⟨ψ, ψ.map_zero, ψ.map_one, ψ.map_add, ψ.map_mul,
    fun x y h => φ.property.2.2.2.2 _ _ (groupClass_mono σ h)⟩

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhasePrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral placement of a controlled phase

The input and output copies of the row label occupy legs 0 and 2.
The two copies of the column label occupy legs 1 and 3. At coincident
positions the spectral placement groups the corresponding coordinate spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

/-- Input row, input column, output row, output column. -/
def phaseLeg (R C : Type) : Fin 4 → Type := ![R, C, R, C]

def fourLegs {F : Fin 4 → Sort*} (a : F 0) (b : F 1) (c : F 2) (d : F 3) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i ↦ i.elim0))))

instance phaseLegFintype (R C : Type) [Fintype R] [Fintype C] (i : Fin 4) :
    Fintype (phaseLeg R C i) := by
  exact fourLegs (F := fun j ↦ Fintype (phaseLeg R C j)) (inferInstance : Fintype R) (inferInstance : Fintype C)
    (inferInstance : Fintype R) (inferInstance : Fintype C) i

variable {K : Type*} [Field K] {R C S D : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype D]

/-- The four-leg tensor associated with an ordinary operator on two registers. -/
def operatorRaw (T : Matrix (R × C) (R × C) K) : Raw (Fin 4) K where
  Leg := phaseLeg R C
  finiteLeg := phaseLegFintype R C
  coeff z := T (z 2, z 3) (z 0, z 1)

/-- The tensor of the diagonal operator associated with `M`. -/
def phaseRaw (M : Matrix R C K) : Raw (Fin 4) K := operatorRaw (phaseWidthZero M)

/-- The manuscript's price `P_M(A,B,A',B')`. -/
def fourierPhasePrice (P : SpectralPlacementPrices K Plane) : PhasePrice (Matrix R C K) :=
  fun M x ↦ P.price (phaseRaw M) x

/-- An assignment in the four chosen coordinate bases. -/
def phaseCoordinates (r : R) (c : C) (s : R) (d : C) (i : Fin 4) : phaseLeg R C i :=
  fourLegs r c s d i

open scoped Kronecker

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ZariskiCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specialization of polynomial tensor coordinates

Each polynomial equation vanishing on a punctured affine polynomial curve
over an infinite field also vanishes at its specialization to zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {K ι : Type*} [Field K]

/-- Affine Zariski closure expressed by polynomial equations in the coordinates. -/
def affineZariskiClosure (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PowerSpan
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Powers of tensors in an affine Zariski closure

A linear functional of the coefficients of an `n`th tensor power is a
polynomial in the original coefficients. The powers of points of a Zariski
closure therefore lie in the span of the powers of the original points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {K ι : Type*} [Field K]

/-- The coordinates of the `n`th tensor power, collecting sites in any format. -/
def coordinatePower (n : ℕ) (x : ι → K) (w : Fin n → ι) : K := ∏ j, x (w j)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GroupedPower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor powers in a fixed coordinate representation

Grouping the `n` copies of each local leg identifies a coordinate tensor
power with the `n`th power in the tensor semiring of finite-site tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]

/-- Group the `n` coordinates of each site into one local leg. -/
def groupedPower (n : ℕ) (T : (∀ i, A i) → K) (x : ∀ i, Fin n → A i) : K :=
  coordinatePower n T (fun j i ↦ x i j)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PriceOrdinary
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral price of an ordinary sum

For a normalized spectral point on the occupied sites, restriction
monotonicity and direct-sum additivity bound the value of the sum by the
sum of the values. Taking logarithms selects one nonzero summand.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal

namespace SiteTensor

universe v
noncomputable section

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {A : I → Type v} [∀ i, Fintype (A i)]

/-- The restriction class of a coefficient tensor in its given finite format. -/
def ofCoeffs (T : (∀ i, A i) → K) : TensorClass.{v} I K :=
  ofRaw ⟨A, inferInstance, T⟩

@[simp] theorem ofCoeffs_zero : ofCoeffs (0 : (∀ i, A i) → K) = 0 := by
  apply ofRaw_eq_iff.mpr
  constructor <;> exact ⟨fun _ _ _ => 0, fun _ => by simp [Raw.zero]⟩

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- Evaluation by an actual normalized spectral point in fixed tensor spaces. -/
def coeffValue (T : (∀ i, A i) → K) : ℝ≥0 := φ.val (ofCoeffs T)

@[simp] theorem coeffValue_zero : coeffValue φ (0 : (∀ i, A i) → K) = 0 := by
  simp [coeffValue, φ.2.1]

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseSublevels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closed sublevels of the controlled-phase rectangle value

The four-leg lift is polynomial in matrix coordinates: each coefficient is
either zero or one matrix entry. The closed-sublevel theorem for a normalized
spectral point therefore applies in each fixed matrix format. The rectangle
value assigns zero to the zero matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

section

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

/-- Matrices in affine coordinates indexed by a row-column pair. -/
abbrev matrixPoint (M : Matrix R C K) (q : R × C) : K := M q.1 q.2

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralDiagonal
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The binary diagonal price on occupied sites

A finite site set is enumerated by `Fin S.card` to allow arbitrary ambient
universes. Grouping repeated labels onto their occupied sites preserves its
binary diagonal class because surjective grouping is a semiring homomorphism.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SpectralPlacementPrices

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X)

/-- The binary diagonal price of the finite set of occupied sites, extended by zero
on the empty set. -/
def diagonal (S : Finset X) : ℝ :=
  if S.Nonempty then P.price (Raw.diagonal (Fin S.card) K (Fin 2))
    (fun i ↦ (S.equivFin.symm i).val) else 0

@[simp] theorem diagonal_empty : P.diagonal ∅ = 0 := by simp [diagonal]

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedListTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral tests on the doubled list

The two column-index legs are distinct tensor sites with the same label. Pairing
the vector legs of two lists gives the four-terminal phase tensor of their Gram
matrix. The list value is subadditive, bounded by the number of columns, and has
Zariski-closed sublevels.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical BigOperators Matrix NNReal
noncomputable section

abbrev listLeg (R C : Type) : Fin 3 → Type := ![R,C,C]

def triple {F : Fin 3 → Sort*} (a : F 0) (b : F 1) (c : F 2) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0)))

instance listLegFintype (R C : Type) [Fintype R] [Fintype C] (i : Fin 3) :
    Fintype (listLeg R C i) :=
  triple (F := fun j => Fintype (listLeg R C j)) (inferInstance : Fintype R)
    (inferInstance : Fintype C) (inferInstance : Fintype C) i

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

/-- The list tensor with coefficients of ∑ⱼ uⱼ ⊗ eⱼ ⊗ eⱼ. -/
def listRaw (U : Matrix R C K) : Raw (Fin 3) K where
  Leg := listLeg R C
  finiteLeg := listLegFintype R C
  coeff z := if (z 1 : C) = z 2 then U (z 0) (z 1) else 0

def listCoordinates (r : R) (a b : C) : ∀ i, listLeg R C i :=
  triple r a b

abbrev listCoeffs (U : Matrix R C K) : ((i : Fin 3) → listLeg R C i) → K :=
  (listRaw U).coeff

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

/-- Evaluation of the list at a normalized spectral point on its three sites. -/
def listValue (U : Matrix R C K) : ℝ≥0 := φ.val (ofRaw (listRaw U))

def listCoordinatesEquiv (R C : Type) : ((i : Fin 3) → listLeg R C i) ≃ R × C × C where
  toFun z := (z 0, z 1, z 2)
  invFun p := listCoordinates p.1 p.2.1 p.2.2
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function of a finite nonempty set of sites. -/
def support (S : Finset E) (hS : S.Nonempty) (u : E) : ℝ :=
  S.sup' hS (fun x ↦ ⟪u, x⟫)

/-- Directions at which the origin supports the given configuration. -/
def normalConeAtZero (S : Finset E) : Set E :=
  {u | ∀ x ∈ S, ⟪u, x⟫ ≤ 0}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Gaussian mean width, normalized to give a segment its Euclidean length. -/
def meanWidth (S : Finset E) (hS : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u, support S hS u ∂stdGaussian E

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_TriangleLabelPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A common label on a triangle

The price of an arbitrary finite label is the binary price multiplied by
its base-two logarithmic dimension. This computation applies when sites coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} {X : Type} [Field K] [MetricSpace X]

noncomputable local instance triangleLabelPriceDecidableEq : DecidableEq Plane := Classical.decEq _

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedListPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport of the vector leg of a list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]
variable (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)

variable {x a b : Plane} {δ : ℝ}
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

def PricesListsAt (x a b : Plane) (δ : ℝ) : Prop :=
  ∀ (R C : Type) [Fintype R] [Fintype C] (U : Matrix R C K),
    P.price (listRaw U) ![x,a,b] = δ * Real.logb 2 (listValue φ U : ℝ)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedValuation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Valuative specialization of affine coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks MvPolynomial
open scoped Classical

universe u v
variable {K : Type u} [Field K] {S : Type v} {ι κ : Type}

/-- Evaluate a polynomial simultaneously at a family of affine points. -/
noncomputable def familyEval (x : S → ι → K) : MvPolynomial ι K →+* (S → K) :=
  RingHom.pi (fun s => eval (x s))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_ProgramEquations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous equations for a straight-line program

The register numbered zero is the newest register. When a gate is appended,
the source registers of each equation are therefore shifted by one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Program

variable {K I : Type*}

def shiftGate {s : ℕ} (g : BinaryGate K (I ⊕ Fin s)) :
    BinaryGate K (I ⊕ Fin (s + 1)) where
  left := Sum.map id Fin.succ g.left
  right := Sum.map id Fin.succ g.right
  leftCoeff := g.leftCoeff
  rightCoeff := g.rightCoeff

/-- The gate defining each register, with all sources indexed in the completed program. -/
def equations : {s : ℕ} → Program K I s → Fin s → BinaryGate K (I ⊕ Fin s)
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (shiftGate g) (fun j => shiftGate (p.equations j))

end Program

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CircuitToFeedback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Acyclic circuits as uniquely solvable feedback systems

Each gate supplies its own equation. Evaluating gates in order gives the unique
state vector. The same readouts therefore realize exactly the circuit matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K I O : Type*} [Field K] {s : ℕ}

/-- Regard each gate of the program as one simultaneous state equation. -/
def Circuit.toFeedback (p : Circuit K I O s) : Feedback K I O s where
  equation := p.program.equations
  output := p.output

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedTwoMinors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A two-minor obstruction with simultaneous errors

Restrict to common rows and two disjoint column lists. Each direct input readout
can contribute to at most one of the two restricted ranks. A single product of
determinants makes this obstruction valid on the joint Zariski closure.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
open Matrix MvPolynomial
open scoped Classical
noncomputable section

def minorPolynomial {L I O Q : Type*} [Field L] [Fintype Q] [DecidableEq Q]
    (row : Q → O) (col : Q → I) : MvPolynomial (O × I) L :=
  (Matrix.of fun i j => (X (row i, col j) : MvPolynomial (O × I) L)).det

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedBorderQuotient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Descent of the sparse dictionary bound through successive row quotients -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open Matrix MvPolynomial
open scoped Classical NNReal
noncomputable section

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

def rowElimination (i : R) (z : R → K) : Matrix R R K :=
  1 - vecMulVec z (Pi.single i 1)

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

def rankListLocus (R C : Type) [Fintype R] [Fintype C] (r : ℕ) (b : ℝ≥0) :
    Set (Matrix R C K) :=
  {A | ∃ B U : Matrix R C K, B.rank ≤ r ∧ listValue φ U ≤ b ∧ A = B + U}

def rankSparseLocus (R C K : Type*) [Field K] [Fintype R] [Fintype C] (r : ℕ) (T : ℝ) :
    Set (Matrix R C K) :=
  {A | ∃ B U : Matrix R C K, B.rank ≤ r ∧ (matrixEntryCount U : ℝ) ≤ T ∧ A = B + U}

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedQuotient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Block pivots in a quotient of independent lists

Reading the coordinate blocks of a single row space in order produces pivots
whose dimensions telescope. A rank correction can involve every block.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module LinearMap
variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup V] [Module K V] [FiniteDimensional K W]

/-- Row vectors whose first `t` blocks vanish. -/
def blockKernel (f : ℕ → W →ₗ[K] V) : ℕ → Submodule K W
  | 0 => ⊤
  | t + 1 => blockKernel f t ⊓ LinearMap.ker (f t)

/-- The pivot space in block `t` after all earlier blocks have been eliminated. -/
def blockPivots (f : ℕ → W →ₗ[K] V) (t : ℕ) : Submodule K V :=
  (blockKernel f t).map (f t)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedListBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Additivity of list values across independent blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C D E : Type}
    [Fintype R] [Fintype C] [Fintype D] [Fintype E]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

def legTriple {F : Fin 3 → Sort*} (a : F 0) (b : F 1) (c : F 2) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0)))

def splitFirstBlock (R : Type) (J : ℕ) : R ⊕ (R × Fin J) ≃ R × Fin (J+1) where
  toFun := Sum.elim (fun r => (r, 0)) (fun p => (p.1, p.2.succ))
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv p := by rcases p with r | ⟨r,j⟩ <;> simp
  right_inv p := by rcases p with ⟨r,j⟩; cases j using Fin.cases <;> simp

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CharacterExtension
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Character tables after extending a splitting field -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {G K L : Type*} [AddCommGroup G] [Fintype G] [Field K] [Field L]

/-- A field extension preserves both splitting assumptions on `G`. -/
theorem Admissible.map (h : Admissible G K) (f : K →+* L) : Admissible G L := by
  obtain ⟨hN, z, hz⟩ := h
  exact ⟨by simpa only [map_natCast, map_zero] using (f.injective.ne hN), ⟨f z, hz.map_of_injective f.injective⟩⟩

/-- Extending a character means applying the field embedding to each of its unit values. -/
def extendCharacter (f : K →+* L) (χ : Character G K) : Character G L :=
  (Units.map f.toMonoidHom).comp χ

omit [Fintype G] in
theorem injective_extendCharacter (f : K →+* L) : Function.Injective (extendCharacter (G := G) f) := by
  intro a b h
  apply DFunLike.ext
  intro x
  apply Units.map_injective (f := f.toMonoidHom) f.injective
  exact DFunLike.congr_fun h x

/-- In a splitting field all the characters are already present. -/
noncomputable def characterExtensionEquiv (h : Admissible G K) (f : K →+* L) :
    Character G K ≃ Character G L :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective_extendCharacter f, (card_character G K h).trans (card_character G L (h.map f)).symm⟩)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_GroupReindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport of a finite Fourier problem along a group isomorphism -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [Field K]

/-- Reindex the characters by precomposing with the inverse group isomorphism. -/
def characterGroupEquiv (e : G ≃+ H) : Character G K ≃ Character H K :=
  (AddEquiv.toMultiplicative e).monoidHomCongrLeftEquiv

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedPairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pairing two triangle lists at the center of the rectangle -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Matrix
noncomputable section

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

def leftSites : Fin 3 → Fin 5 := ![4,0,2]
def rightSites : Fin 3 → Fin 5 := ![4,1,3]
def corners : Fin 4 → Fin 5 := ![0,1,2,3]

abbrev pairedLeg (R C : Type) (s : Fin 3 → Fin 5) (j : Fin 5) :=
  (i : {i // s i = j}) → listLeg R C i.val

abbrev cornerLeg (C D : Type) (j : Fin 5) :=
  (i : {i // corners i = j}) → phaseLeg C D i.val

def eqWeight {A : Type} (a b : A) : K := if a = b then 1 else 0

def pairMap (K : Type*) [Field K] (R C D : Type) (j : Fin 5) :
    cornerLeg C D j → pairedLeg R C leftSites j × pairedLeg R D rightSites j → K := by
  revert j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))))
  · exact fun x t => eqWeight (A := C) (x ⟨0,rfl⟩) (t.1 ⟨1,rfl⟩)
  · exact fun x t => eqWeight (A := D) (x ⟨1,rfl⟩) (t.2 ⟨1,rfl⟩)
  · exact fun x t => eqWeight (A := C) (x ⟨2,rfl⟩) (t.1 ⟨2,rfl⟩)
  · exact fun x t => eqWeight (A := D) (x ⟨3,rfl⟩) (t.2 ⟨2,rfl⟩)
  · exact fun _ t => eqWeight (A := R) (t.1 ⟨0,rfl⟩) (t.2 ⟨0,rfl⟩)

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseValueLaws
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral values of sums and scalar multiples of controlled phases -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))

/-- The real-valued evaluation of a controlled phase by a normalized point. -/
def phasePointValue (M : Matrix R C K) : ℝ := φ.val (ofRaw (phaseRaw M))

abbrev phaseCoeffs (M : Matrix R C K) : ((i : Fin 4) → phaseLeg R C i) → K :=
  (phaseRaw M).coeff

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedGramValue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Detecting the two Fourier phases in the paired lists -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Matrix Kronecker NNReal

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))

def legs {F : Fin 4 → Sort*} (a : F 0) (b : F 1) (c : F 2) (d : F 3) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => i.elim0))))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedScales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform thin-rectangle parameters -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
noncomputable section

def batchHeight (m : ℝ) := (16/5) / Real.sqrt m
def batchTriangle (L : ℝ) := (L + Real.sqrt (L^2 + 1)) / 2
def batchHubTriangle (L : ℝ) := L/2 + Real.sqrt (1/16 + L^2/4)

structure BatchScaleBounds (m L δ τ : ℝ) : Prop where
  height_pos : 0 < L
  height_le : L ≤ 1/100
  half_le : 1/2 ≤ δ
  triangle_le : δ ≤ 1
  ratio : δ / (L+1) ≤ 51/100
  gap : 5 * (L+1) ≤ (2*δ - (L+1)) * m
  hub_le : τ ≤ 1
  excess : (τ + 1/4 - δ) * m ≤ 11

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common triangle and rectangle placements for the batch -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical
noncomputable section

def batchCenter : Plane := WithLp.toLp 2 ![0,0]
def batchHub : Plane := WithLp.toLp 2 ![-1/4,0]

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedBlockDetection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous detection of arbitrary Fourier blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal Matrix
noncomputable section

variable {K F : Type*} [Field K] [Field F] {n J : ℕ}

def blockInputOutput (f : K →+* F) (B : FourierBlock K n) :=
  Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) (B.matrix.map f)ᵀ

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Feedback_FeedbackTransfer
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rational transfer and its specializations

The common denominator is the determinant of the delayed state pencil. Its
value is one at zero, and is nonzero at one precisely for regular systems.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Feedback

open Matrix Polynomial
noncomputable section

variable {K I O : Type*} [Field K] {s : ℕ} (F : Feedback K I O s)

/-- The polynomial state pencil. -/
def statePencil : Matrix (Fin s) (Fin s) K[X] :=
  1 - (X : K[X]) • F.stateMatrix.map C

/-- A common denominator, equal to one when the delays vanish. -/
def transferDenom : K[X] := F.statePencil.det

/-- The common-denominator numerator for the rational input-output matrix. -/
def transferNumer : Matrix O I K[X] :=
  F.transferDenom • F.readInput.map C +
    F.readState.map C * F.statePencil.adjugate * ((X : K[X]) • F.inputMatrix.map C)

/-- The rational transfer matrix over the one-variable function field. -/
def rationalTransfer : Matrix O I (RatFunc K) := fun i j =>
  algebraMap K[X] (RatFunc K) (F.transferNumer i j) /
    algebraMap K[X] (RatFunc K) F.transferDenom

end
end Feedback

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Feedback_WalkCount
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short-walk supports in a binary feedback system

All tensor slots share one delay variable. A first slot that has reached an input
fixes its column label and disappears without consuming a bit. Visiting a state
consumes one bit and selects one of two predecessors. Induction on total degree
and number of slots therefore counts endpoints without encoding the individual
walk lengths, even when the state graph has cycles.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators Classical

namespace Feedback

noncomputable section

open PowerSeries

variable {K I O : Type*} [Field K] {s : ℕ} (F : Feedback K I O s)

/-- Coefficient of the signal on a wire, with one delay charged at every state. -/
def signalCoeff : ℕ → I ⊕ Fin s → I → K
  | 0, .inl a, x => if a = x then 1 else 0
  | 0, .inr _, _ => 0
  | _ + 1, .inl _, _ => 0
  | n + 1, .inr a, x => (F.equation a).eval (fun w => signalCoeff n w x)

/-- Formal transfer to an individual input or state wire. -/
def signalSeries (p : I ⊕ Fin s) (x : I) : PowerSeries K :=
  PowerSeries.mk (fun n => F.signalCoeff n p x)

@[simp] theorem signalSeries_input (a x : I) :
    F.signalSeries (.inl a) x = if a = x then 1 else 0 := by
  ext n
  cases n <;> by_cases h : a = x <;> simp [signalSeries, signalCoeff, h, PowerSeries.coeff_one]

/-- The output transfer as a matrix of power series at delay zero. -/
def delaySeries (o : O) (x : I) : PowerSeries K :=
  match F.output o with
  | .zero => 0
  | .scaled c p => C c * F.signalSeries p x

/-- Tensor entry of the signals selected in a tuple, in the common variable. -/
def signalProduct {j : ℕ} (p : Fin j → I ⊕ Fin s) (x : Fin j → I) : PowerSeries K :=
  ∏ a, F.signalSeries (p a) (x a)

variable [Fintype I]

/-- Input tuples supporting one total degree at the indicated tuple of signals. -/
def walkSupport (n : ℕ) {j : ℕ} (p : Fin j → I ⊕ Fin s) : Finset (Fin j → I) :=
  Finset.univ.filter fun x => PowerSeries.coeff n (F.signalProduct p x) ≠ 0

/-- Columns where the degree-`n` coefficient of the tensor power is nonzero
in this row of output selections. -/
def outputSupport (n : ℕ) {j : ℕ} (row : Fin j → O) : Finset (Fin j → I) :=
  Finset.univ.filter fun x => PowerSeries.coeff n (∏ t, F.delaySeries (row t) (x t)) ≠ 0

end
end Feedback

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedDelay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Delay dilation in a Vandermonde basis

Evaluate the polynomial transfer numerator at distinct scalar delays. In the
monomial basis on the time slots, truncate the walks just before degree d.
All tails factor through the same s states. Clearing the denominator before
evaluation keeps the family polynomial when the delays coalesce at one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {I O : Type} {s : ℕ} (F : Feedback K I O s)

def delayNumerator (z : K) : Matrix O I K :=
  (F.transferDenom.eval 1)⁻¹ • F.transferNumer.map (evalRingHom z)

def delayWeight (z : K) := (F.transferDenom.eval 1)⁻¹ * F.transferDenom.eval z

def delayState (z : K) :=
  (F.transferDenom.eval 1)⁻¹ • (F.readState * (1 - z • F.stateMatrix).adjugate)

def walkCoeff (k : ℕ) : Matrix O I K :=
  fun o i => PowerSeries.coeff k (F.delaySeries o i)

variable {d : ℕ} (t : Fin d → K)

def delayLeft (o : O) : Matrix (Fin d) (Fin s) K :=
  fun a k => (t a)^d * delayState F (t a) o k

def delayRight (d : ℕ) (i : I) : Matrix (Fin s) (Fin d) K :=
  fun k j => (F.stateMatrix ^ (d - 1 - j.val) * F.inputMatrix) k i

def delayShort (o : O) (i : I) : Matrix (Fin d) (Fin d) K :=
  fun a j => (delayWeight F (t a) •
    (∑ k ∈ Finset.range (d - 1 - j.val + 1), (t a)^k • walkCoeff F k)) o i * (t a)^j.val

variable [Fintype I]

def walkInputs (d : ℕ) (o : O) : Finset I :=
  (Finset.range d).biUnion fun k =>
    (F.outputSupport k (fun _ : Fin 1 => o)).image (fun x => x 0)

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_KroneckerRank
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rank of a Kronecker product

In tensor product bases the image of a Kronecker product is the tensor
product of the images. Over a field, the natural inclusion of this tensor
product into the ambient space is injective.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Kronecker

/-- Matrix rank is multiplicative for Kronecker products over every field. -/
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedRepetition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repetition of a joint geometric border point -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix OAI.LinearAlgebra.SpectralBooks
open scoped Classical Kronecker
noncomputable section

variable {K : Type*} [Field K] {I O : Type} [Fintype O] [Fintype I]

def repeatTime {R : Type*} [Zero R] (d : ℕ) (A : Matrix O I R) :=
  Matrix.blockDiagonal (fun _ : Fin d => A)

def repeatSupportBudget (h d : ℕ) (t : ℝ) :=
  ((h:ℝ)*d) * ((d:ℝ) * 2^d * d) + t*d

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedAugment
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from repeated joint errors to the list of inputs and outputs -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix OAI.LinearAlgebra.SpectralBooks
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {I R C : Type} [Fintype I] [Fintype R] [Fintype C]

variable [DecidableEq I]

variable {n J : ℕ}

def timeRows (n J d : ℕ) :
    (Fin n × Fin (J*d)) ≃ ((Fin n × Fin J) × Fin d) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm

def timeCols (n J d : ℕ) :
    ((Fin n ⊕ Fin n) × Fin (J*d)) ≃
      (((Fin n × Fin J) × Fin d) ⊕ ((Fin n × Fin J) × Fin d)) :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (timeRows n J d) (timeRows n J d))

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedDelayBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single choice of delay length and error fractions for every batch size -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier
noncomputable section

def batchDelays (l : ℝ) := ⌊l / 64⌋₊

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelContraction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local maps controlled by an existing basis index

At each occupied site, retain the old basis index and act on every auxiliary
leg in its fiber using a matrix selected by that index.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor.Raw

variable {H J : Type} {K : Type*} [Fintype H] [Fintype J] [CommSemiring K]

/-- Apply the auxiliary matrices, retaining the controlling coordinate. -/
def controlledContraction (f : H → J) (T : Raw.{0} J K) (U : Raw.{0} H K)
    (D : H → Type) [∀ h, Fintype (D h)]
    (M : ∀ h, T.Leg (f h) → D h → U.Leg h → K) : Raw.{0} J K where
  Leg j := T.Leg j × ((h : {h // f h = j}) → D h.1)
  finiteLeg _ := inferInstance
  coeff y := T.coeff (fun j => (y j).1) *
    ∑ z, U.coeff z * ∏ h, M h (y (f h)).1 ((y (f h)).2 ⟨h, rfl⟩) (z h)

/-- Retain the old labels and apply local matrices to a common auxiliary label. -/
def controlledDiagonal (f : H → J) (T : Raw.{0} J K)
    (D : H → Type) [∀ h, Fintype (D h)] (L : ℕ)
    (M : ∀ h, T.Leg (f h) → D h → Fin L → K) : Raw.{0} J K where
  Leg j := T.Leg j × ((h : {h // f h = j}) → D h.1)
  finiteLeg _ := inferInstance
  coeff y := T.coeff (fun j => (y j).1) *
    ∑ l, ∏ h, M h (y (f h)).1 ((y (f h)).2 ⟨h, rfl⟩) l

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelTensor
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Appending a shared basis label

The extra index at its receiving site is given by the fiber of a one-element
placement. This keeps the original tensor format visible even when two
designated sites coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [CommSemiring K]

/-- Append at `s` the specified label of each old coefficient. -/
def appendLabel (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D] (label : (∀ i, T.Leg i) → D) :
    Raw.{0} I K where
  Leg i := T.Leg i × ({_u : Unit // s = i} → D)
  finiteLeg _ := inferInstance
  coeff x := if (x s).2 ⟨(), rfl⟩ = label (fun i => (x i).1)
    then T.coeff (fun i => (x i).1) else 0

/-- The output of the copying degeneration: an independent equal pair of
labels at the first two sites, with a copy of the old label at the third. -/
def copyOutput (T : Raw.{0} I K) (σ : Fin 3 → I) {q : ℕ} (hA : T.Leg (σ 0) → Fin q) :
    Raw.{0} I K where
  Leg i := T.Leg i × ({r : Fin 3 // σ r = i} → Fin q)
  finiteLeg _ := inferInstance
  coeff x := T.coeff (fun i => (x i).1) *
    (if (x (σ 0)).2 ⟨0, rfl⟩ = (x (σ 1)).2 ⟨1, rfl⟩ ∧
        (x (σ 2)).2 ⟨2, rfl⟩ = hA (x (σ 0)).1 then 1 else 0)

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Increment
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Intersecting submodularity of diagonal prices

The proof of Lemma `lem:submod` in the manuscript uses two integer weight
specializations to obtain a one-site inequality. We verify the weights on
their specified supports and the telescoping argument for finite sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

section Increments

variable {α : Type*} [DecidableEq α] (δ : Finset α → ℝ)

/-- The one-site inequality (equation `eq:width-increment`). -/
def DiminishingIncrements : Prop :=
  ∀ ⦃I A : Finset α⦄ ⦃z : α⦄, I.Nonempty → I ⊆ A → z ∉ A →
    δ (insert z A) - δ A ≤ δ (insert z I) - δ I

/-- The price inequality for finite sets with nonempty intersection. -/
def IntersectingSubmodular : Prop :=
  ∀ ⦃A B : Finset α⦄, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B

end Increments

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_InterpolationSupport
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer support of the coefficient extraction

For the proof of intersecting submodularity, `k` indexes the sites of the
intersection other than its first site. At the first site the labels are `h`
and `a`, the other labels are `v`, and the newly adjoined site has label `g`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {q k : ℕ}

/-- Exponent of the product of the local monomials. -/
def supportExponent (h g a : Fin q) (v : Fin k → Fin q) : ℕ :=
  (q - 1 - h.val + k * a.val) + (∑ j, (q - 1 - (v j).val)) + g.val

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SourceRestrictions
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local coefficient maps for the common-label restriction

The diagonal on the original sites supplies `h`. Of these sites, `k + 1`
also receive a leg of an auxiliary diagonal, and `m` sites carry only `h`.
The final leg of the auxiliary diagonal supplies the new site with `g`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- One coordinate in the output format for the common-label construction. -/
structure IncrementCoordinate (q k m : ℕ) where
  h : Fin q
  a : Fin q
  g : Fin q
  hOther : Fin k → Fin q
  v : Fin k → Fin q
  hExtra : Fin m → Fin q

/-- Every copy of the original diagonal label agrees with the first site's copy. -/
def IncrementCoordinate.shared {q k m : ℕ} (c : IncrementCoordinate q k m) : Prop :=
  (∀ j, c.hOther j = c.h) ∧ (∀ j, c.hExtra j = c.h)

instance instDecidableShared {q k m : ℕ} (c : IncrementCoordinate q k m) : Decidable c.shared := by
  unfold IncrementCoordinate.shared
  infer_instance

/-- Tensors obtained by choosing local coefficient maps on the legs of the
auxiliary diagonal and retaining the original common label at every old site. -/
def commonLabelRestrictions (F : Type*) [Field F] (q k m L : ℕ) :
    Set (IncrementCoordinate q k m → F) :=
  {T | ∃ (U : Fin q → Fin q → Fin L → F) (V : Fin k → Fin q → Fin q → Fin L → F)
      (Z : Fin q → Fin L → F), ∀ c, T c =
        if c.shared then ∑ l, U c.h c.a l * (∏ j, V j (c.hOther j) (c.v j) l) * Z c.g l
        else 0}

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_DiagonalRestriction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Degenerating to the product of independent diagonals

In the coordinate format for the increment lemma, the old label `h` is
copied to the new site and an independent label `a` is shared among the
intersection sites. The construction works over every infinite field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

/-- The two common labels of the target are independent. The first, present
at all old sites, also occurs at the new site. The second is common to the
`k + 1` sites of the intersection. -/
def commonLabelTarget (F : Type*) [Field F] {q k m : ℕ} (c : IncrementCoordinate q k m) : F :=
  if c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a then 1 else 0

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelOutput
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring the output of label copying

The free equal pair of labels forms a wire. The third label augments the old
tensor at its receiving site. Separating the marked factors in each fiber
gives this factorization even when several marked sites agree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [CommSemiring K]

def copyLegEquiv {D : Type} (σ : Fin 3 → I) (i : I) :
    ({t : Fin 3 // σ t = i} → D) ≃
      ({_u : Unit // σ 2 = i} → D) × ({r : Fin 2 // ![σ 0, σ 1] r = i} → D) where
  toFun x := (fun u => x ⟨2, u.property⟩, fun r =>
    x ⟨r.val.castSucc, (show σ r.val.castSucc = ![σ 0, σ 1] r.val by
      obtain ⟨k,hk⟩ := r
      fin_cases k <;> rfl).trans r.property⟩)
  invFun y t := by
    obtain ⟨k,hk⟩ := t
    by_cases h₀ : k = 0
    · exact y.2 ⟨0, h₀ ▸ hk⟩
    by_cases h₁ : k = 1
    · exact y.2 ⟨1, h₁ ▸ hk⟩
    have h₂ : k = 2 := by omega
    exact y.1 ⟨(), h₂ ▸ hk⟩
  left_inv x := by
    funext ⟨k,hk⟩
    fin_cases k <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext u
      rfl
    · funext ⟨k,hk⟩
      fin_cases k <;> rfl

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_RawPriceTransport
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport and collapse for an actual spectral point

A move of one index uses one wire of the appropriate dimension. Adding such
moves gives the transport inequality for any two placements in the finite
site set. Moving indices across wires of price zero preserves the price.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

/-- Binary wire distance in the placement supplied by a scaled spectral point. -/
def rawWireDistance (s t : J) : ℝ :=
  rawLogPrice φ c ((Raw.diagonal (Fin 2) K (Fin 2)).group ![s, t])

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ClassComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Strict comparison on the nonzero tensor classes

The ground-field comparison theorem is isolated as `StrictSpectralComparison`.
From a restriction to a sum of classes we extract local images in the target's
own format. Distributing powers over the direct sum and retaining its nonzero
images gives the expanded comparison used by the doubling argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped BigOperators NNReal Classical

universe v u w

variable (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [Field K]

/-- Nonzero tensors are closed under tensor product. -/
def nonzeroClasses : Submonoid (TensorClass.{v} I K) where
  carrier := {t | t ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

/-- Addition denotes tensor product, for taking logarithms of multiplicative prices. -/
abbrev NonzeroProduct := Additive (nonzeroClasses.{v} I K)

variable {I K}

/-- Forget the proof that a tensor class is nonzero. -/
abbrev classOfProduct (x : NonzeroProduct.{v} I K) : TensorClass.{v} I K := x.toMul.val

theorem unit_le_nonzeroClass (x : nonzeroClasses.{v} I K) : 1 ≤ x.val :=
  one_le_of_ne_zero x.property

/-- The normalized base-two log price of an actual ground-field spectral point. -/
abbrev logPoint (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
    NonzeroProduct.{v} I K →+ ℝ := spectralLogHom unit_le_nonzeroClass f

/-- The strict comparison assertion of Proposition 2.1, without any expansion
or finite-family cost information built into it. -/
def StrictSpectralComparison (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [Field K] : Prop :=
  ∀ X Y : TensorClass.{v} I K, X ≠ 0 → Y ≠ 0 →
    (∀ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop), f.val X < f.val Y) →
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → X ^ n ≤ C • (Y ^ n)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ConcreteSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compact spectrum of actual finite-party tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The full diagonal indexed by the coefficient positions bounds the tensor class. -/
theorem exists_le_natCast (X : TensorClass.{v} I K) : ∃ n : ℕ, X ≤ n := by
  classical
  induction X using Quotient.inductionOn with
  | _ T =>
    refine ⟨Fintype.card (∀ i, T.Leg i), ?_⟩
    change ofRaw T ≤ (Fintype.card (∀ i, T.Leg i) : TensorClass.{v} I K)
    simpa only [ofRaw_diagonal_eq_natCast, Fintype.card_ulift, Fintype.card_fin] using
        (ofRaw_le_iff.mpr (T.restricts_diagonal I))

theorem ofRaw_one_le_of_nonzero (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ ofRaw X :=
  X.one_restricts_of_nonzero h

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_StretchClassPrice
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate evaluation of a spectral price on nonzero tensor classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators NNReal

section
open SiteTensor

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Extend a price from the nonzero tensor classes by zero. -/
def classPrice (g : NonzeroProduct.{v} I K →+ ℝ) (x : TensorClass.{v} I K) : ℝ :=
  if h : x = 0 then 0 else g (Additive.ofMul (⟨x, h⟩ : nonzeroClasses I K))

@[simp] theorem classPrice_eq (g : NonzeroProduct.{v} I K →+ ℝ) (x : NonzeroProduct.{v} I K) :
    classPrice g (classOfProduct x) = g x := by
  have h : classOfProduct x ≠ 0 := x.toMul.property
  simp only [classPrice, h, ↓reduceDIte]
  rfl

@[simp] theorem classPrice_zero (x : TensorClass.{v} I K) :
    classPrice 0 x = 0 := by
  simp [classPrice]

end SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Prices
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices for the exterior-algebra relocation argument

Tensor powers and wire dimensions may change at each depth of the exterior
splitting argument. A fixed finite list of sites supplies one common scaling
factor for the ordinary addition loss throughout the argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section
namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] {K : Type*} [Field K]

/-- Group the copies of each leg of a tensor power into one leg. -/
def Raw.powerTensor (T : Raw.{0} I K) (n : ℕ) : Raw.{0} I K :=
  ⟨fun i ↦ Fin n → T.Leg i, fun _ ↦ inferInstance, groupedPower n T.coeff⟩

end SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CopyLabelPower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Copying a coefficient label in a tensor power

Grouping the powers of a tensor with a copied label gives the same restriction
class as copying the entire label word after grouping.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.Raw

open scoped Classical

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]

def wordCopyEquiv {A B D E : Type} {m : ℕ} (e : (Fin m → D) ≃ E) :
    (Fin m → A × (B → D)) ≃ (Fin m → A) × (B → E) where
  toFun x := (fun j => (x j).1, fun u => e (fun j => (x j).2 u))
  invFun x := fun j => (x.1 j, fun u => e.symm (x.2 u) j)
  left_inv x := by simp
  right_inv x := by simp

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ComparisonPreorder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adjoining a reversed tensor comparison

To separate `x` from `y`, impose the comparison `y ≤ x` and allow tensor
multipliers and a common direct summand. A compression of a positive natural
number in this enlarged preorder is a trade giving a scalar gain in the
original restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- Compare after trading a multiple of `x` on the left for a multiple of `y`
on the right, retaining an arbitrary common summand. -/
def TradeLE (x y a b : S) : Prop := ∃ s w : S, a + s * x + w ≤ b + s * y + w

theorem TradeLE.of_le {x y a b : S} (h : a ≤ b) : TradeLE x y a b :=
  ⟨0, 0, by simpa using h⟩

variable [IsOrderedAddMonoid S]

theorem TradeLE.trans {x y a b c : S} (h : TradeLE x y a b) (g : TradeLE x y b c) :
    TradeLE x y a c := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (t*x + v) := by ring
    _ ≤ (b + s*y + w) + (t*x + v) := add_le_add_left hs _
    _ = (s*y + w) + (b + t*x + v) := by ring
    _ ≤ (s*y + w) + (c + t*y + v) := add_le_add_right ht _
    _ = _ := by ring

variable [IsOrderedMonoid S]

/-- The enlarged preorder is installed only while extracting a separating state. -/
@[instance_reducible] def tradePreorder (x y : S) : Preorder S where
  le := TradeLE x y
  lt a b := TradeLE x y a b ∧ ¬ TradeLE x y b a
  le_refl a := TradeLE.of_le (le_refl a)
  le_trans _ _ _ := TradeLE.trans

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Convex_FixedPoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed points of continuous maps on compact convex sets of real-valued functions. -/

namespace MatrixMultiplication.AuxiliarySeparation

open Set
open scoped BigOperators

/- q556: OpenAI imports `brouwer_fixed_point` from the foreign package fixed-point-theorems.
Here it is derived from the published `AGT.brouwer_fixed_point` (prove2.me 1b8811e5, Proved);
the import of that statement is added by a port patch. -/

def weightSimplex (J : Type*) [Fintype J] : Set (J → ℝ) :=
  {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_NormalizedStates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Compact convex spaces of normalized additive states

These are the closed linear constraints in Appendix A. The nonemptiness of
this state space, and its instantiation by the tensor restriction semiring,
are separate statements.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- Additive restriction-monotone states with a fixed detector inequality. -/
def normalizedStates (R : S → ℝ) (d : S) (k : ℝ) : Set (S → ℝ) :=
  {f | (∀ x, 0 ≤ f x ∧ f x ≤ R x) ∧ f 1 = 1 ∧
    (∀ x y, f (x + y) = f x + f y) ∧
    (∀ x y, x ≤ y → f x ≤ f y) ∧
    (∀ x, k * f x ≤ f (d * x))}

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_MultiplicativeStates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Multiplicative states obtained by normalizing translates of additive states. -/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S]

/-- Translate a state by multiplication, then normalize at the unit. -/
def normalizedTranslate (z : S) (f : S → ℝ) : S → ℝ :=
  fun x => f (z * x) / f z

def frozenConstraint (z : S) (c : ℝ) : Set (S → ℝ) :=
  {f | ∀ x, f (z * x) = c * f x}

def frozenSlice (C : Set (S → ℝ)) (z : S) (c : ℝ) : Set (S → ℝ) :=
  C ∩ frozenConstraint z c

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Convex_RationalCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!+# Rational nonnegative certificates

Finite rational linear systems with a nonnegative real solution have a
nonnegative rational solution. Affinely independent convex representations
allow a rational-linear projection to preserve the coefficients exactly.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Coordinatewise inclusion of rational vectors into real vectors. -/
def rationalVectorCast {J : Type*} (v : J → ℚ) : J → ℝ := fun j ↦ v j

@[simp] theorem rationalVectorCast_apply {J : Type*} (v : J → ℚ) (j : J) :
    rationalVectorCast v j = (v j : ℝ) := rfl

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_Coordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Extending a finite coordinate functional

A linear functional on a finite coordinate set determines a state on the
whole index type by evaluating coordinate indicators. Its value on any
finitely supported integral vector depends only on those finite coordinates.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

/-- Extend a functional on a finite coordinate set by zero outside that set. -/
def finiteCoordinateState {S : Type*} (H : Finset S)
    (L : (H → ℝ) →ₗ[ℝ] ℝ) (x : S) : ℝ := by
  classical
  exact L (fun j : H ↦ if (j : S) = x then 1 else 0)

@[simp] theorem finiteCoordinateState_eq_zero_of_not_mem {S : Type*}
    (H : Finset S) (L : (H → ℝ) →ₗ[ℝ] ℝ) {x : S} (hx : x ∉ H) :
    finiteCoordinateState H L x = 0 := by
  classical
  unfold finiteCoordinateState
  have hz : (fun j : H ↦ if (j : S) = x then (1 : ℝ) else 0) = 0 := by
    funext j
    simp only [Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun h ↦ hx (h ▸ j.property)
  rw [hz, map_zero]

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_AuxiliarySeparation_Spectrum_StateObstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!+# Finite obstructions to normalized additive states

The state equations are homogeneous integer inequalities, except for the
normalization at the unit. Their finite certificates are interpreted in the
additive group completion, preserving catalysts in the original semiring.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- The homogeneous inequalities defining a normalized additive state. Both
signs of the additive relation are included. -/
inductive StateConstraint (S : Type*) [Preorder S] where
  | lower (x : S)
  | upper (x : S)
  | addPos (x y : S)
  | addNeg (x y : S)
  | order (x y : S) (h : x ≤ y)
  | detector (x : S)

/-- Integer coefficient vector of a homogeneous state constraint. -/
def stateConstraintVector (R : S → ℕ) (d : S) (k : ℕ)
    (c : StateConstraint S) : S →₀ ℤ := by
  classical
  exact match c with
  | .lower x => Finsupp.single x 1
  | .upper x => Finsupp.single (1 : S) (R x : ℤ) - Finsupp.single x 1
  | .addPos x y => Finsupp.single (x + y) 1 - Finsupp.single x 1 - Finsupp.single y 1
  | .addNeg x y => -(Finsupp.single (x + y) 1 - Finsupp.single x 1 - Finsupp.single y 1)
  | .order x y _ => Finsupp.single y 1 - Finsupp.single x 1
  | .detector x => Finsupp.single (d * x) 1 - Finsupp.single x (k : ℤ)

/-- Evaluation of a finite integer coefficient vector on a real-valued function. -/
def statePairing (f : S → ℝ) : (S →₀ ℤ) →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ f

omit [CommSemiring S] [Preorder S] in
@[simp] theorem statePairing_single (f : S → ℝ) (x : S) (n : ℤ) :
    statePairing f (Finsupp.single x n) = (n : ℝ) * f x := by
  simp [statePairing, zsmul_eq_mul]

/-- The ordinary monotonicity difference in a state constraint. -/
def stateConstraintLower (c : StateConstraint S) : S :=
  match c with
  | .lower _ => 0
  | .upper x => x
  | .order x _ _ => x
  | _ => 0

def stateConstraintUpper (R : S → ℕ) (c : StateConstraint S) : S :=
  match c with
  | .lower x => x
  | .upper x => R x
  | .order _ y _ => y
  | _ => 0

/-- The multiplier of the distinguished detector difference. -/
def stateConstraintDetector (c : StateConstraint S) : S :=
  match c with
  | .detector x => x
  | _ => 0

end MatrixMultiplication.AuxiliarySeparation

end

end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_ScalarExtensionSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting spectral points along scalar extension

Scalar extension applies the field homomorphism to every coefficient and every
local restricting matrix. It therefore induces an order-preserving semiring
homomorphism on tensor classes. A normalized spectral point over an extension
field restricts to a normalized spectral point on the ground tensors, with
simultaneous agreement on all their evaluations.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal

namespace SiteTensor

universe v
variable {I K L : Type*} [Fintype I] [CommSemiring K] [CommSemiring L]

/-- Apply a scalar homomorphism at every coefficient in the given format. -/
def Raw.mapScalars (h : K →+* L) (X : Raw.{v} I K) : Raw.{v} I L :=
  ⟨X.Leg, X.finiteLeg, fun a => h (X.coeff a)⟩

/-- The original local restrictions supply local restrictions after applying
the homomorphism to each matrix entry. -/
theorem Raw.mapScalars_restricts (h : K →+* L) {X Y : Raw.{v} I K} (hXY : X.Restricts Y) :
    (X.mapScalars h).Restricts (Y.mapScalars h) := by
  obtain ⟨A, hA⟩ := hXY
  refine ⟨fun i x y => h (A i x y), fun x => ?_⟩
  have t := congrArg h (hA x)
  simp only [map_sum, map_mul, map_prod] at t
  exact t

theorem map_sumCoeff {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (h : K →+* L) (X : (∀ i, A i) → K) (Y : (∀ i, B i) → K) (a : ∀ i, A i ⊕ B i) :
    h (sumCoeff X Y a) = sumCoeff (fun b => h (X b)) (fun b => h (Y b)) a := by
  simp [sumCoeff, pushCoeff, apply_ite h]

variable [Nonempty I]

/-- Scalar extension on the tensor semiring. -/
noncomputable def mapScalars (h : K →+* L) : TensorClass.{v} I K →+* TensorClass.{v} I L where
  toFun := Quotient.map (Raw.mapScalars h) fun _ _ hXY =>
    ⟨Raw.mapScalars_restricts h hXY.1, Raw.mapScalars_restricts h hXY.2⟩
  map_zero' := Quotient.sound <| Raw.reindex_equivalent (fun _ => Equiv.refl _) (fun _ => h.map_zero)
  map_one' := Quotient.sound <| Raw.reindex_equivalent (fun _ => Equiv.refl _) (fun _ => h.map_one)
  map_mul' x y := Quotient.inductionOn₂ x y fun X Y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.refl _) fun a =>
      map_mul h (X.coeff (fun i => (a i).1)) (Y.coeff (fun i => (a i).2))
  map_add' x y := Quotient.inductionOn₂ x y fun X Y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.refl _) fun a => map_sumCoeff h X.coeff Y.coeff a

@[simp] theorem mapScalars_ofRaw (h : K →+* L) (X : Raw.{v} I K) :
    mapScalars h (ofRaw X) = ofRaw (X.mapScalars h) := rfl

/-- Scalar extension preserves the local restriction order. -/
theorem mapScalars_mono (h : K →+* L) :
    Monotone (mapScalars (I := I) h : TensorClass.{v} I K → TensorClass.{v} I L) := by
  intro x y
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Raw.mapScalars_restricts h

/-- A point over the extension evaluates every extended ground tensor at the
value of its pullback point. -/
noncomputable def pullbackSpectrum (h : K →+* L)
    (f : normalizedSpectrum (fun x y : TensorClass.{v} I L => x ≤ y)) :
    normalizedSpectrum (fun x y : TensorClass.{v} I K => x ≤ y) := by
  let g := (normalizedSpectrum.toRingHom f).comp (mapScalars h)
  refine ⟨g, g.map_zero, g.map_one, g.map_add, g.map_mul, ?_⟩
  exact fun x y hxy => f.2.2.2.2.2 _ _ (mapScalars_mono h hxy)

@[simp] theorem pullbackSpectrum_apply (h : K →+* L)
    (f : normalizedSpectrum (fun x y : TensorClass.{v} I L => x ≤ y)) (X : TensorClass.{v} I K) :
    (pullbackSpectrum h f).val X = f.val (mapScalars h X) := rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_Tensor_ComplexTensorBatching
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K X Y Z U V W : Type*} [CommSemiring K]

def diagonal (ι : Type*) [DecidableEq ι] : Tensor K ι ι ι :=
  fun i j k => if i = j ∧ i = k then 1 else 0

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ556.MatrixMultiplication_Tensor_ComplexMatrixTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K A B C D E F : Type*} [CommSemiring K]

def matrixCoefficients (A B C : Type*) [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    Tensor K (A × B) (B × C) (C × A) :=
  fun x y z => if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_Tensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rectangular matrix multiplication over a field

We use the finite coefficient tensors and Kronecker powers from the matrix
multiplication library. The dimensions are the shared wire sizes, in the
paper's order `12, 23, 31`. The first site's coordinates are consequently
indexed by `Fin n31 × Fin n12`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators

section

/-- The coefficient of the cyclic pattern `e_{ki} ⊗ e_{ij} ⊗ e_{jk}` is one. -/
abbrev matrixTensor (F : Type*) [Field F] (n12 n23 n31 : ℕ) :=
  Tensor.matrixCoefficients (K := F) (Fin n31) (Fin n12) (Fin n23)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_RestrictionProfiles
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix-entry histograms in a power of a restriction

In the `n`th grouped power each local matrix entry appears with an exponent
between `0` and `n`. Grouping by all these exponents simultaneously expresses
the power as a linear combination of restrictions by zero-one matrices.
These matrices and the source tensor are defined over the ground field even
when the original restriction matrices have extension-field entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

noncomputable section

variable {I K E : Type*} [Fintype I] [Field K] [Field E]
    {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- One multiplicity for each matrix entry at each site. -/
abbrev RestrictionProfile (A B : I → Type*) (n : ℕ) := (Σ i, B i × A i) → Fin (n + 1)

def localHistogram {n : ℕ} {V : Type*} (w : Fin n → V) (v : V) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (w · = v)).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le Finset.univ (w · = v))⟩

def profileMatrix (n : ℕ) (p : RestrictionProfile A B n) (i : I)
    (b : Fin n → B i) (a : Fin n → A i) : K :=
  if (localHistogram fun j ↦ (b j, a j)) = fun v ↦ p ⟨i, v⟩ then 1 else 0

/-- A ground tensor obtained by restricting `S^n` with local histogram indicators. -/
def profileRestriction (n : ℕ) (S : (∀ i, A i) → K) (p : RestrictionProfile A B n)
    (b : ∀ i, Fin n → B i) : K :=
  ∑ a, groupedPower n S a * ∏ i, profileMatrix n p i (b i) (a i)

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleAPFormat
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three wires and the progression support

The three edges carry the labels `i`, `j`, and `k`. At each site the two
incident labels form a local basis index. On arithmetic-progression support
those indices determine the entire term.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- A pure basis term of the wire triangle, ordered cyclically at the three sites. -/
def triangleWireTerm (q : ℕ) (s : Fin q × Fin q × Fin q) : Fin 3 → Fin q × Fin q :=
  ![(s.1, s.2.1), (s.2.1, s.2.2), (s.2.2, s.1)]

/-- The tensor retaining exactly the triples whose integer labels satisfy `i + k = 2j`. -/
noncomputable def triangleAPTensor (K : Type*) [Field K] (q : ℕ)
    (x : Fin 3 → Fin q × Fin q) : K :=
  ∑ s : Fin q × Fin q × Fin q, if x = triangleWireTerm q s ∧
    (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0 then 1 else 0

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleAPDegeneration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the wire triangle to arithmetic-progression support

The square `(i - 2j + k)²` splits into three integer weights, each depending
only on the two edge labels at one site. The local Laurent weights give a
polynomial path on the support of the triangle tensor. Its value at zero
retains exactly the arithmetic progressions, in every characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

open scoped Classical

/-- The three weights sum to a square on every term of the triangle tensor. -/
def triangleAPWeight (q : ℕ) : Fin 3 → Fin q × Fin q → ℤ :=
  ![fun x ↦ ((x.1.val : ℤ) - 2 * x.2.val) ^ 2,
    fun x ↦ (x.2.val : ℤ) ^ 2 - 4 * x.1.val * x.2.val,
    fun x ↦ 2 * (x.1.val : ℤ) * x.2.val]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_MaskDiagonal
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-label diagonals in a fixed space of sites

On the support a local basis index is a label. Off the support the local
space has one basis index. The type of functions from the membership
proposition implements both cases in one coordinate format.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

variable {I : Type*} [Fintype I]

abbrev MaskLeg (S : Finset I) (α : Type) (i : I) := i ∈ S → α

/-- A partial diagonal in the ambient site set `I`. -/
noncomputable def Raw.maskDiagonal (K : Type*) [Field K] (S : Finset I) (α : Type) [Fintype α] :
    Raw.{0} I K :=
  ⟨MaskLeg S α, fun _ ↦ Fintype.ofFinite _, Crossing.basisTensor (fun (a : α) i (_ : i ∈ S) ↦ a)⟩

/-- Pairing independent terms in two basis presentations is multiplication
in the tensor semiring, up to the indicated local changes of coordinates. -/
theorem basisTensor_paired_eq_mul {K : Type*} [Field K]
    {A B C : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    {J L : Type} [Fintype J] [Fintype L] (a : J → ∀ i, A i) (b : L → ∀ i, B i)
    (c : J × L → ∀ i, C i) (e : ∀ i, C i ≃ A i × B i)
    (h : ∀ s t i, e i (c (s,t) i) = (a s i, b t i)) :
    ofRaw (I := I) (K := K) ⟨C, inferInstance, Crossing.basisTensor c⟩ =
      ofRaw (I := I) (K := K) ⟨A, inferInstance, Crossing.basisTensor a⟩ *
        ofRaw (I := I) (K := K) ⟨B, inferInstance, Crossing.basisTensor b⟩ := by
  classical
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent e
  intro x
  change Crossing.basisTensor c x = Crossing.basisTensor a (fun i ↦ (e i (x i)).1) *
    Crossing.basisTensor b (fun i ↦ (e i (x i)).2)
  simp only [Crossing.basisTensor, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  have heq : x = c (s, t) ↔ ((fun i ↦ (e i (x i)).1) = a s ∧
      (fun i ↦ (e i (x i)).2) = b t) := by
    constructor
    · rintro rfl
      exact ⟨funext fun i ↦ congrArg Prod.fst (h s t i), funext fun i ↦ congrArg Prod.snd (h s t i)⟩
    · rintro ⟨ha,hb⟩
      funext i
      exact (e i).injective ((Prod.ext (congrFun ha i) (congrFun hb i)).trans (h s t i).symm)
  by_cases ha : (fun i ↦ (e i (x i)).1) = a s <;> simp [heq, ha]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_MaskDiagonalPrice
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices of partial diagonals on a fixed set of sites

The same spectral point evaluates all the partial diagonals. Their positive
label dimensions form a monotone multiplicative family, so its entire
logarithmic price law is determined by the binary label.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical NNReal

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- A partial diagonal coefficient tests consistency with any specified occupied site. -/
theorem Raw.maskDiagonal_coeff_at (S : Finset I) {i₀ : I} (hi₀ : i₀ ∈ S)
    {α : Type} [Fintype α] (x : ∀ i, MaskLeg S α i) :
    (Raw.maskDiagonal K S α).coeff x = if ∀ (i : I) (hi : i ∈ S), x i hi = x i₀ hi₀ then 1 else 0 := by
  unfold Raw.maskDiagonal Crossing.basisTensor
  dsimp only
  rw [Finset.sum_eq_single (x i₀ hi₀)]
  · simp only [funext_iff]
  · intro a _ hne
    exact ite_eq_right fun ha ↦ hne (congrFun (congrFun ha i₀) hi₀).symm
  · simp

omit [DecidableEq I] in
/-- Selecting one input coefficient at each output basis index is a local restriction. -/
theorem Raw.restrict_by_read {X Y : Raw.{0} I K} (g : ∀ i, X.Leg i → Y.Leg i)
    (hcoeff : ∀ x, X.coeff x = Y.coeff (fun i ↦ g i (x i))) : X.Restricts Y := by
  classical
  refine ⟨fun i x y ↦ if y = g i x then 1 else 0, fun x ↦ ?_⟩
  rw [hcoeff x]
  simp_rw [Fintype.prod_boole]
  have heq (y : ∀ i, Y.Leg i) : (∀ i, y i = g i (x i)) ↔ y = fun i ↦ g i (x i) :=
    funext_iff.symm
  simp [heq, mul_ite]

/-- Projecting the labels at all occupied sites realizes embeddings of label sets. -/
theorem Raw.maskDiagonal_restricts_of_embedding (S : Finset I) (hS : S.Nonempty)
    {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) :
    (Raw.maskDiagonal K S α).Restricts (Raw.maskDiagonal K S β) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  let g (i : I) (x : MaskLeg S α i) : MaskLeg S β i := fun hi ↦ e (x hi)
  apply Raw.restrict_by_read (X := Raw.maskDiagonal K S α) (Y := Raw.maskDiagonal K S β) g
  intro x
  calc
    _ = _ := Raw.maskDiagonal_coeff_at (K := K) S hi₀ x
    _ = _ := ?_
    _ = _ := (Raw.maskDiagonal_coeff_at (K := K) S hi₀ (fun i ↦ g i (x i))).symm
  simp [g]


theorem ofRaw_maskDiagonal_equiv (S : Finset I) (hS : S.Nonempty)
    {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    ofRaw (Raw.maskDiagonal K S α) = ofRaw (Raw.maskDiagonal K S β) :=
  ofRaw_eq_iff.mpr ⟨Raw.maskDiagonal_restricts_of_embedding S hS e.toEmbedding,
    Raw.maskDiagonal_restricts_of_embedding S hS e.symm.toEmbedding⟩

omit [DecidableEq I] in
/-- Multiplicativity in the dimension, using independent pairs of labels. -/
theorem ofRaw_maskDiagonal_prod (S : Finset I) (α β : Type) [Fintype α] [Fintype β] :
    ofRaw (Raw.maskDiagonal K S (α × β)) =
      ofRaw (Raw.maskDiagonal K S α) * ofRaw (Raw.maskDiagonal K S β) := by
  let a (x : α) (i : I) (_ : i ∈ S) := x
  let b (x : β) (i : I) (_ : i ∈ S) := x
  let c (x : α × β) (i : I) (_ : i ∈ S) := x
  let e (i : I) : MaskLeg S (α × β) i ≃ MaskLeg S α i × MaskLeg S β i :=
    { toFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      invFun := fun f j ↦ (f.1 j, f.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let : ∀ i, Fintype (MaskLeg S α i) := (Raw.maskDiagonal K S α).finiteLeg
  let : ∀ i, Fintype (MaskLeg S β i) := (Raw.maskDiagonal K S β).finiteLeg
  let : ∀ i, Fintype (MaskLeg S (α × β) i) := (Raw.maskDiagonal K S (α × β)).finiteLeg
  exact basisTensor_paired_eq_mul (K := K) (A := MaskLeg S α) (B := MaskLeg S β)
    (C := MaskLeg S (α × β)) a b c e (fun _ _ _ ↦ rfl)

variable [Nonempty I]

/-- The natural label dimensions as a monoid homomorphism into tensor classes. -/
def maskDiagonalHom (K : Type*) [Field K] (S : Finset I) (hS : S.Nonempty) :
    ℕ →* TensorClass.{0} I K where
  toFun n := ofRaw (Raw.maskDiagonal K S (Fin n))
  map_one' := by
    obtain ⟨i, hi⟩ := hS
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (X := Raw.maskDiagonal K S (Fin 1)) (Y := Raw.one I K)
      (fun j ↦ Equiv.ofUnique (MaskLeg S (Fin 1) j) PUnit)
    intro x
    calc
      _ = _ := Raw.maskDiagonal_coeff_at (K := K) S hi x
      _ = _ := ite_eq_left (fun _ _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  map_mul' n m := (ofRaw_maskDiagonal_equiv S hS finProdFinEquiv.symm).trans
    (ofRaw_maskDiagonal_prod S (Fin n) (Fin m))

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleAPDiagonal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The diagonal inside the arithmetic-progression tensor

The triples `(2s, s+t, 2t)` for `s,t < r` are arithmetic progressions in
`Fin (2*r)`. At each of the three sites the incident pair determines both
parameters. Selecting those local pairs therefore leaves an independent
common label of size `r²`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

def twiceLabel {r : ℕ} (s : Fin r) : Fin (2*r) := ⟨2*s.val, by omega⟩
def sumLabel {r : ℕ} (s t : Fin r) : Fin (2*r) := ⟨s.val+t.val, by omega⟩

def progression {r : ℕ} (a : Fin r × Fin r) : Fin (2*r) × Fin (2*r) × Fin (2*r) :=
  (twiceLabel a.1, sumLabel a.1 a.2, twiceLabel a.2)

def readPair {r : ℕ} (i : Fin 3) (a : Fin r × Fin r) :=
  triangleWireTerm (2*r) (progression a) i

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralPoint
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral evaluation and tensor rank

We record the properties of a normalized spectral point needed for a rank lower
bound. All local maps act on actual three-site coefficient tensors. The
comparison with asymptotic rank follows by applying the exact rank comparison
to every positive tensor power.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped NNReal

section

/-- The normalized, multiplicative, restriction-monotone evaluation underlying a
three-site spectral point. Only its laws used in the rank comparison are required. -/
structure RankFunctional (F : Type*) [Field F] where
  value {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] : Tensor F X Y Z → ℝ≥0
  diagonal (r : ℕ) : value (Tensor.diagonal (K := F) (Fin r)) = r
  product {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [Fintype U] [Fintype V] [Fintype W] (T : Tensor F X Y Z) (S : Tensor F U V W) :
    value (Tensor.product T S) = value T * value S
  restrict_le {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [Fintype U] [Fintype V] [Fintype W] (T : Tensor F X Y Z)
      (A : U → X → F) (B : V → Y → F) (C : W → Z → F) :
    value (Tensor.restrict A B C T) ≤ value T

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_WireProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix multiplication as a product of wires

Each shared wire is an identity matrix at its two endpoints and has a
one-dimensional slot at the remaining site. After grouping the two nontrivial
legs at each site in cyclic order, the three wires give the coefficient tensor
of rectangular matrix multiplication.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

/-- The identity wire between sites one and two. -/
def wire12 (F : Type*) [Zero F] [One F] (n : ℕ) : Tensor F (Fin n) (Fin n) Unit :=
  fun i j _ ↦ if i = j then 1 else 0

/-- The identity wire between sites two and three. -/
def wire23 (F : Type*) [Zero F] [One F] (n : ℕ) : Tensor F Unit (Fin n) (Fin n) :=
  fun _ i j ↦ if i = j then 1 else 0

/-- The identity wire between sites three and one. -/
def wire31 (F : Type*) [Zero F] [One F] (n : ℕ) : Tensor F (Fin n) Unit (Fin n) :=
  fun i _ j ↦ if j = i then 1 else 0

/-- Group the two incident wire legs at the first site. -/
def wireSite1Equiv (n12 n31 : ℕ) :
    Fin n31 × Fin n12 ≃ (Fin n12 × Unit) × Fin n31 where
  toFun x := ((x.2, ()), x.1)
  invFun x := (x.2, x.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Group the two incident wire legs at the second site. -/
def wireSite2Equiv (n12 n23 : ℕ) :
    Fin n12 × Fin n23 ≃ (Fin n12 × Fin n23) × Unit where
  toFun x := (x, ())
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Group the two incident wire legs at the third site. -/
def wireSite3Equiv (n23 n31 : ℕ) :
    Fin n23 × Fin n31 ≃ (Unit × Fin n23) × Fin n31 where
  toFun x := (((), x.1), x.2)
  invFun x := (x.1.2, x.2)
  left_inv _ := rfl
  right_inv _ := rfl

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteRankFunctional
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluating three-site tensors at a finite-site spectral point

The site-indexed coefficient convention and the curried convention used by
matrix multiplication describe the same three-index arrays. In particular,
their products, diagonals, and three local restricting maps agree after
relabeling coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal
noncomputable section

def tuple {A : Fin 3 → Type*} (x : A 0) (y : A 1) (z : A 2) : ∀ i, A i :=
  Fin.cons x (Fin.cons y (Fin.cons z (fun i => i.elim0)))

def coords (A : Fin 3 → Type*) : (∀ i, A i) ≃ A 0 × A 1 × A 2 :=
  (Fin.consEquiv A).symm.trans ((Equiv.refl _).prodCongr (piFinTwoEquiv _))

variable {F : Type*} [CommSemiring F] {X Y Z U V W : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]

/-- Regard a matrix-multiplication coefficient array as a tensor on three sites. -/
def ofThree (T : Tensor F X Y Z) : Raw (Fin 3) F where
  Leg := ![X, Y, Z]
  finiteLeg := tuple (inferInstanceAs (Fintype X)) (inferInstanceAs (Fintype Y)) (inferInstanceAs (Fintype Z))
  coeff := fun x => T (x 0) (x 1) (x 2)

/-- Local restriction agrees in the curried and site-indexed conventions. -/
theorem ofThree_restrict (T : Tensor F X Y Z) (A : U → X → F) (B : V → Y → F) (C : W → Z → F) :
    (ofThree (Tensor.restrict A B C T)).Restricts (ofThree T) := by
  let : DecidableEq (Fin 3) := fun i j => Classical.propDecidable (i = j)
  let M : ∀ i, (ofThree (Tensor.restrict A B C T)).Leg i → (ofThree T).Leg i → F := tuple A B C
  refine ⟨M, fun p => ?_⟩
  change (∑ x, ∑ y, ∑ z, A (p 0) x * B (p 1) y * C (p 2) z * T x y z) =
    ∑ q : (i : Fin 3) → (ofThree T).Leg i, T (q 0) (q 1) (q 2) * ∏ i, M i (p i) (q i)
  let e := coords (ofThree T).Leg
  calc
    _ = ∑ q : X × Y × Z, A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2 * T q.1 q.2.1 q.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      apply Fintype.sum_equiv e.symm
      intro q
      simp only [Fin.prod_univ_three]
      change A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2 * T q.1 q.2.1 q.2.2 =
        T q.1 q.2.1 q.2.2 * (A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2)
      ac_rfl

/-- The grouped tensor product in both coordinate conventions pairs the same three indices. -/
theorem ofThree_product (T : Tensor F X Y Z) (S : Tensor F U V W) :
    (ofThree (Tensor.product T S)).Equivalent ((ofThree T).mul (ofThree S)) := by
  let e : ∀ i, (ofThree (Tensor.product T S)).Leg i ≃ ((ofThree T).mul (ofThree S)).Leg i :=
    tuple (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  apply Raw.reindex_equivalent e
  intro p
  rfl

theorem diagonal_eq_sum {α : Type} [Fintype α] [DecidableEq α] (q : Fin 3 → α) :
    (if q 0 = q 1 ∧ q 0 = q 2 then (1 : F) else 0) =
      ∑ a : α, @ite F (q = fun _ => a) (Classical.propDecidable _) 1 0 := by
  have eq (a : α) : q = (fun _ => a) ↔ q 0 = a ∧ q 1 = a ∧ q 2 = a := by
    simp [funext_iff, Fin.forall_fin_succ]
  simp_rw [eq]
  rw [Finset.sum_eq_single (q 0)]
  · simp [eq_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The full diagonal in the rank model is the common-label site diagonal. -/
theorem ofThree_diagonal (α : Type) [Fintype α] [DecidableEq α] :
    (ofThree (Tensor.diagonal (K := F) α)).Equivalent (Raw.diagonal (Fin 3) F α) := by
  let e : ∀ i, (ofThree (Tensor.diagonal (K := F) α)).Leg i ≃ α :=
    tuple (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  apply Raw.reindex_equivalent e
  intro x
  exact diagonal_eq_sum (F := F) (fun i => e i (x i))

/-- Evaluation at a normalized three-site spectral point gives the multiplicative,
restriction-monotone functional used for the rectangular rank bounds. -/
def rankFunctionalOfSpectrum {K : Type*} [Field K]
    (f : normalizedSpectrum (fun x y : TensorClass.{0} (Fin 3) K => x ≤ y)) : RankFunctional K where
  value T := f.1 (ofRaw (ofThree T))
  diagonal r := by
    rw [ofRaw_eq_iff.mpr (ofThree_diagonal (F := K) (Fin r)), ofRaw_diagonal_fin_eq_natCast]
    exact map_natCast (normalizedSpectrum.toRingHom f) r
  product T S := by
    rw [ofRaw_eq_iff.mpr (ofThree_product T S), ofRaw_mul]
    exact f.2.2.2.2.1 _ _
  restrict_le T A B C := f.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (ofThree_restrict T A B C))

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteWireClasses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three-site wire classes as partial diagonals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open scoped Classical

def occupiedLeg {α : Type} {p : Prop} (h : p) : α ≃ (p → α) where
  toFun a _ := a
  invFun f := f h
  left_inv _ := rfl
  right_inv _ := rfl

def emptyLeg {α : Type} {p : Prop} (h : ¬ p) : Unit ≃ (p → α) where
  toFun _ hp := (h hp).elim
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun hp ↦ (h hp).elim

def threeLegs {A : Fin 3 → Type*} (x : A 0) (y : A 1) (z : A 2) : ∀ i, A i :=
  Fin.cons x (Fin.cons y (Fin.cons z (fun i ↦ i.elim0)))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PlaneCopying
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Copying a common basis label in the spectral plane

A label present on two legs can be appended at a third site at a cost bounded
by half the extra path length times the logarithm of its dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {K : Type*} [Field K]

/-- The common-label copying law of Theorem `geo:spectrum`, on arbitrary finite lists
of sites, including repeated positions. -/
def PlaneCopying (P : SpectralPlacementPrices K Plane) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (T : Raw.{0} I K) (x : I → Plane) (σ : Fin 3 → I)
    {q : ℕ} (_hq : 0 < q) (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q),
    (∀ z, T.coeff z ≠ 0 → hA (z (σ 0)) = hB (z (σ 1))) →
    P.price (T.appendLabel (σ 2) (Fin q) (fun z ↦ hA (z (σ 0)))) x ≤ P.price T x +
      ((dist (x (σ 0)) (x (σ 2)) + dist (x (σ 1)) (x (σ 2)) - dist (x (σ 0)) (x (σ 1))) / 2) *
        Real.logb 2 q

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_SwapPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four-leg tensor of a weighted swap

The extra basis coordinate at the center records the pair of output
labels. When these two labels have been copied there, a single local
functional changes all nonzero swap weights to one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {G : Type} {K : Type*} [Field K] [Fintype G]

/-- The four-leg coefficient of a weighted swap, with the weight indexed by
the pair of output labels as in the two-phase construction. -/
def weightedSwapEntry (w : G × G → K) (i j i' j' : G) : K :=
  if i = j' ∧ j = i' then w (i',j') else 0

/-- The corresponding two-register operator matrix. -/
def weightedSwapMatrix (w : G × G → K) : Matrix (G × G) (G × G) K :=
  fun y x ↦ weightedSwapEntry w x.1 x.2 y.1 y.2

/-- The four-site tensor of the weighted swap. -/
def swapRaw (w : G × G → K) : Raw (Fin 4) K := operatorRaw (weightedSwapMatrix w)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_SwapWeights
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Price of the unweighted swap

The swap of two independent registers is the product of identity wires from
the first input to the second output and from the second input to the first
output. Its price therefore counts these two distances with the logarithm of
the register dimension as their common weight.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {G : Type} [Fintype G]

def leftWireLeg {I : Type} {A B : Finset I} {i : I} (ha : i ∈ A) (hb : i ∉ B) :
    G ≃ MaskLeg A G i × MaskLeg B G i where
  toFun g := (fun _ ↦ g, fun h ↦ (hb h).elim)
  invFun z := z.1 ha
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext fun h ↦ (hb h).elim)

def rightWireLeg {I : Type} {A B : Finset I} {i : I} (ha : i ∉ A) (hb : i ∈ B) :
    G ≃ MaskLeg A G i × MaskLeg B G i where
  toFun g := (fun h ↦ (ha h).elim, fun _ ↦ g)
  invFun z := z.2 hb
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun h ↦ (ha h).elim) rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_SwapReweight
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reweighting two copied swap labels at a common site -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {I G : Type} {K : Type*} [Field K] [Fintype I] [Fintype G]

/-- A tensor with one extra label at an extra site. -/
def withCentralLabel (A : I → Type) [∀ i, Fintype (A i)] (C : Type) [Fintype C]
    (coeff : C → (∀ i, A i) → K) : Raw (Option I) K where
  Leg := fun i ↦ i.elim C A
  finiteLeg := fun i ↦ by
    cases i with
    | none => exact inferInstanceAs (Fintype C)
    | some i => exact inferInstanceAs (Fintype (A i))
  coeff b := coeff (b none) (fun i ↦ b (some i))

/-- Both output labels have been copied to the central site. -/
def copiedSwapRaw (w : G × G → K) : Raw (Option (Fin 4)) K :=
  withCentralLabel (phaseLeg G G) (G × G) fun j z ↦
    if j = (z 2, z 3) then (swapRaw w).coeff z else 0

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CopySwapCoordinates
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates of the two successive label copies on a weighted swap -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {G : Type} [Fintype G] {K : Type*} [Field K]

/-- Encode the fourth coordinate of the original swap. -/
def thirdSwapLabel (w : G × G → K) (b : ((swapRaw w).group some).Leg (some 3)) :
    Fin (Fintype.card G) := Fintype.equivFin G (b ⟨3,rfl⟩)

/-- Copy the fourth coordinate to the center. -/
def firstSwapCopy (w : G × G → K) : Raw (Option (Fin 4)) K :=
  ((swapRaw w).group some).appendLabel none (Fin (Fintype.card G))
    (fun x ↦ thirdSwapLabel w (x (some 3)))

/-- Encode the third coordinate of the original swap after the first copy. -/
def secondSwapLabel (w : G × G → K) (b : (firstSwapCopy w).Leg (some 2)) :
    Fin (Fintype.card G) := Fintype.equivFin G (b.1 ⟨2,rfl⟩)

/-- Copy the third coordinate to the same center. -/
def secondSwapCopy (w : G × G → K) : Raw (Option (Fin 4)) K :=
  (firstSwapCopy w).appendLabel none (Fin (Fintype.card G))
    (fun x ↦ secondSwapLabel w (x (some 2)))

def swapCopyLegEquiv (w : G × G → K) (i : Option (Fin 4)) :
    (secondSwapCopy w).Leg i ≃ (copiedSwapRaw w).Leg i := by
  cases i with
  | none =>
    exact {
      toFun := fun b ↦ ((Fintype.equivFin G).symm (b.2 ⟨(),rfl⟩),
        (Fintype.equivFin G).symm (b.1.2 ⟨(),rfl⟩))
      invFun := fun p ↦ ((fun t ↦ (nomatch t.property), fun _ ↦ Fintype.equivFin G p.2),
        fun _ ↦ Fintype.equivFin G p.1)
      left_inv := by
        rintro ⟨⟨a,b⟩,c⟩
        apply Prod.ext
        · apply Prod.ext
          · funext t
            exact nomatch t.property
          · funext ⟨⟨⟩,_⟩
            exact (Fintype.equivFin G).apply_symm_apply _
        · funext ⟨⟨⟩,_⟩
          exact (Fintype.equivFin G).apply_symm_apply _
      right_inv := by
        rintro ⟨p,q⟩
        exact Prod.ext ((Fintype.equivFin G).symm_apply_apply p)
          ((Fintype.equivFin G).symm_apply_apply q) }
  | some i =>
    exact {
      toFun := fun b ↦ b.1.1 ⟨i,rfl⟩
      invFun := fun a ↦ ((fun t ↦ (Option.some.inj t.property).symm ▸ a,
        fun t ↦ (nomatch t.property)), fun t ↦ (nomatch t.property))
      left_inv := by
        rintro ⟨⟨a,b⟩,c⟩
        apply Prod.ext
        · apply Prod.ext
          · funext ⟨k,hk⟩
            cases Option.some.inj hk
            rfl
          · funext t
            exact nomatch t.property
        · funext t
          exact nomatch t.property
      right_inv := fun _ ↦ rfl }

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseCommonLabels
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Construction of a phase from two shared triangle labels

The fifth site receives both labels and evaluates the coefficient `M x y`.
The four terminal maps keep the two prescribed copies of each label. Grouping
permits the center to coincide with any terminal.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

def rowTriangle : Fin 3 ↪ Fin 5 := ⟨![0, 2, 4], by decide⟩
def colTriangle : Fin 3 ↪ Fin 5 := ⟨![1, 3, 4], by decide⟩
def rows : Finset (Fin 5) := {0, 2, 4}
def cols : Finset (Fin 5) := {1, 3, 4}
abbrev PairLeg (O I : Type) (j : Fin 5) := MaskLeg rows O j × MaskLeg cols I j
instance pairLegFintype {O I : Type} [Fintype O] [Fintype I] (j : Fin 5) :
    Fintype (PairLeg O I j) := Fintype.ofFinite _
def pairTerm {O I : Type} (p : O × I) (j : Fin 5) : PairLeg O I j :=
  (fun _ ↦ p.1, fun _ ↦ p.2)
def five {B : Fin 5 → Sort*} (v₀ : B 0) (v₁ : B 1) (v₂ : B 2) (v₃ : B 3) (v₄ : B 4) : ∀ i, B i :=
  Fin.cases v₀ (Fin.cases v₁ (Fin.cases v₂ (Fin.cases v₃ (Fin.cases v₄ (fun i ↦ i.elim0)))))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_Force
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First-phase forces of a weighted swap

Positions and forces are ordered by input labels `A,B` and output labels
`A',B'`. A normalized force has been divided by the common leg capacity
`m = log₂ N`. The saturation and disk arguments use only real Euclidean
geometry and the two force properties of grouped, contracted tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A force gives a linear lower bound on the price at every placement. -/
def IsNormalizedForce (m : ℝ) (price : (Fin 4 → E) → ℝ) (g : Fin 4 → E) : Prop :=
  ∀ x, m * (∑ i, ⟪g i, x i⟫_ℝ) ≤ price x

/-- The normalized rank-disk condition on the partial sums `0,u,v` of
the forces in a three-site grouping. -/
def InDiameterOneDisk (u v : E) : Prop :=
  ∃ c : E, ‖c‖ ≤ 1 / 2 ∧ ‖u - c‖ ≤ 1 / 2 ∧ ‖v - c‖ ≤ 1 / 2

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_ForceSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Attainment and linear representation of spectral forces -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators
open Submodule

/-- Joint convexity and positive homogeneity of a tensor price in its placements,
written in the equivalent sublinear form used to construct its forces. -/
structure SublinearPrice {V : Type*} [AddCommGroup V] [Module ℝ V] (h : V → ℝ) : Prop where
  hom : ∀ t : ℝ, 0 ≤ t → ∀ x, h (t • x) = t * h x
  add_le : ∀ x y, h (x + y) ≤ h x + h y

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_ForceLift
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lifting a force through a two-phase contraction

Hahn–Banach extends the boundary force from pairs of placements agreeing
on both internal wires. Testing the extended functional on one phase at a
time gives forces for both phases, and testing on glued legs gives cancellation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped InnerProductSpace BigOperators
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Placement (E : Type*) := Fin 4 → E

def glued (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (Placement E × Placement E) where
  carrier := {x | x.1 2 = x.2 0 ∧ x.1 3 = x.2 1}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun hx hy ↦ ⟨congrArg₂ (· + ·) hx.1 hy.1, congrArg₂ (· + ·) hx.2 hy.2⟩
  smul_mem' := fun t _ hx ↦ ⟨congrArg (t • ·) hx.1, congrArg (t • ·) hx.2⟩

def boundary (x : Placement E × Placement E) : Placement E :=
  ![x.1 0, x.1 1, x.2 2, x.2 3]

def boundaryLinear (m : ℝ) (g : Fin 4 → E) :
    (Placement E × Placement E) →ₗ[ℝ] ℝ where
  toFun x := m * (∑ i, ⟪g i, boundary x i⟫_ℝ)
  map_add' x y := by simp [boundary, Fin.sum_univ_four, inner_add_right] <;> ring
  map_smul' t x := by simp [boundary, Fin.sum_univ_four, real_inner_smul_right] <;> ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseKernel
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The kernel of a two-phase construction

The rows index the output registers and the columns index the input registers.
Expanding the two intermediate pairs of labels gives the contraction used
in the first-phase price estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical Kronecker

variable {G K : Type*} [Fintype G] [Field K]

/-- The kernel of the circuit with first phase `H`, second phase `D`, and
three successive pairs of local maps. -/
def twoPhaseKernel (H D A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) : Matrix (G × G) (G × G) K :=
  (A₂ ⊗ₖ B₂) * phaseWidthZero D * (A₁ ⊗ₖ B₁) * phaseWidthZero H * (A₀ ⊗ₖ B₀)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_PhaseContraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local contraction of two controlled phases

The six sites carry the four outer legs and the two internal register wires.
At an internal site the local functional pairs the output of the first
phase with the input of the second through the intermediate basis change.
At an outer site it applies the given input or output matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical BigOperators

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

/-- Sites in the concatenation are input, intermediate, and output pairs. -/
def phaseInputSites : Fin 4 → Fin 6 := ![0,1,2,3]
def phaseOutputSites : Fin 4 → Fin 6 := ![2,3,4,5]
def phaseBoundarySites : Fin 4 → Fin 6 := ![0,1,4,5]

variable {K : Type*} [Field K] {G : Type} [Fintype G]

abbrev Full (G : Type) := (i : Fin 4) → phaseLeg G G i

def fullEquiv (G : Type) : Full G ≃ (G × G) × (G × G) where
  toFun z := ((z 0,z 1),(z 2,z 3))
  invFun z := phaseCoordinates z.1.1 z.1.2 z.2.1 z.2.2
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

abbrev matching (p : G × G) : Full G := phaseCoordinates p.1 p.2 p.1 p.2

abbrev GroupLeg (G : Type) (s : Fin 4 → Fin 6) (j : Fin 6) :=
  (t : {i // s i = j}) → phaseLeg G G t.1

def localContraction (A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) (j : Fin 6) :
    GroupLeg G phaseBoundarySites j →
      GroupLeg G phaseInputSites j × GroupLeg G phaseOutputSites j → K := by
  revert j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i ↦ i.elim0))))))
  · exact fun x t ↦ A₀ (t.1 ⟨0,rfl⟩) (x ⟨0,rfl⟩)
  · exact fun x t ↦ B₀ (t.1 ⟨1,rfl⟩) (x ⟨1,rfl⟩)
  · exact fun _ t ↦ A₁ (t.2 ⟨0,rfl⟩) (t.1 ⟨2,rfl⟩)
  · exact fun _ t ↦ B₁ (t.2 ⟨1,rfl⟩) (t.1 ⟨3,rfl⟩)
  · exact fun x t ↦ A₂ (x ⟨2,rfl⟩) (t.2 ⟨2,rfl⟩)
  · exact fun x t ↦ B₂ (x ⟨3,rfl⟩) (t.2 ⟨3,rfl⟩)

def pairGrouping {I J : Type} [Fintype I] [Fintype J] (σ τ : I → J)
    (T U : Raw.{0} I K) :
    ((∀ i, T.Leg i) × (∀ i, U.Leg i)) ≃
      (∀ j, ((T.group σ).mul (U.group τ)).Leg j) :=
  ((groupIndexEquiv σ T.Leg).prodCongr (groupIndexEquiv τ U.Leg)).trans
    (Equiv.arrowProdEquivProdArrow J (T.group σ).Leg (U.group τ).Leg).symm

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_CharacterSaturation
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The character-table price on every rectangle

This section applies the spectral plane and copying hypotheses of the
manuscript to the actual full Fourier matrix over the input field. All
aspect ratios, including collapsed sides, are allowed.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

/-- The additional geometric properties of the planar prices in the
spectral-plane and copying theorem. -/
structure FourierPlaneLaws {K : Type*} [Field K] (P : SpectralPlacementPrices K Plane) : Prop where
  sublinear : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), SublinearPrice (P.price T)
  flat : ∀ (S : Finset Plane) (hS : S.Nonempty), P.diagonal S = meanWidth S hS

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.HyperbolicGroups_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI



section

section

/-!
Finite complexes are standard barycentric realizations of finite abstract
simplicial complexes. Area-counted elementary edge homotopies encode the
usual triangular disk diagrams, allowing spurs and collapsed edges. Null edge
loops (equivalently closed lifts to the universal cover) are those admitting
such a disk, without any area bound. Asphericity is vanishing of all higher
homotopy groups of this finite polyhedron. The CAT conditions use the standard
squared-distance / hyperbolic-cosh comparison formulations.
-/

noncomputable section
open scoped Topology ContinuousMap

namespace HyperbolicObstruction

/-- A constant-speed metric segment, parametrized on [0,1]. -/
def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y

/-- The CN characterization of CAT(0), with whole metric segments. -/
def CATZero (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y ∧
    ∀ z : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist z (γ t) ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
        t * (1 - t) * dist x y ^ 2

universe u


end HyperbolicObstruction


end
end
end

end OAI
end

section
-- module Solutions.OAIQ556.HyperbolicGroups_CATZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap

noncomputable section
namespace HyperbolicObstruction
namespace CATZero

variable {X : Type*} [MetricSpace X]

/-- The comparison segment chosen from the CAT(0) comparison condition. -/
def segment (h : CATZero X) (x y : X) : ℝ → X := (h x y).choose

end CATZero
end HyperbolicObstruction

end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ556.Perceptron_Cascade_PoissonWeightedTotal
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
-- module Solutions.OAIQ556.Perceptron_Cascade_WeightedTotalBiasedLaw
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
-- module Solutions.OAIQ556.Perceptron_Variational_FocusedShapeProbability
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
-- module Solutions.OAIQ556.SpectralBooks_PlacementConvexity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Consequences of convexity of placed diagonal prices

A finite list of synchronized straight-line interpolations is recorded by its
finite set of endpoint pairs. Duplicates at an occupied site have no effect
on the diagonal price. In a homogeneous flat, the midpoint inequality for
all pairs of vertices implies subadditivity for Minkowski addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Joint convexity of diagonal prices along synchronized straight lines. -/
def JointlyConvexPrice (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
      a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PatchPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices on a Euclidean patch and their infinitesimal limits

The synchronized convexity inequality can be used within a bounded patch.
At an interior point every fixed finite configuration lies in the patch
after a sufficiently small dilation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Classical Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint convexity of placed prices when all the endpoints belong to a patch. -/
def JointlyConvexPriceOn (C : Set E) (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → (∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
        a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

/-- All rescaled finite prices at the same point have the specified limits. -/
def IsTangentPriceAt (δ : Finset E → ℝ) (y : E) (D : Finset E → ℝ) : Prop :=
  ∀ S : Finset E, S.Nonempty → Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
    (𝓝[>] 0) (𝓝 (D S))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_EuclideanPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal price inequalities on an embedded Euclidean patch

These properties are the inputs to the geometric part of the flat
diagonal law. Joint convexity and the metric bounds are only needed within
the embedded patch. Monotonicity and intersecting submodularity are properties
of the price on finite collections of sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure DiagonalPriceLawsOn (C : Set E) (δ : Finset E → ℝ) : Prop where
  monotone : Monotone δ
  submodular : IntersectingSubmodular δ
  jointlyConvex : JointlyConvexPriceOn C δ
  wire : ∀ a ∈ C, ∀ b ∈ C, δ {a, b} = dist a b
  triangle_le : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, δ {a, b, c} ≤
    (dist a b + dist b c + dist c a) / 2

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_WidthPartition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Splitting mean width over the maximizing sites

The normal cones cover all directions and have Gaussian-null pairwise overlaps.
This yields the sum of the marginal integrals at the end of the flat diagonal law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translate the sites so that the specified vertex is the origin. -/
def centeredSites (S : Finset E) (v : E) : Finset E := S.image (· - v)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_LocalPatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local comparison at a site of a convex Euclidean patch

To estimate the increment when a new site separates from an old one, shrink
the configuration about the old site. The contracted points lie in its convex
hull. On dividing by the step size, the prices of the contracted configurations
converge to the tangent mean widths. Taking the dilation to infinity isolates
the directions that support the original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized prices of translated and contracted finite configurations have
the specified Gaussian mean width as their tangent price at `y`. -/
def HasTangentMeanWidth (δ : Finset E → ℝ) (y : E) : Prop :=
  ∀ (U : Finset E) (hU : U.Nonempty),
    Tendsto (fun h : ℝ ↦ δ (U.image (fun w ↦ y + h • w)) / h)
      (𝓝[>] 0) (𝓝 (meanWidth U hU))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_FlatPatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from interior tangent prices to the price of a Euclidean patch

At a positive dilation, the marginal bound at each occupied site involves its
normal cone. These cones partition the Gaussian directions up to null sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def marginal (S : Finset E) (v : E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u in normalConeAtZero (centeredSites S v),
    max ⟪u, v⟫ 0 ∂stdGaussian E

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SegmentAdditivity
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
-- module Solutions.OAIQ556.SpectralBooks_MinkowskiSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support functions of Minkowski sums and continuity of Gaussian mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function restricted to the unit sphere, with its uniform topology. -/
def sphereSupport (S : Finset E) (hS : S.Nonempty) : C(sphere (0 : E) 1, ℝ) where
  toFun u := support S hS u
  continuous_toFun := Continuous.finset_sup'_apply hS (fun _ _ ↦
    continuous_subtype_val.inner continuous_const)

/-- The continuous functions generating the triangle approximation space. -/
def triangleSupports (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set C(sphere (0 : E) 1, ℝ) :=
  {f | ∃ a b c : E, f = sphereSupport {a, b, c} (Finset.insert_nonempty _ _)}

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_TriangleDensity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian smoothing of the absolute projections in the triangle-density argument -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ContDiff

section

/-- The one-variable profile used to recover the even moments of a hemisphere restriction. -/
noncomputable def gaussianAbsProfile (a : ℝ) : ℝ :=
  ∫ x, |x + a| ∂gaussianReal 0 1

open scoped RealInnerProductSpace

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_MinkowskiDensity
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
-- module Solutions.OAIQ556.SpectralBooks_IncrementFormat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Site coordinates for the one-site increment

The first summand of `IncrementSite` indexes the intersection `I`. The second
indexes the added site (`none`) and the sites of `A ∖ I` (`some j`).
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Sites used to append a common label. -/
abbrev IncrementSite (k m : ℕ) := Fin (k + 1) ⊕ Option (Fin m)

/-- Basis indices for the tensor product of the supplied diagonals. -/
def incrementOldInput (q k m L : ℕ) : IncrementSite k m → Type
  | .inl _ => Fin q × Fin L
  | .inr none => Fin L
  | .inr (some _) => Fin q

/-- Basis indices after appending a second label on the intersection. -/
def incrementSiteOutput (q k m : ℕ) : IncrementSite k m → Type
  | .inl _ => Fin q × Fin q
  | .inr _ => Fin q

instance instFintypeIncrementOldInput (q k m L : ℕ) (i : IncrementSite k m) : Fintype (incrementOldInput q k m L i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype (Fin q × Fin L))
  | .inr none => inferInstanceAs (Fintype (Fin L))
  | .inr (some _) => inferInstanceAs (Fintype (Fin q))

instance instFintypeIncrementSiteOutput (q k m : ℕ) (i : IncrementSite k m) : Fintype (incrementSiteOutput q k m i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype (Fin q × Fin q))
  | .inr _ => inferInstanceAs (Fintype (Fin q))

/-- Grouping the individual output site indices into the label record used in
coefficient extraction and the two diagonal specializations. -/
def incrementOutputCoordinate (q k m : ℕ) :
    (∀ i, incrementSiteOutput q k m i) ≃ IncrementCoordinate q k m where
  toFun x := {
    h := (x (.inl 0)).1
    a := (x (.inl 0)).2
    g := x (.inr none)
    hOther := fun j ↦ (x (.inl j.succ)).1
    v := fun j ↦ (x (.inl j.succ)).2
    hExtra := fun j ↦ x (.inr (some j)) }
  invFun c := fun i ↦ match i with
    | .inl j => Fin.cases (c.h, c.a) (fun t ↦ (c.hOther t, c.v t)) j
    | .inr none => c.g
    | .inr (some j) => c.hExtra j
  left_inv x := by
    funext i
    rcases i with j | j
    · refine Fin.cases ?_ (fun t ↦ ?_) j <;> rfl
    · cases j <;> rfl
  right_inv c := by rfl

/-- The first diagonal has label `s.1` at every site and the second has
label `s.2` at each site of the intersection. -/
def incrementTargetBasis (q k m : ℕ) (s : Fin q × Fin q) : ∀ i, incrementSiteOutput q k m i
  | .inl _ => s
  | .inr _ => s.1

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementRestriction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restriction of the product of common-label diagonals

The two input diagonals have independent labels `h : Fin q` and `l : Fin L`.
Their tensor product at the specified sites is a sum of pure coordinate
tensors indexed by `(h,l)`. We expand the local coefficient maps of the
increment proof into a many-site tensor restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {F : Type*} [Field F]

/-- A basis term of the tensor product of the original `q`-diagonal on the
old sites and the `L`-diagonal on the intersection together with the new site. -/
def incrementSourceBasis (q k m L : ℕ) (s : Fin q × Fin L) :
    ∀ i, incrementOldInput q k m L i
  | .inl _ => s
  | .inr none => s.2
  | .inr (some _) => s.1

def incrementLocalMatrices {q k m L : ℕ}
    (U : Fin q → Fin q → Fin L → F) (V : Fin k → Fin q → Fin q → Fin L → F)
    (Z : Fin q → Fin L → F) :
    ∀ i, incrementSiteOutput q k m i → incrementOldInput q k m L i → F
  | .inl j => Fin.cases
      (fun y s ↦ if y.1 = s.1 then U y.1 y.2 s.2 else 0)
      (fun j y s ↦ if y.1 = s.1 then V j y.1 y.2 s.2 else 0) j
  | .inr none => Z
  | .inr (some _) => fun (y h : Fin q) ↦ if y = h then 1 else 0

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IncrementMasks
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring the source and target of the common-label degeneration

In the ambient site set the three masks are the intersection `I`, the old
sites `A`, and `I ∪ {z}`. The fourth mask, `A ∪ {z}`, is the full site set.
The two independent labels in each basis presentation give the product of
the corresponding partially supported diagonal classes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

/-- The old sites that receive both labels. -/
def incrementJointMask (k m : ℕ) : Finset (IncrementSite k m) :=
  Finset.univ.map Function.Embedding.inl

/-- The occupied sites before inserting the new site. -/
def incrementOldMask (k m : ℕ) : Finset (IncrementSite k m) :=
  Finset.univ.erase (.inr none)

/-- The sites on which the auxiliary label is initially supplied. -/
def incrementAuxMask (k m : ℕ) : Finset (IncrementSite k m) :=
  insert (.inr none) (incrementJointMask k m)

def bothLabels {α β : Type} {P Q : Prop} (h : P) (k : Q) :
    α × β ≃ (P → α) × (Q → β) where
  toFun x := (fun _ ↦ x.1, fun _ ↦ x.2)
  invFun x := (x.1 h, x.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

def leftLabel {α β : Type} {P Q : Prop} (h : P) (k : ¬Q) :
    α ≃ (P → α) × (Q → β) where
  toFun a := (fun _ ↦ a, fun z ↦ (k z).elim)
  invFun x := x.1 h
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext fun z ↦ (k z).elim)

def rightLabel {α β : Type} {P Q : Prop} (h : ¬P) (k : Q) :
    β ≃ (P → α) × (Q → β) where
  toFun b := (fun z ↦ (h z).elim, fun _ ↦ b)
  invFun x := x.2 k
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun z ↦ (h z).elim) rfl

def sourceLegEquiv (q k m L : ℕ) (i : IncrementSite k m) : incrementOldInput q k m L i ≃
    MaskLeg (incrementOldMask k m) (Fin q) i × MaskLeg (incrementAuxMask k m) (Fin L) i := by
  rcases i with j | j
  · exact bothLabels (by simp [incrementOldMask]) (by simp [incrementAuxMask, incrementJointMask])
  · cases j with
    | none => exact rightLabel (by simp [incrementOldMask]) (by simp [incrementAuxMask])
    | some j => exact leftLabel (by simp [incrementOldMask]) (by simp [incrementAuxMask, incrementJointMask])

def targetLegEquiv (q k m : ℕ) (i : IncrementSite k m) : incrementSiteOutput q k m i ≃
    MaskLeg Finset.univ (Fin q) i × MaskLeg (incrementJointMask k m) (Fin q) i := by
  rcases i with j | j
  · exact bothLabels (Finset.mem_univ _) (by simp [incrementJointMask])
  · exact leftLabel (Finset.mem_univ _) (by simp [incrementJointMask])

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IntersectingSubmodularity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Intersecting submodularity at a spectral placement

The four partial diagonals are evaluated by a single point of the tensor
spectrum on the same placement. We apply the finite common-label degeneration
at that point, eliminate its linear label overhead and telescope.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

section

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

/-- d13f23b provides `Nontrivial (α ⊕ β)`; our Mathlib does not. -/
instance instNontrivialSumQ556_p1 {α β : Type*} [Nonempty α] [Nonempty β] :
    Nontrivial (α ⊕ β) :=
  ⟨⟨Sum.inl (Classical.arbitrary α), Sum.inr (Classical.arbitrary β), Sum.inl_ne_inr⟩⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SpectralFlatLaw
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The flat diagonal law for spectral placement prices

Synchronized geodesic convexity is the geometric input. Monotonicity,
intersecting submodularity, and the triangle semiperimeter upper bound follow
from the evaluations of the concrete tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open HyperbolicObstruction Set
open scoped Classical

section

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)
  (hX : CATZero X)

/-- Joint price convexity for the binary common diagonal along geodesics.
This is the specialization of the cited joint convexity theorem to a placed
diagonal tensor. -/
def JointlyConvexDiagonal : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (p q : I → X) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    P.price (Raw.diagonal I K (Fin 2)) (fun i ↦ CATZero.segment hX (p i) (q i) t) ≤
      (1-t) * P.price (Raw.diagonal I K (Fin 2)) p + t * P.price (Raw.diagonal I K (Fin 2)) q

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_RectangleWidth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common diagonal price of the four rectangle corners

The corner set is the Minkowski sum of its two centered axial segments.
Mean width is additive on that sum and agrees with length on each segment.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Pointwise

local instance rectangleWidthDecidableEq : DecidableEq Plane := Classical.decEq _

def xy (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedLargeOrders
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joint geometric-border lower bound in the large-order range -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks
noncomputable section

universe u v

def batchRankFraction : ℝ := (2:ℝ)^(-(100:ℤ)) / 400

end
end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_DirectionalPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sublinear prices at the origin of the plane

Joint convexity gives a finite right derivative on every line through the
common origin. The derivatives are positively homogeneous and obey the
same convex interpolation inequalities as the original price.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Set OAI.LinearAlgebra.SpectralBooks
open scoped Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The price in the tangent plane, evaluated on a placement direction. -/
noncomputable def directionalPrice (f : V → ℝ) (x : V) : ℝ :=
  limUnder (𝓝[>] 0) (fun h : ℝ ↦ f (h • x) / h)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PriceLimit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint limits of placement prices in a pointed rescaling

The transport bound for the price of a placed tensor controls its rescaled
value by the sum of the rescaled distances of the indices to a single site.
Thus one ultrafilter can be used for every placement and every tensor. The
transport bound and the zero price of a collapsed placement pass to the limit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology HyperbolicObstruction

/-- The limit along a common ultrafilter of the price of a placed tensor. -/
noncomputable def blowupPriceFamily {I Y A : Type*} {X : I → Type*} (u : Ultrafilter I) (scale : I → ℝ)
    (point : ∀ i, Y → X i) (price : ∀ i, (A → X i) → ℝ) (x : A → Y) : ℝ :=
  limUnder (u : Filter I) (fun i => price i (point i ∘ x) / scale i)

/-- A price obeying the finite weighted transport bound has a limit at every
placement in a pointed blowup. In the spectral-space application the weight of
an index is the base-two logarithm of its local dimension. -/
theorem blowupPriceFamily_spec {I Y A : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y]
    [Fintype A] (u : Ultrafilter I) (scale : I → ℝ) (hs : ∀ i, 0 < scale i)
    (point : ∀ i, Y → X i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q)))
    (w : A → ℝ) (price : ∀ i, (A → X i) → ℝ)
    (hzero : ∀ i (p : X i), price i (fun _ => p) = 0)
    (htransport : ∀ i x y, dist (price i x) (price i y) ≤ ∑ a, dist (x a) (y a) * w a) :
    (∀ x : A → Y, Tendsto (fun i => price i (point i ∘ x) / scale i)
      (u : Filter I) (𝓝 (blowupPriceFamily u scale point price x))) ∧
    (∀ y : Y, blowupPriceFamily u scale point price (fun _ => y) = 0) ∧
    ∀ x y : A → Y, dist (blowupPriceFamily u scale point price x) (blowupPriceFamily u scale point price y)
      ≤ ∑ a, dist (x a) (y a) * w a := by
  let v (x : A → Y) (i : I) := price i (point i ∘ x) / scale i
  let cost (x y : A → Y) (i : I) := ∑ a, (dist (point i (x a)) (point i (y a)) / scale i) * w a
  have hcost (x y : A → Y) : Tendsto (cost x y) (u : Filter I) (𝓝 (∑ a, dist (x a) (y a) * w a)) :=
    tendsto_finsetSum _ (fun a _ => (hdist (x a) (y a)).mul_const (w a))
  have hle (x y : A → Y) (i : I) : dist (v x i) (v y i) ≤ cost x y i := by
    have hh := div_le_div_of_nonneg_right (htransport i (point i ∘ x) (point i ∘ y)) (hs i).le
    simp only [v, cost, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hs i)]
    simpa only [Real.dist_eq, Finset.sum_div, div_mul_eq_mul_div, Function.comp_apply] using hh
  have hconstant (y : Y) (i : I) : v (fun _ => y) i = 0 := by
    change price i (fun _ => point i y) / scale i = 0
    rw [hzero, zero_div]
  have hlim (x : A → Y) : Tendsto (v x) (u : Filter I) (𝓝 (blowupPriceFamily u scale point price x)) := by
    let c : A → Y := fun _ => y₀
    let B := (∑ a, dist (x a) (c a) * w a) + 1
    have hB : ∀ᶠ i in (u : Filter I), cost x c i < B :=
      (hcost x c).eventually (gt_mem_nhds (lt_add_one _))
    have hmem : Metric.closedBall (0 : ℝ) B ∈ u.map (v x) := by
      apply hB.mono
      intro i hi
      have h := hle x c i
      rw [show v c i = 0 from hconstant y₀ i] at h
      exact h.trans hi.le
    obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' _ hmem
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  refine ⟨hlim, fun y => tendsto_nhds_unique (hlim _)
    (tendsto_const_nhds.congr fun i => (hconstant y i).symm), ?_⟩
  exact fun x y => le_of_tendsto_of_tendsto ((hlim x).dist (hlim y)) (hcost x y)
    (Eventually.of_forall (hle x y))

/-- Compatibility of prices with grouping sites or inserting trivial slots
passes through a blowup along the same map of site labels. -/
theorem blowupPriceFamily_reindex {I Y A B : Type*} {X : I → Type*} (u : Ultrafilter I) (scale : I → ℝ)
    (point : ∀ i, Y → X i) (e : A → B) (P : ∀ i, (A → X i) → ℝ) (Q : ∀ i, (B → X i) → ℝ)
    (he : ∀ i (x : B → X i), P i (x ∘ e) = Q i x) (y : B → Y) :
    blowupPriceFamily u scale point P (y ∘ e) = blowupPriceFamily u scale point Q y := by
  unfold blowupPriceFamily
  congr 1
  funext i
  rw [← he i (point i ∘ y)]
  rfl

/-- A wire, whose price is the distance of its two endpoints, retains exactly
the distance of the limiting placement. -/
theorem blowupPriceFamily_wire {I Y : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [PseudoMetricSpace Y]
    (u : Ultrafilter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q))) (x : Fin 2 → Y) :
    blowupPriceFamily u scale point (fun i (z : Fin 2 → X i) => dist (z 0) (z 1)) x = dist (x 0) (x 1) :=
  (hdist (x 0) (x 1)).limUnder_eq

/-- On a fixed set of sites, joint convergence of tensor prices and their
common normalization gives a single spectral point for all the limiting
prices. Only tensors admitting a restriction to the unit need a log-price.
The limiting normalization may vanish. -/
theorem normalizedSpectralPrice_limit {I S R : Type*} [Semiring S]
    (restricts : S → S → Prop) (hrank : ∀ x, ∃ n : ℕ, restricts x n)
    (u : Ultrafilter I) (φ : I → normalizedSpectrum restricts) {c : I → ℝ} {d : ℝ}
    (hc : Tendsto c (u : Filter I) (𝓝 d)) (tensor : R → S) (hunit : ∀ t, restricts 1 (tensor t))
    (price : R → ℝ)
    (hprice : ∀ x, Tendsto (fun i => c i * Real.logb 2 ((φ i).val (tensor x) : ℝ))
      (u : Filter I) (𝓝 (price x))) :
    ∃ ψ : normalizedSpectrum restricts, ∀ x, price x = d * Real.logb 2 (ψ.val (tensor x) : ℝ) := by
  let : CompactSpace (normalizedSpectrum restricts) :=
    isCompact_iff_compactSpace.mp (isCompact_normalizedSpectrum restricts hrank)
  obtain ⟨ψ, _, hψ⟩ := isCompact_univ.ultrafilter_le_nhds' (u.map φ) (show Set.univ ∈ u.map φ from Filter.univ_mem)
  have hφ : Tendsto φ (u : Filter I) (𝓝 ψ) := hψ
  exact ⟨ψ, fun x => tendsto_nhds_unique (hprice x)
    (hc.mul (((continuous_log_price (hunit x)).tendsto ψ).comp hφ))⟩

/-- Finite sets of distinct limiting sites have distinct representatives
eventually, even when the maps approximating the entire cone are not injective. -/
theorem eventually_injOn_of_rescaled_dist {I Y : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] [MetricSpace Y]
    (l : Filter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      l (𝓝 (dist p q))) (s : Finset Y) :
    ∀ᶠ i in l, Set.InjOn (point i) s := by
  have hev (p q : Y) : ∀ᶠ i in l, point i p = point i q → p = q := by
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ _ => hpq
    · filter_upwards [(hdist p q).eventually (lt_mem_nhds (dist_pos.mpr hpq))] with i hi he
      simp [he] at hi
  filter_upwards [(s.eventually_all).2 fun p _ => (s.eventually_all).2 fun q _ => hev p q]
    with i hi
  exact fun p hp q hq => hi p hp q hq

/-- If the original prices on each placement of distinct sites admit a common
spectral point normalized by the binary full diagonal, the same is true after
rescaling and passing to the tangent limit. All tensors on the finite set of
sites use the same limiting spectral point. -/
theorem blowupPriceFamily_spectral {I Y A S R : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] [MetricSpace Y] [Fintype A] [Semiring S]
    (restricts : S → S → Prop) (hrank : ∀ x, ∃ n : ℕ, restricts x n)
    (u : Ultrafilter I) (scale : I → ℝ) (point : ∀ i, Y → X i)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter I) (𝓝 (dist p q)))
    (tensor : R → S) (hunit : ∀ t, restricts 1 (tensor t))
    (δ : ∀ i, (A → X i) → ℝ) (price : R → ∀ i, (A → X i) → ℝ)
    (hnormal : ∀ i (x : A → X i), Function.Injective x → ∃ φ : normalizedSpectrum restricts,
      ∀ t, price t i x = δ i x * Real.logb 2 (φ.val (tensor t) : ℝ))
    (p : A → Y) (hp : Function.Injective p)
    (hδ : Tendsto (fun i => δ i (point i ∘ p) / scale i) (u : Filter I)
      (𝓝 (blowupPriceFamily u scale point δ p)))
    (hprice : ∀ t, Tendsto (fun i => price t i (point i ∘ p) / scale i)
      (u : Filter I) (𝓝 (blowupPriceFamily u scale point (price t) p))) :
    ∃ ψ : normalizedSpectrum restricts, ∀ t,
      blowupPriceFamily u scale point (price t) p = blowupPriceFamily u scale point δ p * Real.logb 2 (ψ.val (tensor t) : ℝ) := by
  classical
  let valid (i : I) (φ : normalizedSpectrum restricts) :=
    ∀ t, price t i (point i ∘ p) = δ i (point i ∘ p) * Real.logb 2 (φ.val (tensor t) : ℝ)
  have hvalid : ∀ᶠ i in (u : Filter I), ∃ φ, valid i φ := by
    filter_upwards [eventually_injOn_of_rescaled_dist (u : Filter I) scale point hdist
      (Finset.univ.image p)] with i hi
    apply hnormal
    intro a b he
    exact hp (hi (Finset.mem_image_of_mem p (Finset.mem_univ a))
      (Finset.mem_image_of_mem p (Finset.mem_univ b)) he)
  obtain ⟨_, φ₀, _⟩ := hvalid.exists
  let φ (i : I) := if h : ∃ φ, valid i φ then h.choose else φ₀
  have he : ∀ᶠ i in (u : Filter I), valid i (φ i) := hvalid.mono fun i hi => by
    simpa only [φ, dite_eq_left hi] using hi.choose_spec
  apply normalizedSpectralPrice_limit restricts hrank u φ hδ tensor hunit
  intro t
  apply (hprice t).congr'
  filter_upwards [he] with i hi
  rw [hi t]
  ring

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PriceBlowup
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral prices on metric blowups

All placed tensors on all finite site sets use one ultrafilter. A finite
placement of distinct sites stays injective eventually, so compactness of the
normalized spectrum in its original tensor semiring supplies its limiting
spectral point. The completed CAT(0) tangent cone is such a blowup.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction SiteTensor

variable {K X Y L : Type*} [Field K] [PseudoMetricSpace X] [MetricSpace Y]

/-- Spectral placement prices on a space whose distances are ultralimits of
rescaled distances in a family of spectral spaces. -/
def blowupFamily {Z : L → Type*} [∀ i, PseudoMetricSpace (Z i)]
    (H : ∀ i, SpectralPlacementPrices K (Z i))
    (u : Ultrafilter L) (scale : L → ℝ) (hs : ∀ i, 0 < scale i)
    (point : ∀ i, Y → Z i) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q))) :
    SpectralPlacementPrices K Y := by
  have spec {I : Type} [Fintype I] (T : Raw.{0} I K) :=
    blowupPriceFamily_spec u scale hs point y₀ hdist _ (fun i => (H i).price T)
      (fun i => (H i).collapsed T) (fun i => (H i).transport T)
  refine {
    price := fun T => blowupPriceFamily u scale point (fun i => (H i).price T)
    zero_tensor := ?_
    collapsed := fun T => (spec T).2.1
    group := fun T σ => blowupPriceFamily_reindex u scale point σ _ _ (fun i => (H i).group T σ)
    wire := ?_
    transport := fun T => (spec T).2.2
    dist_le_diagonal := ?_
    normalized := ?_ }
  · intro I _ T h x
    apply tendsto_nhds_unique ((spec T).1 x)
    simpa only [fun i => (H i).zero_tensor T h, zero_div] using
      (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto _ (u : Filter L) _)
  · intro x
    rw [show (fun i => (H i).price (Raw.diagonal (Fin 2) K (Fin 2))) =
        (fun i (y : Fin 2 → Z i) => dist (y 0) (y 1)) from
      funext fun i => funext (H i).wire]
    exact blowupPriceFamily_wire u scale point hdist x
  · intro I _ x a b
    apply le_of_tendsto_of_tendsto (hdist (x a) (x b)) ((spec _).1 x)
    exact Eventually.of_forall fun i => div_le_div_of_nonneg_right
      ((H i).dist_le_diagonal (point i ∘ x) a b) (hs i).le
  · intro I _ _ x
    let R := {T : Raw.{0} I K // T.coeff ≠ 0}
    obtain ⟨ψ, hψ⟩ := blowupPriceFamily_spectral (fun a b : TensorClass.{0} I K => a ≤ b) exists_le_natCast
      u scale point hdist (fun T : R => ofRaw T.val)
      (fun T => ofRaw_one_le_of_nonzero T.val T.prop)
      (fun i => (H i).price (Raw.diagonal I K (Fin 2))) (fun (T : R) i => (H i).price T.val)
      (fun i x hx => by
        obtain ⟨φ, hφ⟩ := (H i).normalized ⟨x, hx⟩
        exact ⟨φ, fun T => hφ T.val T.prop⟩)
      x x.injective ((spec _).1 x) (fun T => (spec T.val).1 x)
    exact ⟨ψ, fun T hT => hψ ⟨T, hT⟩⟩

/-- Spectral placement prices on a space whose distances are ultralimits of
rescaled distances in a spectral space. -/
def blowup (H : SpectralPlacementPrices K X)
    (u : Ultrafilter L) (scale : L → ℝ) (hs : ∀ i, 0 < scale i)
    (point : L → Y → X) (y₀ : Y)
    (hdist : ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i)
      (u : Filter L) (𝓝 (dist p q))) :
    SpectralPlacementPrices K Y :=
  blowupFamily (fun _ => H) u scale hs point y₀ hdist

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_TangentPlane
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneously homogeneous spectral prices on a Euclidean plane

All tensors, basis dimensions and site configurations use one blowup based
at the origin, with scale `1/(n+1)`. Convexity in the placements identifies
each of these ultralimits with an ordinary one-sided directional derivative.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open Filter Set
open scoped Topology

noncomputable section

variable {K E : Type*} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distances are rescaled by `n+1` in the blowup at the origin. -/
def tangentPlaneScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem tangentPlaneScale_pos (n : ℕ) : 0 < tangentPlaneScale n := by
  unfold tangentPlaneScale
  positivity

theorem rescaled_dist_tendsto (p q : E) :
    Tendsto (fun n : ℕ ↦ dist (tangentPlaneScale n • p) (tangentPlaneScale n • q) /
      tangentPlaneScale n) (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (dist p q)) := by
  apply tendsto_const_nhds.congr
  intro n
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (tangentPlaneScale_pos n)]
  field_simp [(tangentPlaneScale_pos n).ne']

/-- Spectral placement on the same normed space, obtained by blowing up the
original price assignment at the origin along a single ultrafilter. -/
def tangentPlane (P : SpectralPlacementPrices K E) : SpectralPlacementPrices K E :=
  P.blowup (Ultrafilter.of atTop) tangentPlaneScale tangentPlaneScale_pos
    (fun n p ↦ tangentPlaneScale n • p) 0 rescaled_dist_tendsto

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_BookFlat
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distances to the base of the Euclidean tangent hull

If an apex has the distances of a Euclidean model point to an entire flat in
a CAT(0) space, the same is true along every ruling from the apex to the flat.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

/-- The squared distance to a point along an affine segment in a real inner product space. -/
theorem euclidean_dist_lineMap_sq (a v w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (AffineMap.lineMap a v t) w ^ 2 =
      (1 - t) * dist a w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist a v ^ 2 := by
  simp only [dist_eq_norm, AffineMap.lineMap_apply_module]
  rw [show (1 - t) • a + t • v - w = (1 - t) • (a - w) + t • (v - w) by module,
    show a - v = (a - w) - (v - w) by abel, norm_add_sq_real, norm_sub_sq_real (a - w),
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
  ring

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_BlockDiagRank
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ranks of matrices with two independent blocks -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- d13f23b's `Submodule.prodEquiv` (absent from our Mathlib). -/
def prodEquivQ556 {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (p : Submodule R M) (q : Submodule R N) :
    p.prod q ≃ₗ[R] p × q where
  toFun x := (⟨x.1.1, (Submodule.mem_prod.mp x.2).1⟩, ⟨x.1.2, (Submodule.mem_prod.mp x.2).2⟩)
  invFun y := ⟨(y.1.1, y.2.1), Submodule.mem_prod.mpr ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rank of a rectangular block diagonal matrix is the sum of its block ranks. -/
theorem rank_fromBlocks_diagonal {F I J I' J' : Type*} [Field F] [Fintype J] [Fintype J']
    (A : Matrix I J F) (B : Matrix I' J' F) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow I I' F F
  let d := LinearEquiv.sumArrowLequivProdArrow J J' F F
  have h : (Matrix.fromBlocks A 0 0 B).mulVecLin =
      e.symm.toLinearMap ∘ₗ (A.mulVecLin.prodMap B.mulVecLin) ∘ₗ d.toLinearMap := by
    apply LinearMap.ext
    intro x
    ext (i | i) <;> simp [Matrix.fromBlocks_mulVec, e, d] <;> rfl
  rw [Matrix.rank, h, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearEquiv.finrank_map_eq, LinearMap.range_prodMap,
    (prodEquivQ556 _ _).finrank_eq, Module.finrank_prod]
  rfl

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteFlattening
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix flattenings of finite-party coefficient tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped BigOperators Classical

namespace Crossing

variable {I : Type*} (s : I → Prop) [DecidablePred s]

/-- Separate the indices across the two sides of a cut. -/
abbrev cutEquiv (B : I → Type*) := Equiv.piEquivPiSubtypeProd s B

theorem cut_symm_left {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // s i}) :
      (cutEquiv s D).symm (u,v) i = u i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
theorem cut_symm_right {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // ¬ s i}) :
      (cutEquiv s D).symm (u,v) i = v i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

/-- Flattening places the indices from the first side of the cut in the rows
and those from the other side in the columns. -/
def cutMatrix {K : Type*} {B : I → Type*} (T : (∀ i, B i) → K) :
    Matrix (∀ i : {i // s i}, B i) (∀ i : {i // ¬ s i}, B i) K :=
  fun r c ↦ T ((cutEquiv s B).symm (r, c))

variable {K : Type*} [Field K] [Fintype I] {A B : I → Type*}
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [∀ i, Fintype (B i)] in
/-- Local linear maps multiply the flattened matrix on its left and right.
Both multipliers are products of the local entries on their respective sides. -/
theorem cutMatrix_factor_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) :
    ∃ P Q, cutMatrix s X = P * cutMatrix s Y * Q := by
  classical
  obtain ⟨M, hm⟩ := h
  let P : Matrix (∀ i : {i // s i}, B i) (∀ i : {i // s i}, A i) K :=
    fun r a ↦ ∏ i : {i // s i}, M i.val (r i) (a i)
  let Q : Matrix (∀ i : {i // ¬ s i}, A i) (∀ i : {i // ¬ s i}, B i) K :=
    fun a c ↦ ∏ i : {i // ¬ s i}, M i.val (c i) (a i)
  refine ⟨P, Q, ?_⟩
  ext r c
  rw [cutMatrix, hm, ← Equiv.sum_comp (cutEquiv s A).symm, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype s]
  simp only [cut_symm_left, cut_symm_right, P, Q, cutMatrix]
  ring
/-- Matrix rank across any cut decreases under tensor restriction. -/
theorem cutMatrix_rank_le_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) : (cutMatrix s X).rank ≤ (cutMatrix s Y).rank := by
  obtain ⟨P, Q, e⟩ := cutMatrix_factor_of_restriction s X Y h
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteFlatteningOperations
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Additivity of bipartite flattening rank

Rows and columns of a tensor direct sum have tags at each site. Across a proper
cut the two homogeneous tags on each side select a block diagonal submatrix.
All remaining rows and columns vanish.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

noncomputable section

section

/-- Deleting all-zero rows and columns preserves the rank. -/
theorem rank_eq_rank_on_support {K R C R' C' : Type*} [Field K]
    [Fintype R'] [Fintype C'] [Fintype C] (M : Matrix R C K)
    (r : R' ↪ R) (c : C' ↪ C)
    (hr : ∀ x ∉ Set.range r, ∀ y, M x y = 0)
    (hc : ∀ y ∉ Set.range c, ∀ x, M x y = 0) :
    M.rank = (M.submatrix r c).rank := by
  classical
  let P : Matrix R R' K := fun i a => if i = r a then 1 else 0
  let Q : Matrix C' C K := fun b j => if c b = j then 1 else 0
  have left (x : R) (b : C') : (P * M.submatrix r c) x b = M x (c b) := by
    rw [Matrix.mul_apply]
    by_cases hx : x ∈ Set.range r
    · obtain ⟨a, rfl⟩ := hx
      simp [P, Matrix.submatrix, r.injective.eq_iff, ite_mul]
    · have h (a : R') : x ≠ r a := fun e => hx ⟨a, e.symm⟩
      simp [P, h, hr _ hx]
  have eq : M = P * M.submatrix r c * Q := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [left]
    by_cases hy : y ∈ Set.range c
    · obtain ⟨b, rfl⟩ := hy
      simp [Q, c.injective.eq_iff, mul_ite]
    · have h (b : C') : c b ≠ y := fun e => hy ⟨b, e⟩
      simp [Q, h, hc _ hy]
  exact le_antisymm (calc
    M.rank = (P * M.submatrix r c * Q).rank := congrArg Matrix.rank eq
    _ ≤ (P * M.submatrix r c).rank := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_mul_le_right _ _) (Matrix.rank_submatrix_le M r c)

namespace SiteTensor

/-- Include the two homogeneous tag assignments in all assignments on one side. -/
def homogeneousTags {J : Type*} [Nonempty J] (A B : J → Type*) :
    ((∀ j, A j) ⊕ (∀ j, B j)) ↪ (∀ j, A j ⊕ B j) where
  toFun := Sum.elim (fun a j => Sum.inl (a j)) (fun b j => Sum.inr (b j))
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (funext fun j => Sum.inl.inj (congrFun h j))
    · cases congrFun h (Classical.arbitrary J)
    · cases congrFun h (Classical.arbitrary J)
    · exact congrArg Sum.inr (funext fun j => Sum.inr.inj (congrFun h j))

@[simp] theorem homogeneousTags_inl {J : Type*} [Nonempty J] (A B : J → Type*)
    (a : ∀ j, A j) (j : J) : homogeneousTags A B (Sum.inl a) j = Sum.inl (a j) := rfl

@[simp] theorem homogeneousTags_inr {J : Type*} [Nonempty J] (A B : J → Type*)
    (b : ∀ j, B j) (j : J) : homogeneousTags A B (Sum.inr b) j = Sum.inr (b j) := rfl

variable {I K : Type*} {A B : I → Type*}
variable (s : I → Prop) [DecidablePred s] [Fintype I] [Field K]
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

open Crossing

/-- Across a cut with sites on each side the two summands give independent
diagonal blocks. -/
theorem cutMatrix_rank_sumCoeff [Nonempty {i // s i}] [Nonempty {i // ¬ s i}]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    (cutMatrix s (sumCoeff T U)).rank = (cutMatrix s T).rank + (cutMatrix s U).rank := by
  classical
  let : Nonempty I := ⟨(Classical.arbitrary {i // s i}).val⟩
  let r := homogeneousTags (fun i : {i // s i} => A i) (fun i => B i)
  let c := homogeneousTags (fun i : {i // ¬ s i} => A i) (fun i => B i)
  let M := cutMatrix s (sumCoeff T U)
  have support (x y) (h : x ∉ Set.range r ∨ y ∉ Set.range c) : M x y = 0 := by
    apply sumCoeff_mixed
    · intro a he
      have e := (cutEquiv s (fun i => A i ⊕ B i)).apply_symm_apply (x,y)
      rw [← he] at e
      exact h.elim (fun hx => hx ⟨Sum.inl (fun i => a i), congrArg Prod.fst e⟩)
        (fun hy => hy ⟨Sum.inl (fun i => a i), congrArg Prod.snd e⟩)
    · intro b he
      have e := (cutEquiv s (fun i => A i ⊕ B i)).apply_symm_apply (x,y)
      rw [← he] at e
      exact h.elim (fun hx => hx ⟨Sum.inr (fun i => b i), congrArg Prod.fst e⟩)
        (fun hy => hy ⟨Sum.inr (fun i => b i), congrArg Prod.snd e⟩)
  have block : M.submatrix r c = Matrix.fromBlocks (cutMatrix s T) 0 0 (cutMatrix s U) := by
    ext x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change sumCoeff T U _ = T _
        convert sumCoeff_inl T U ((cutEquiv s A).symm (x,y)) using 1
        all_goals try with_reducible_and_instances rfl
        congr 1
        funext i
        by_cases hi : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
          r, c, hi]
      | inr y =>
        apply sumCoeff_mixed
        · intro a he
          have h := congrFun he (Classical.arbitrary {i // ¬ s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // ¬ s i}).property] at h
        · intro b he
          have h := congrFun he (Classical.arbitrary {i // s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // s i}).property] at h
    | inr x =>
      cases y with
      | inl y =>
        apply sumCoeff_mixed
        · intro a he
          have h := congrFun he (Classical.arbitrary {i // s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // s i}).property] at h
        · intro b he
          have h := congrFun he (Classical.arbitrary {i // ¬ s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // ¬ s i}).property] at h
      | inr y =>
        change sumCoeff T U _ = U _
        convert sumCoeff_inr T U ((cutEquiv s B).symm (x,y)) using 1
        all_goals try with_reducible_and_instances rfl
        congr 1
        funext i
        by_cases hi : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
          r, c, hi]
  change M.rank = _
  rw [rank_eq_rank_on_support M r c (fun x hx y => support x y (Or.inl hx))
    (fun y hy x => support x y (Or.inr hy)), block, rank_fromBlocks_diagonal]

namespace Raw

universe v

/-- The zero tensor gives the zero matrix across every cut. -/
theorem cutMatrix_rank_zero (F : Type*) [Field F] :
    (cutMatrix s (zero.{v} I F).coeff).rank = 0 :=
  Matrix.rank_zero

/-- Each side of the scalar unit has just one coordinate tuple. -/
theorem cutMatrix_rank_one (F : Type*) [Field F] :
    (cutMatrix s (one.{v} I F).coeff).rank = 1 := by
  classical
  let r : ({i // s i} → PUnit.{v+1}) ≃ Unit := Equiv.ofUnique _ _
  let c : ({i // ¬s i} → PUnit.{v+1}) ≃ Unit := Equiv.ofUnique _ _
  have eq : cutMatrix s (one.{v} I F).coeff = (1 : Matrix Unit Unit F).submatrix r c := by
    ext x y
    change 1 = (1 : Matrix Unit Unit F) (r x) (c y)
    simp
  rw [eq]
  exact (Matrix.rank_submatrix (1 : Matrix Unit Unit F) r c).trans
    ((Matrix.rank_one (R := F)).trans Fintype.card_unit)

end Raw

end SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_SiteFlatteningProduct
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplicativity of matrix rank across a cut of tensor sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical Kronecker
noncomputable section

namespace SiteTensor

open Crossing

variable {I K : Type*} (s : I → Prop) [DecidablePred s]
  {A B : I → Type*}

/-- Flattening a sitewise tensor product pairs the row coordinates of its two
factors, and likewise pairs their column coordinates. -/
theorem cutMatrix_product [Mul K] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    cutMatrix s (fun z : ∀ i, A i × B i ↦ T (fun i ↦ (z i).1) * U (fun i ↦ (z i).2)) =
      ((cutMatrix s T) ⊗ₖ (cutMatrix s U)).submatrix
        (Equiv.arrowProdEquivProdArrow {i // s i} (fun i ↦ A i.val) (fun i ↦ B i.val))
        (Equiv.arrowProdEquivProdArrow {i // ¬s i} (fun i ↦ A i.val) (fun i ↦ B i.val)) := by
  ext r c
  change T _ * U _ = T _ * U _
  apply congrArg₂ (· * ·)
  · apply congrArg T
    funext i
    by_cases h : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, h,
      Equiv.arrowProdEquivProdArrow]
  · apply congrArg U
    funext i
    by_cases h : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, h,
      Equiv.arrowProdEquivProdArrow]

/-- The flattening rank across any fixed cut is multiplicative under sitewise
tensor product. -/
theorem cutMatrix_rank_product [Field K] [Fintype I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    (cutMatrix s (fun z : ∀ i, A i × B i ↦ T (fun i ↦ (z i).1) * U (fun i ↦ (z i).2))).rank =
      (cutMatrix s T).rank * (cutMatrix s U).rank := by
  rw [cutMatrix_product, Matrix.rank_submatrix, rank_kronecker]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_CutSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral points from proper bipartitions of the sites

The flattening rank depends only on the mutual-restriction class. Each proper
bipartition gives a normalized spectral point over any field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal Classical

noncomputable section

namespace SiteTensor

universe v u w

open Crossing

variable {I : Type u} (s : I → Prop) [DecidablePred s] [Fintype I] (K : Type w) [Field K]

/-- The matrix rank across the cut of a tensor class. -/
def cutRank : TensorClass.{v} I K → ℕ :=
  Quotient.lift (fun X : Raw.{v} I K => (cutMatrix s X.coeff).rank) fun X Y h =>
    le_antisymm (cutMatrix_rank_le_of_restriction s X.coeff Y.coeff h.1)
      (cutMatrix_rank_le_of_restriction s Y.coeff X.coeff h.2)

@[simp] theorem cutRank_ofRaw (X : Raw.{v} I K) :
    cutRank s K (ofRaw X) = (cutMatrix s X.coeff).rank := rfl

/-- Across every cut restriction induces a matrix rank comparison. -/
theorem monotone_cutRank : Monotone (cutRank.{v} s K) := by
  intro x y
  refine Quotient.inductionOn₂ x y fun X Y h => ?_
  exact cutMatrix_rank_le_of_restriction s X.coeff Y.coeff h

variable [Nonempty I] [Nonempty {i // s i}] [Nonempty {i // ¬ s i}]

/-- The normalized spectral point associated to a proper cut. -/
def cutSpectrum : normalizedSpectrum (fun x y : TensorClass.{v} I K => x ≤ y) := by
  refine ⟨fun x => (cutRank s K x : ℝ≥0), ?_, ?_, ?_, ?_, ?_⟩
  · change ((cutMatrix s (Raw.zero.{v} I K).coeff).rank : ℝ≥0) = 0
    rw [Raw.cutMatrix_rank_zero, Nat.cast_zero]
  · change ((cutMatrix s (Raw.one.{v} I K).coeff).rank : ℝ≥0) = 1
    rw [Raw.cutMatrix_rank_one, Nat.cast_one]
  · intro x y
    refine Quotient.inductionOn₂ x y fun X Y => ?_
    change ((cutMatrix s (sumCoeff X.coeff Y.coeff)).rank : ℝ≥0) =
      ((cutMatrix s X.coeff).rank : ℝ≥0) + (cutMatrix s Y.coeff).rank
    exact_mod_cast cutMatrix_rank_sumCoeff s X.coeff Y.coeff
  · intro x y
    refine Quotient.inductionOn₂ x y fun X Y => ?_
    change ((cutMatrix s (X.mul Y).coeff).rank : ℝ≥0) =
      ((cutMatrix s X.coeff).rank : ℝ≥0) * (cutMatrix s Y.coeff).rank
    exact_mod_cast cutMatrix_rank_product s X.coeff Y.coeff
  · exact fun x y h => Nat.cast_le.mpr ((monotone_cutRank s K) h)

@[simp] theorem cutSpectrum_ofRaw (X : Raw.{v} I K) :
    (cutSpectrum s K).val (ofRaw X) = ((cutMatrix s X.coeff).rank : ℝ≥0) := rfl

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GeodesicExtensionTower
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Iterating finite midpoint extensions of spectral spaces

Starting from one-point extensions preserving all old prices, insert
midpoints for every pair of sites in a finite configuration. Iterating
these finite enlargements gives a countable system of spectral spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open SiteTensor

variable {K : Type*} [Field K]

/-- Finite metric realizations of spectral prices over the fixed field. -/
structure FinitePriceSpace (K : Type*) [Field K] where
  carrier : Type
  metric : MetricSpace carrier
  finite : Finite carrier
  prices : @SpectralPlacementPrices K _ carrier metric.toPseudoMetricSpace

attribute [instance] FinitePriceSpace.metric FinitePriceSpace.finite

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_OldSiteEmbedding
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adjoining an unoccupied tensor site

The new leg has a single basis vector, so adjoining it preserves old
restrictions, products and nonvanishing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor

universe v u w
variable {I : Type u} {K : Type w}

namespace Raw

/-- Extend a tensor on the old sites by the one-dimensional new leg. -/
def embedOld (X : Raw.{v} I K) : Raw.{v} (Option I) K where
  Leg := fun j => j.elim PUnit X.Leg
  finiteLeg := fun j => by cases j <;> dsimp <;> infer_instance
  coeff := fun x => X.coeff fun i => x (some i)

/-- The enlarged coordinates are in bijection with the original ones. -/
def embedOldCoords (X : Raw.{v} I K) :
    (∀ j, X.embedOld.Leg j) ≃ (∀ i, X.Leg i) where
  toFun x i := x (some i)
  invFun x j := match j with
    | none => PUnit.unit
    | some i => x i
  left_inv x := by funext j; cases j <;> rfl
  right_inv x := rfl

@[simp] theorem embedOld_coeff_ne_zero_iff [Zero K] (X : Raw.{v} I K) :
    X.embedOld.coeff ≠ 0 ↔ X.coeff ≠ 0 := by
  constructor
  · intro h he
    exact h (funext fun x => congrFun he (X.embedOldCoords x))
  · intro h he
    exact h (funext fun x => congrFun he (X.embedOldCoords.symm x))

variable [Fintype I] [CommSemiring K]

/-- Extend each old local map by the identity on the new scalar leg. -/
theorem embedOld_restricts {X Y : Raw.{v} I K} (h : X.Restricts Y) :
    X.embedOld.Restricts Y.embedOld := by
  let : DecidableEq (Option I) := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨M, hM⟩ := h
  let N : ∀ j, X.embedOld.Leg j → Y.embedOld.Leg j → K
    | none => fun _ _ => 1
    | some i => M i
  refine ⟨N, fun x => ?_⟩
  change X.coeff (fun i => x (some i)) = _
  refine (hM (X.embedOldCoords x)).trans ?_
  apply Fintype.sum_equiv Y.embedOldCoords.symm
  intro y
  rw [Fintype.prod_option]
  simp [embedOld, embedOldCoords, N]
  rfl

theorem embedOld_one_equivalent :
    (one I K).embedOld.Equivalent (one (Option I) K : Raw.{v} _ _) := by
  refine reindex_equivalent (fun j => ?_) (fun _ => rfl)
  cases j <;> exact Equiv.refl _

theorem embedOld_mul_equivalent (X Y : Raw.{v} I K) :
    (X.mul Y).embedOld.Equivalent (X.embedOld.mul Y.embedOld) := by
  let e : ∀ j, (X.mul Y).embedOld.Leg j ≃ (X.embedOld.mul Y.embedOld).Leg j
    | none => (Equiv.punitProd PUnit).symm
    | some i => Equiv.refl _
  exact reindex_equivalent e fun _ => rfl

end Raw

variable [Fintype I] [CommSemiring K]

/-- The old restriction class on the enlarged site set. -/
def embedOldClass : TensorClass.{v} I K → TensorClass.{v} (Option I) K :=
  Quotient.map Raw.embedOld fun _ _ h => ⟨Raw.embedOld_restricts h.1, Raw.embedOld_restricts h.2⟩

@[simp] theorem embedOldClass_ofRaw (X : Raw.{v} I K) :
    embedOldClass (ofRaw X) = ofRaw X.embedOld := rfl

@[simp] theorem embedOldClass_one [Nonempty I] :
    embedOldClass (1 : TensorClass.{v} I K) = 1 :=
  ofRaw_eq_iff.mpr Raw.embedOld_one_equivalent

@[simp] theorem embedOldClass_mul [Nonempty I] (X Y : TensorClass.{v} I K) :
    embedOldClass (X * Y) = embedOldClass X * embedOldClass Y :=
  Quotient.inductionOn₂ X Y fun x y => ofRaw_eq_iff.mpr (Raw.embedOld_mul_equivalent x y)

section Field

variable {I : Type u} {K : Type w} [Fintype I] [Nonempty I] [Field K]

omit [Nonempty I] in
theorem embedOldClass_ne_zero_iff (X : TensorClass.{v} I K) :
    embedOldClass X ≠ 0 ↔ X ≠ 0 := by
  induction X using Quotient.inductionOn with | _ X =>
    change ofRaw X.embedOld ≠ 0 ↔ ofRaw X ≠ 0
    simp only [ne_eq, ofRaw_eq_zero_iff]
    exact X.embedOld_coeff_ne_zero_iff

/-- Adjoining the new scalar leg gives an additive homomorphism in log-product notation. -/
def embedOldProduct : NonzeroProduct.{v} I K →+ NonzeroProduct.{v} (Option I) K where
  toFun x := Additive.ofMul ⟨embedOldClass (classOfProduct x),
    (embedOldClass_ne_zero_iff _).2 x.toMul.property⟩
  map_zero' := Subtype.ext embedOldClass_one
  map_add' _ _ := Subtype.ext (embedOldClass_mul _ _)

@[simp] theorem classOfProduct_embedOldProduct (x : NonzeroProduct.{v} I K) :
    classOfProduct (embedOldProduct x) = embedOldClass (classOfProduct x) := rfl

end Field

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_IntervalPlacement
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wire generators for inserting an interval point -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The binary wire from the new party to an old site. -/
def intervalWire (K : Type*) [Field K] (a : I) : NonzeroProduct.{0} (Option I) K := by
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have hn : W.coeff ≠ 0 := by
    intro he
    have h : W.coeff (fun _ => (0 : Fin 2)) = (0 : K) := congrFun he (fun _ => (0 : Fin 2))
    simp [W, Raw.diagonal, funext_iff] at h
  let X := W.group ![none, some a]
  exact Additive.ofMul ⟨ofRaw X, fun h ↦ (W.group_ne_zero_iff _).mpr hn ((ofRaw_eq_zero_iff X).mp h)⟩

@[simp] theorem classOfProduct_intervalWire (a : I) :
    classOfProduct (intervalWire K a) =
      ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none, some a]) := rfl

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.HyperbolicGroups_MetricHexagon
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section


noncomputable section


noncomputable section

noncomputable section


noncomputable section
open scoped BigOperators ENNReal
namespace HyperbolicObstruction
namespace MetricScale
universe u
@[ext] structure Space (r : ℝ) (hr : 0 < r) (X : Type u) where
  val : X

variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]

instance instMetricSpaceSpace : MetricSpace (Space r hr X) where
  dist x y := r * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left
      (dist_triangle x.val y.val z.val) hr.le
  eq_of_dist_eq_zero {x y} h := by
    apply Space.ext
    exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr.ne')

end MetricScale


end HyperbolicObstruction
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ556.HyperbolicGroups_MetricProduct
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open scoped BigOperators ENNReal

noncomputable section


noncomputable section
open Filter Topology
namespace HyperbolicObstruction
namespace MetricLimit
universe u
variable (U : Ultrafilter ℕ) (X : ℕ → Type u) [∀ n, MetricSpace (X n)] (o : ∀ n, X n)

/-- Uniformly bounded pointed sections of the actual varying action spaces. -/
@[ext] structure Bounded (U : Ultrafilter ℕ) (X : ℕ → Type u)
    [∀ n, MetricSpace (X n)] (o : ∀ n, X n) where
  val : ∀ n, X n
  bound : ∃ R : ℝ, ∀ n, dist (o n) (val n) ≤ R

end MetricLimit
end HyperbolicObstruction

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_PrivateProducts
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Private products in the proof of doubling

We keep a coefficient tensor in its actual private format. Multiplication
pairs the local indices on its occupied side and leaves one-dimensional
slots everywhere else. This identifies the private classes with additive
submonoids of the nonzero tensor products on all sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open Foundation
open scoped Classical BigOperators

variable (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O]

/-- A nonzero coefficient tensor occupying the center and one list of sites. -/
structure PrivateData where
  Center : Type
  Leg : B → Type
  finiteCenter : Fintype Center
  finiteLeg : ∀ b, Fintype (Leg b)
  coeff : Center → (∀ b, Leg b) → K
  coeff_ne : coeff ≠ 0

attribute [instance] PrivateData.finiteCenter PrivateData.finiteLeg

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GridPriceRealization
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing the selected grid prices as metric spaces

Every selected grid price is realized on a finite metric spectral space over
the same field. A CAT(0) extension preserving all its prices then gives the
spaces and the two grids in the book construction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open HyperbolicObstruction
section
open SiteTensor

variable {F : Type*} [Field F]

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- d13f23b provides `Nontrivial (α ⊕ β)`; our Mathlib does not. -/
instance instNontrivialSumQ556_p0 {α β : Type*} [Nonempty α] [Nonempty β] :
    Nontrivial (α ⊕ β) :=
  ⟨⟨Sum.inl (Classical.arbitrary α), Sum.inr (Classical.arbitrary β), Sum.inl_ne_inr⟩⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.SpectralBooks_GridCubeExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The geometric hypotheses for opening two cubes

A finite midpoint extension suffices for the complete geodesic enlargement.
When all complete geodesic spectral spaces are CAT(0), this gives the two
charts, and joint convexity gives the flat-law hypothesis of the construction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction
section

/-- Real inner product spaces satisfy the squared-distance CAT(0) comparison with equality. -/
theorem innerProductSpace_catZero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : CATZero E := by
  intro a b
  refine ⟨AffineMap.lineMap a b, ⟨by simp, by simp, fun s _ t _ ↦ ?_⟩, fun z t ht ↦ ?_⟩
  · rw [dist_lineMap_lineMap, Real.dist_eq]
  · rw [dist_comm z, euclidean_dist_lineMap_sq a b z ht, dist_comm a z, dist_comm b z]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556.FiniteFourier_BatchedTheorem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Theorem 1.1 of *Batched Fourier transforms and the geometry of linear networks*

For large orders, delay dilation turns a joint border point into a repeated
list of inputs and outputs with one global rank budget and one global support
budget. The spectral plane over the algebraic closure rules out this list
when the state count is too small. A two-minor argument covers the remaining
orders. The cutoff is fixed before choosing the field, order or batch size.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u v

/-- Lower estimate in the joint geometric border. The budgets apply to the entire
`Jn`-by-`Jn` array. Entries in off-diagonal blocks count in the same support budget. -/
def RobustBatchFourierLower : Prop :=
  ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
    ∀ {J n : ℕ} (K : Type v) [Field K] (B : Fin J → FourierBlock.{u,v} K n),
      1 ≤ J → 2 ≤ n → ∀ S : ℕ,
      let h : ℝ := J * (n : ℝ)
      let l := Real.sqrt (Real.logb 2 n)
      JointErrorBorderAtMost (batchMatrix B) S (β * h) (η * h * (2 : ℝ) ^ (l / 8)) →
      c * h * l ≤ S

end FiniteFourier
end LinearAlgebra
end OAI
end


