-- Prove2me | Definitions.hex_dc.hex_e2.Def_OAIQ682EF001
-- name    : OAIQ682EF001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T19:55:02.094349+00:00
-- url     : https://prove2.me/theorems/dce25c2b-d419-58dc-b18f-02f870c53fb5
-- title:
--   Definitions bundle OAIQ682EF001 of the split of OpenAI, An exponential bound for sunflowers (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane_q682`, carved from OpenAI's openai/math development (OpenAI, *An exponential bound for sunflowers (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 480 declarations of OpenAI's Lean: 256 definitions, 16 inductive types or structures, 7 instances and 201 theorems. The definitions and types are `OAI.Computability.BorderVNP.SignedCNF.Inputs`, `OAI.Computability.BorderVNP.SignedCNF.Path`, `OAI.LinearAlgebra.SpectralBooks.ComponentState`, `OAI.LinearAlgebra.SpectralBooks.CornerReplacement.site`, `OAI.LinearAlgebra.SpectralBooks.Crossing.splitTags`, `OAI.LinearAlgebra.SpectralBooks.Fermion.countCoefficient`, `OAI.LinearAlgebra.SpectralBooks.Fermion.scaledCutoff`, `OAI.LinearAlgebra.SpectralBooks.Fermion.scaledShift`, `OAI.LinearAlgebra.SpectralBooks.HasExpansion`, `OAI.LinearAlgebra.SpectralBooks.InProductSpan`, `OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.edgeTerm`, `OAI.LinearAlgebra.SpectralBooks.InputPoly`, `OAI.LinearAlgebra.SpectralBooks.K`, `OAI.LinearAlgebra.SpectralBooks.MidpointTower.tailU`, `OAI.LinearAlgebra.SpectralBooks.PlanarFace.classEquivMinima`, `OAI.LinearAlgebra.SpectralBooks.PlanarFace.faceCount`, `OAI.LinearAlgebra.SpectralBooks.PlanarFace.forwardDistance`, `OAI.LinearAlgebra.SpectralBooks.PlanarFace.leastPort`, `OAI.LinearAlgebra.SpectralBooks.PlanarFace.minima`, `OAI.LinearAlgebra.SpectralBooks.PlanarFace.orbit`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.AgreeOnBall`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.BalancedSeparators`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.ComponentPieces`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.label`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.value`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.EdgeClosed`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.HasFormula`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.Poly`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PreorderNames`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.RecordsValid`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.SubtreeTotals`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TreeNameRecord`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TriTable`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.Triangulation`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.Triangulation.HasEdge`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.Triangulation.Interior`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.Triangulation.edges`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.Triangulation.eval`, `OAI.LinearAlgebra.SpectralBooks.PlanarPatch.Triangulation.polygonSplit` and 232 more.
--
--   **Sources.** They come from these modules of lean/OAI/LinearAlgebra, in whole or in part: BorderVNP_TransferIntegerCNF, MatrixMultiplication_Arithmetic_NaiveAlgorithm, MatrixMultiplication_Arithmetic_Programs, MatrixMultiplication_Arithmetic_RecursiveBlockPrograms, MatrixMultiplication_AuxiliarySeparation_Convex_FixedPoint, MatrixMultiplication_AuxiliarySeparation_Convex_RationalCone, MatrixMultiplication_AuxiliarySeparation_Spectrum_Coordinates, MatrixMultiplication_AuxiliarySeparation_Spectrum_MultiplicativeStates, MatrixMultiplication_AuxiliarySeparation_Spectrum_NormalizedStates, MatrixMultiplication_AuxiliarySeparation_Spectrum_StateObstruction, MatrixMultiplication_Rectangular_Growth, MatrixMultiplication_Tensor_ComplexTensor, Perceptron_Model, Perceptron_Pressure_FiniteTerminal, Perceptron_Sphere_GaussianPolar, Perceptron_Variational_HeatLogBCF, Perceptron_Variational_NormSquareBand, Perceptron_Variational_Trial, SpectralBooks_ArithmeticExponent, SpectralBooks_BalancedWords, SpectralBooks_BasisSumClass, SpectralBooks_BookDilation, SpectralBooks_BookDilationPrices, SpectralBooks_BookFiber, SpectralBooks_BookGroupSupport, SpectralBooks_BookSlabs, SpectralBooks_BorderBaseChange, SpectralBooks_BoundedPatchReplacementTerm, SpectralBooks_Circuit, SpectralBooks_ClassComparison, SpectralBooks_Comparison, SpectralBooks_ComparisonPreorder, SpectralBooks_CompleteMapLabelsPartition, SpectralBooks_ContractSum, SpectralBooks_Crossing, SpectralBooks_CrossingWireClass, SpectralBooks_CutSpectrum, SpectralBooks_DiagonalProduct, SpectralBooks_DiagonalRestriction, SpectralBooks_DualNorming, SpectralBooks_EnergyPartition, SpectralBooks_EnergyStates, SpectralBooks_Fermion_FermionScales, SpectralBooks_FiniteMetricModel, SpectralBooks_FinitePlacementDiameter, SpectralBooks_GeometricRestriction, SpectralBooks_GridRecurrence, SpectralBooks_GroupedPower, SpectralBooks_HomogeneousCircuit, SpectralBooks_Increment, SpectralBooks_IncrementDegeneration, SpectralBooks_IncrementEmbedding, SpectralBooks_IncrementFormat, SpectralBooks_IncrementLimit, SpectralBooks_IncrementMasks, SpectralBooks_IndependentSetGraph_IndependentSetIncidence, SpectralBooks_Interpolation, SpectralBooks_InterpolationSupport, SpectralBooks_IntersectingSubmodularity, SpectralBooks_MarkedRelocation, SpectralBooks_MaskDiagonal, SpectralBooks_MaskDiagonalPrice, SpectralBooks_MidpointTower_GeodesicExtensionUnion, SpectralBooks_MultinomialExpansion, SpectralBooks_ParseSpan, SpectralBooks_PlacedSpectralWires, SpectralBooks_PlacementDiagonal, SpectralBooks_PlanarBookConstruction, SpectralBooks_PlanarCertSize_PlanarCertificateSize, SpectralBooks_PlanarFace_PlanarFaceCertificate, SpectralBooks_PlanarPatch_PlanarCertificateCounts, SpectralBooks_PlanarPatch_PlanarNamingCertificates, SpectralBooks_PlanarPatch_PlanarPatchAveraging, SpectralBooks_PlanarPatch_PlanarPatchCertificates, SpectralBooks_PlanarPatch_PlanarPatchEntries, SpectralBooks_PlanarPatch_PlanarPatchFormula, SpectralBooks_PlanarPatch_PlanarPatchGluing, SpectralBooks_PlanarPatch_PlanarPatchLocality, SpectralBooks_PlanarPatch_PlanarPatchPartition, SpectralBooks_PlanarPatch_PlanarPatchPrune, SpectralBooks_PlanarPatch_PlanarPatchPruneAlgebra, SpectralBooks_PlanarPatch_PlanarPatchPruneCost, SpectralBooks_PlanarPatch_PlanarPatchPruneMap, SpectralBooks_PlanarPatch_PlanarPatchRounds, SpectralBooks_PlanarPatch_PlanarPatchTree, SpectralBooks_PlanarPatch_PlanarPatchTreeTables, SpectralBooks_PlanarPatch_PlanarPatchTriangleTable, SpectralBooks_PlanarPatch_PlanarPatchTriangulation, SpectralBooks_PlanarPatch_PlanarSeparatorCharge, SpectralBooks_PlanarPatch_PlanarTreeTotals, SpectralBooks_PlanarPatch_TrivalentContour, SpectralBooks_PlanarPatch_TrivalentNamedContour, SpectralBooks_PlanarPatch_TrivalentOpenContraction, SpectralBooks_PlanarPatch_TrivalentOpenShape, SpectralBooks_PlanarPatch_TrivalentPortTree, SpectralBooks_PlanarPatch_TrivalentRoleCoefficients, SpectralBooks_PlanarPatch_TrivalentVertexCycles, SpectralBooks_PlanarPreorderIntervals, SpectralBooks_PlanarSlotIntervals, SpectralBooks_PlanarSurgery_PlanarFirstReturn, SpectralBooks_PlanarSurgery_PlanarReturnEmbedding, SpectralBooks_PlanarSurgery_PlanarReturnWord, SpectralBooks_PlaneCompression, SpectralBooks_PolynomialOverhead, SpectralBooks_PortGraph_BoundedPatchReplacementClosure, SpectralBooks_PortGraph_BoundedPatchReplacementOrder, SpectralBooks_PortGraph_CompleteMapLabelsCore, SpectralBooks_PortGraph_CompleteMapLabelsDecode, SpectralBooks_PortGraph_CompleteMapLabelsFace, SpectralBooks_PortGraph_CompleteMapLabelsPatchObservation, SpectralBooks_PortGraph_CompleteMapLabelsViews, SpectralBooks_PortGraph_PatchRoleHeader, SpectralBooks_PortGraph_PlanarAssemblyIncidence, SpectralBooks_PortGraph_PlanarPatchRecordExtract, SpectralBooks_PortGraph_PlanarPortViews, SpectralBooks_PortGraph_PortWiringClass, SpectralBooks_PortGraph_RecordReplacementContour, SpectralBooks_PortGraph_RecordReplacementSmall, SpectralBooks_PortGraph_RecordReplacementTerm, SpectralBooks_PortGraph_ReplacementAssembly, SpectralBooks_PortGraph_ReplacementEncoder, SpectralBooks_PortGraph_ReplacementExtraction, SpectralBooks_PortGraph_ReplacementForwardTransport, SpectralBooks_PortGraph_ReplacementOldMap, SpectralBooks_PortGraph_ReplacementSmallIso, SpectralBooks_PortWiring, SpectralBooks_PowerRank, SpectralBooks_PowerSpan, SpectralBooks_PriceMetricQuotient, SpectralBooks_PriceOrdinary, SpectralBooks_PrivateProducts, SpectralBooks_ProfileSelectorCost, SpectralBooks_ProjectionGrowth, SpectralBooks_QuotientCircuit, SpectralBooks_Rank, SpectralBooks_RankLimit, SpectralBooks_RankProfileHistogram, SpectralBooks_RankProfiles, SpectralBooks_RationalDerivative, SpectralBooks_RestrictionProfiles, SpectralBooks_ScalarExtensionSpectrum, SpectralBooks_ScalarSpanDescent, SpectralBooks_Sector, SpectralBooks_ShiftedCrossing_ShortenFinite, SpectralBooks_Shorten, SpectralBooks_SiteRestrictionBridge, SpectralBooks_SiteTensor_ComparisonBound, SpectralBooks_SiteTensor_ExtensionGenerator, SpectralBooks_SiteTensor_ExtensionMatrix, SpectralBooks_SiteTensor_GridPrivateFormat, SpectralBooks_SiteTensor_IntervalGenerators, SpectralBooks_SiteTensor_Nodes, SpectralBooks_SiteTensor_Nonzero, SpectralBooks_SiteTensor_TreeWirePacket, SpectralBooks_SiteTransportChain, SpectralBooks_SiteWireClasses, SpectralBooks_SliceRestriction, SpectralBooks_SourceRestrictions, SpectralBooks_SpanValue, SpectralBooks_SpectralNormalization, SpectralBooks_SpectralPoint, SpectralBooks_SpectralSpace, SpectralBooks_StretchCollapse, SpectralBooks_TensorGroupCompose, SpectralBooks_TensorSemiring, SpectralBooks_TriangleAPDegeneration, SpectralBooks_TriangleAPDiagonal, SpectralBooks_TriangleAPFormat, SpectralBooks_TriangleWirePrice, SpectralBooks_TrivalentNumberedTurn, SpectralBooks_UniformDecorations_UniformDecorations, SpectralBooks_WidthSphere, SpectralBooks_ZariskiCurve, apply_cubical_sperner, cubical_sperner, cubical_sperner_prep.
--
--   **Imports.** It imports the published bundles `Def_OAIQ552S000` and `Def_OAIQ682SF000`.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ682EF002`.
-- source:
--   OpenAI, An exponential bound for sunflowers (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/LinearAlgebra at commit 3344da5

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Encoding
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sym.Card
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.EckmannHilton
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Init
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Monotone.Basic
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
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.TotallySplit
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.UnitInterval
import Std
import Definitions.hex_af.hex_00.Def_OAIQ552S000
import Definitions.hex_2f.hex_2e.Def_OAIQ682SF000

section
-- module Solutions.OAIQ682EF.BorderVNP_TransferIntegerCNF
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An integral weighted CNF for the signed universal polynomial

A satisfying payload contains the input, its complementary bits, a private path,
the two sign-verifier gate transcripts, and the negative-output tag. The input and
complement select one variable per position. The tag contributes the integer
minus one. All other positions have weight one. Each nonzero path has exactly one
such payload, so the same clauses and indices work after arbitrary base change.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace SignedCNF

open MvPolynomial
open scoped Classical

variable {n : ℕ}

abbrev Inputs (n : ℕ) := Fin n ⊕ Fin (n ^ 100)

abbrev Path (n : ℕ) := (Fin n → Bool) × (Fin (n ^ 100) → Bool)

end SignedCNF

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ682EF.MatrixMultiplication_Tensor_ComplexTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation

namespace Tensor

section Algebra

variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K]

def contract (T : Tensor K X Y Z) [Fintype X] [Fintype Y]
    (a : X → K) (b : Y → K) : Z → K :=
  fun z => ∑ x, ∑ y, T x y z * a x * b y

def power (T : Tensor K X Y Z) (n : ℕ) :
    Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z) :=
  fun x y z => ∏ i, T (x i) (y i) (z i)

end Algebra

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ682EF.MatrixMultiplication_Arithmetic_Programs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Division-free arithmetic programs over a field and their operation counts. -/

noncomputable section

namespace MatrixMultiplication.Arithmetic

inductive Expression (F Input : Type*) where
  | constant : F → Expression F Input
  | input : Input → Expression F Input
  | add : Expression F Input → Expression F Input → Expression F Input
  | sub : Expression F Input → Expression F Input → Expression F Input
  | mul : Expression F Input → Expression F Input → Expression F Input

namespace Expression

variable {F : Type*} [Field F] {Input : Type*}

def cost : Expression F Input → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add e f => e.cost + f.cost + 1
  | .sub e f => e.cost + f.cost + 1
  | .mul e f => e.cost + f.cost + 1

def eval (inputs : Input → F) : Expression F Input → F
  | .constant z => z
  | .input i => inputs i
  | .add e f => e.eval inputs + f.eval inputs
  | .sub e f => e.eval inputs - f.eval inputs
  | .mul e f => e.eval inputs * f.eval inputs

end Expression
end MatrixMultiplication.Arithmetic

namespace LinearAlgebra.SpectralBooks

open MatrixMultiplication.Arithmetic MvPolynomial

variable {F I : Type*} [Field F]

/-- The formal polynomial represented by an arithmetic expression. Kept with `Expression.cost`
so Lean compiles the two recursions with the same matcher as the ArithmeticHierarchy challenge. -/
def expressionPolynomial : Expression F I → MvPolynomial I F
  | .constant z => C z
  | .input i => X i
  | .add e f => expressionPolynomial e + expressionPolynomial f
  | .sub e f => expressionPolynomial e - expressionPolynomial f
  | .mul e f => expressionPolynomial e * expressionPolynomial f

end LinearAlgebra.SpectralBooks

end

end OAI
end

section
-- module Solutions.OAIQ682EF.MatrixMultiplication_Arithmetic_NaiveAlgorithm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Division-free arithmetic programs over a field and their operation counts. -/

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic

variable {F : Type*} [Field F]

namespace Expression

variable {Input : Type*}

def sumFin : {n : ℕ} → (Fin n → Expression F Input) → Expression F Input
  | 0, _ => .constant 0
  | n + 1, f => .add (f 0) (sumFin (fun i : Fin n => f i.succ))

end Expression

end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ682EF.MatrixMultiplication_Arithmetic_RecursiveBlockPrograms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Division-free arithmetic programs over a field and their operation counts. -/

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic.RecursiveBlock

open MatrixMultiplication.Foundation

variable {F : Type*} [Field F]

namespace LinearExpression

variable {Input : Type*}

def sumFin : (n : ℕ) → (Fin n → Expression F Input) → Expression F Input
  | 0, _ => .constant 0
  | n + 1, f => .add (f 0) (sumFin n (fun i => f i.succ))

def linear {Term : Type*} [Fintype Term] (a : Term → F) (wire : Term → Input) :
    Expression F Input :=
  sumFin (Fintype.card Term) (fun i =>
    .mul (.constant (a ((Fintype.equivFin Term).symm i)))
      (.input (wire ((Fintype.equivFin Term).symm i))))

end LinearExpression

section BlockIdentities

variable {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

def join {n m : ℕ} (i : Fin n) (j : Fin m) : Fin (n * m) := finProdFinEquiv (i, j)

def leftBlock (a : Fin r → Fin n₁ × Fin n₂ → F)
    (A : Matrix (Fin (n₁ * m₁)) (Fin (n₂ * m₂)) F) (q : Fin r) :
    Matrix (Fin m₁) (Fin m₂) F :=
  fun s t => ∑ x, a q x * A (join x.1 s) (join x.2 t)

def rightBlock (b : Fin r → Fin n₂ × Fin n₃ → F)
    (B : Matrix (Fin (n₂ * m₂)) (Fin (n₃ * m₃)) F) (q : Fin r) :
    Matrix (Fin m₂) (Fin m₃) F :=
  fun t u => ∑ y, b q y * B (join y.1 t) (join y.2 u)

end BlockIdentities

section BlockPrograms

variable {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

def outputExpressions (c : Fin r → Fin n₃ × Fin n₁ → F) :
    Fin (n₁ * m₁) × Fin (n₃ * m₃) → Expression F (Fin r × (Fin m₁ × Fin m₃)) :=
  fun o => LinearExpression.linear
    (fun q => c q ((finProdFinEquiv.symm o.2).1, (finProdFinEquiv.symm o.1).1))
    (fun q => (q, ((finProdFinEquiv.symm o.1).2, (finProdFinEquiv.symm o.2).2)))

end BlockPrograms

end MatrixMultiplication.Arithmetic.RecursiveBlock

end

end OAI
end

section
-- module Solutions.OAIQ682EF.cubical_sperner_prep
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

end simplex_child


section cases_ABCD


def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

end cases_ABCD
end

section
-- module Solutions.OAIQ682EF.cubical_sperner
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI


open Classical



section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step
end

section
-- module Solutions.OAIQ682EF.apply_cubical_sperner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_setOf_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }
end

section
-- module Solutions.OAIQ682EF.MatrixMultiplication_AuxiliarySeparation_Convex_FixedPoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed points of continuous maps on compact convex sets of real-valued functions. -/

namespace MatrixMultiplication.AuxiliarySeparation

open Set
open scoped BigOperators

def weightSimplex (J : Type*) [Fintype J] : Set (J → ℝ) :=
  {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

section
-- module Solutions.OAIQ682EF.MatrixMultiplication_AuxiliarySeparation_Convex_RationalCone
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
-- module Solutions.OAIQ682EF.MatrixMultiplication_AuxiliarySeparation_Spectrum_Coordinates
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
-- module Solutions.OAIQ682EF.MatrixMultiplication_AuxiliarySeparation_Spectrum_NormalizedStates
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
-- module Solutions.OAIQ682EF.MatrixMultiplication_AuxiliarySeparation_Spectrum_MultiplicativeStates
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
-- module Solutions.OAIQ682EF.MatrixMultiplication_AuxiliarySeparation_Spectrum_StateObstruction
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
-- module Solutions.OAIQ682EF.MatrixMultiplication_Rectangular_Growth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Rectangular matrix multiplication algorithms and their asymptotic exponents. -/

noncomputable section

namespace MatrixMultiplication.Arithmetic

variable {F : Type*} [Field F]

def rectangularBlockCost (a b R K : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => R * rectangularBlockCost a b R K t + K * ((a * b) ^ t + (a ^ 2) ^ t)

@[simp] theorem rectangularBlockCost_zero (a b R K : ℕ) :
    rectangularBlockCost a b R K 0 = 1 := rfl

@[simp] theorem rectangularBlockCost_succ (a b R K t : ℕ) :
    rectangularBlockCost a b R K (t + 1) =
      R * rectangularBlockCost a b R K t + K * ((a * b) ^ t + (a ^ 2) ^ t) := rfl

end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ682EF.Perceptron_Model
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction

namespace SphericalPerceptronFreeEnergy

abbrev Spin (N : ℕ) := EuclideanSpace ℝ (Fin N)

def unitSphereLaw (N : ℕ) : Measure (Metric.sphere (0 : Spin N) 1) :=
  let s := (volume : Measure (Spin N)).toSphere
  (s Set.univ)⁻¹ • s

end SphericalPerceptronFreeEnergy

end

end OAI
end

section
-- module Solutions.OAIQ682EF.Perceptron_Variational_Trial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped InnerProductSpace
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

instance instIsProbabilityMeasureElemSpinHAddNatOfNatSphereRealUnitSphereLaw (N : ℕ) : IsProbabilityMeasure (unitSphereLaw (N + 1)) := by
  have : NeZero ((volume : Measure (Spin (N + 1))).toSphere) :=
    ⟨Measure.toSphere_ne_zero volume⟩
  unfold unitSphereLaw
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end SphericalPerceptronFreeEnergy
end

end OAI
end

section
-- module Solutions.OAIQ682EF.Perceptron_Variational_HeatLogBCF
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped InnerProductSpace
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Jet3 where
  f : ℝ →ᵇ ℝ
  d1 : ℝ →ᵇ ℝ
  d2 : ℝ →ᵇ ℝ
  d3 : ℝ →ᵇ ℝ
  has1 : ∀ x, HasDerivAt (f : ℝ → ℝ) (d1 x) x
  has2 : ∀ x, HasDerivAt (d1 : ℝ → ℝ) (d2 x) x
  has3 : ∀ x, HasDerivAt (d2 : ℝ → ℝ) (d3 x) x

end SphericalPerceptronFreeEnergy
end

end OAI
end

section
-- module Solutions.OAIQ682EF.Perceptron_Pressure_FiniteTerminal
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

def Jet3.ofCompactSmooth (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : Jet3 := by
  have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp h1).2
  have h3 : ContDiff ℝ ∞ (deriv (deriv (deriv f))) := (contDiff_infty_iff_deriv.mp h2).2
  exact {
    f := ofCompactSupport f hf.continuous hs
    d1 := ofCompactSupport (deriv f) h1.continuous hs.deriv
    d2 := ofCompactSupport (deriv (deriv f)) h2.continuous hs.deriv.deriv
    d3 := ofCompactSupport (deriv (deriv (deriv f))) h3.continuous hs.deriv.deriv.deriv
    has1 := fun x => (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
    has2 := fun x => (h1.differentiable (by norm_num)).differentiableAt.hasDerivAt
    has3 := fun x => (h2.differentiable (by norm_num)).differentiableAt.hasDerivAt }

@[simp] lemma Jet3.ofCompactSmooth_apply (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (x : ℝ) : (Jet3.ofCompactSmooth f hf hs).f x = f x := rfl

abbrev RadialSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

def radialNormalizer (n : ℕ) : ℝ := ((2*Real.pi)^(((n+1 : ℕ) : ℝ)/2))⁻¹

def canonicalRadialDensity (n : ℕ) (b : ℝ) (x : RadialSpace n) : ℝ :=
  radialNormalizer n * Real.exp (-(b/2)*‖x‖^2)

def canonicalRadialMass (n : ℕ) (b : ℝ) : Measure (RadialSpace n) :=
  volume.withDensity (fun x => ENNReal.ofReal (canonicalRadialDensity n b x))

end SphericalPerceptronFreeEnergy

end

end OAI
end

section
-- module Solutions.OAIQ682EF.Perceptron_Variational_NormSquareBand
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

section Polar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

def normalizedAngular : Measure (Metric.sphere (0:E) 1) :=
  (μ.toSphere univ)⁻¹ • μ.toSphere

def haarRadiusMeasure : Measure (Ioi (0:ℝ)) :=
  μ.toSphere univ • Measure.volumeIoiPow (Module.finrank ℝ E - 1)

end Polar

end SphericalPerceptronFreeEnergy

end

end OAI
end

section
-- module Solutions.OAIQ682EF.Perceptron_Sphere_GaussianPolar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace SphericalPerceptronFreeEnergy

def gaussianRadialWeight (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (radialNormalizer n * Real.exp (-(1/2:ℝ)*r^2))

def gaussianRadiusLaw (n : ℕ) : Measure (Ioi (0:ℝ)) :=
  (haarRadiusMeasure (volume : Measure (Spin (n+1)))).withDensity
    (fun r => gaussianRadialWeight n r)

end SphericalPerceptronFreeEnergy
end

end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Rank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The height and radical tests for rectangular matrix multiplication

The load at a site is the sum of its incident logarithmic wire dimensions.
This file proves the equivalence of the two numerical tests in the rectangular
rank theorem, including the cases of zero loads and saturated flattenings.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped BigOperators Topology
noncomputable section

/-- The three site loads for the cyclically ordered wires. -/
def loads (w12 w23 w31 : ℝ) : Fin 3 → ℝ := ![w31 + w12, w12 + w23, w23 + w31]

/-- The flattening and radical inequalities of the rectangular rank theorem. -/
def RadicalTest (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  (∀ i, m i ≤ L) ∧ L ≤ ∑ i, Real.sqrt (L ^ 2 - m i ^ 2)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Circuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From formal scalar circuits to tensor rank

At a product gate only two new products of linear forms enter the bidegree
`(1,1)` component. We maintain one shared list of these products across *all*
registers, so fan-out and multiple matrix entries incur no additional cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation MvPolynomial
open scoped BigOperators
noncomputable section

variable {F A B I R : Type*} [Field F]

abbrev InputPoly (F A B : Type*) [Field F] := MvPolynomial (A ⊕ B) F

/-- The coefficient of the squarefree monomial indexed by a left and a right input. -/
def mixedPart (p : InputPoly F A B) (x : A) (y : B) : F :=
  constantCoeff (pderiv (Sum.inr y) (pderiv (Sum.inl x) p))

def leftPart (p : InputPoly F A B) (x : A) : F :=
  constantCoeff (pderiv (Sum.inl x) p)

def rightPart (p : InputPoly F A B) (y : B) : F :=
  constantCoeff (pderiv (Sum.inr y) p)

/-- A common collection of products can be linearly recombined to give this register. -/
def InProductSpan {r : ℕ} (a : Fin r → A → F) (b : Fin r → B → F)
    (p : InputPoly F A B) : Prop :=
  ∃ c : Fin r → F, ∀ x y, mixedPart p x y = ∑ t, a t x * b t y * c t

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_ArithmeticExponent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rectangular arithmetic exponents over a field

The wire order is (12,23,31), so the product has dimensions
`(n31 × n12) × (n12 × n23)`. Correctness means polynomial identity over
the ground field, including when that field is finite.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Arithmetic

noncomputable section

@[simp] theorem unit_weight_loads : loads 1 1 1 = fun _ => 2 := by
  funext i
  fin_cases i <;> (first | (simp [loads]; all_goals first | (norm_num [loads]; done) | rfl | decide) | (norm_num [loads]; done) | norm_num [loads])

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BalancedWords
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Counting balanced words

Numbering the positions of each letter shows that the number of words with
constant multiplicity `k` is `(R * k)! / (k!)^R`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Label the positions in each fiber of a word by the second coordinate of a bijection. -/
def labelFiber {ι α β : Type*} (w : ι → α) (e : ι ≃ α × β)
    (h : ∀ i, (e i).1 = w i) (a : α) : {i // w i = a} ≃ β where
  toFun i := (e i.1).2
  invFun b := ⟨e.symm (a, b), by rw [← h, e.apply_symm_apply]⟩
  left_inv i := by
    apply Subtype.ext
    apply e.injective
    change e (e.symm (a, (e i.1).2)) = e i.1
    rw [e.apply_symm_apply]
    exact Prod.ext ((h i.1).trans i.2).symm rfl
  right_inv b := by simp

def joinLabels {ι α β : Type*} (w : ι → α) (label : ∀ a, {i // w i = a} ≃ β) :
    ι ≃ α × β :=
  (Equiv.sigmaFiberEquiv w).symm.trans
    ((Equiv.sigmaCongrRight label).trans (Equiv.sigmaEquivProd _ _))

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Crossing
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

/-- Reindex a word of tagged strings by first choosing the word of tags. -/
def splitTags {J L : Type*} (S : L → Type*) :
    (J → Σ l, S l) ≃ (Σ w : J → L, (t : J) → S (w t)) where
  toFun s := ⟨fun t => (s t).1, fun t => (s t).2⟩
  invFun s t := ⟨s.1 t, s.2 t⟩
  left_inv := by intro s; rfl
  right_inv := by rintro ⟨w, s⟩; rfl

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TensorSemiring
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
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

variable [Nonempty I]

omit [Nonempty I] in
/-- Both arguments of block direct sum are monotone under restriction. -/
theorem add_mono {X Y U V : TensorClass.{v} I K} (h : X ≤ Y) (g : U ≤ V) :
    X + U ≤ Y + V := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  induction U using Quotient.inductionOn
  induction V using Quotient.inductionOn
  exact restrict_sum h g

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BasisSumClass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite tagged sums of basis presentations in the tensor semiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] {K : Type*} [CommSemiring K]

/-- The raw tensor associated with a list of basis terms, allowing repetitions. -/
abbrev basisRaw {S : Type} [Fintype S] {A : I → Type} [∀ i, Fintype (A i)]
    (term : S → ∀ i, A i) : Raw I K :=
  ⟨A, inferInstance, Crossing.basisTensor term⟩

def sumTerm {S R : Type} {A B : I → Type}
    (a : S → ∀ i, A i) (b : R → ∀ i, B i) : S ⊕ R → ∀ i, A i ⊕ B i :=
  Sum.elim (fun s i => .inl (a s i)) (fun r i => .inr (b r i))

def sigmaOption {E : Type} (A : Option E → Type) :
    (Σ l, A l) ≃ A none ⊕ (Σ l, A (some l)) where
  toFun
    | ⟨none, a⟩ => .inl a
    | ⟨some l, a⟩ => .inr ⟨l, a⟩
  invFun
    | .inl a => ⟨none, a⟩
    | .inr ⟨l, a⟩ => ⟨some l, a⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

end

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Increment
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

variable {δ}

/-- Adjoin a finite family of new sites successively to both sets. -/
theorem diminishingIncrements_union (h : DiminishingIncrements δ)
    {I A : Finset α} (hne : I.Nonempty) (hIA : I ⊆ A)
    (S : Finset α) (hdis : Disjoint S A) :
    δ (A ∪ S) - δ A ≤ δ (I ∪ S) - δ I := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    obtain ⟨hzA, hSA⟩ := Finset.disjoint_insert_left.mp hdis
    have step := h (I := I ∪ S) (A := A ∪ S) (z := z) (hne.mono (Finset.subset_union_left (s₂ := S)))
      (Finset.union_subset_union hIA (Finset.Subset.refl S))
      (by simpa only [Finset.mem_union, not_or] using And.intro hzA hz)
    rw [Finset.union_insert, Finset.union_insert]
    linarith [ih hSA]

/-- Intersecting submodularity is equivalent to the one-site increment inequality. -/
theorem intersectingSubmodular_iff_diminishingIncrements :
    IntersectingSubmodular δ ↔ DiminishingIncrements δ := by
  constructor
  · intro h I A z hI hIA hz
    have hinter : A ∩ insert z I = I := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      grind
    have hunion : A ∪ insert z I = insert z A := by
      rw [Finset.union_insert, Finset.union_eq_left.mpr hIA]
    have h' := h (A := A) (B := insert z I) (by simpa only [hinter] using hI)
    rw [hinter, hunion] at h'
    linarith
  · intro h A B hAB
    have h' := diminishingIncrements_union h hAB Finset.inter_subset_left
      (B \ A) Finset.sdiff_disjoint
    have heq : (A ∩ B) ∪ (B \ A) = B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      grind
    rw [heq, Finset.union_sdiff_self_eq_union] at h'
    linarith

end Increments

section IntegerWeights

variable {ι : Type*} [Fintype ι]

/-- On the support selected by coefficient extraction, the first local
weights sum to `(g - h)²`. Here `ι` indexes the sites other than site 1. -/
theorem firstWeight_eq_sq (g h v₁ : ℤ) (v : ι → ℤ)
    (hs : g = h + ∑ j, v j - Fintype.card ι * v₁) :
    g ^ 2 + (-h ^ 2 + 2 * h * (Fintype.card ι * v₁)) +
      ∑ j, -(2 * h * v j) = (g - h) ^ 2 := by
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hs]
  ring

/-- The first specialization retains precisely `g = h`. -/
theorem firstWeight_eq_zero_iff (g h v₁ : ℤ) (v : ι → ℤ)
    (hs : g = h + ∑ j, v j - Fintype.card ι * v₁) :
    g ^ 2 + (-h ^ 2 + 2 * h * (Fintype.card ι * v₁)) +
      ∑ j, -(2 * h * v j) = 0 ↔ g = h := by
  rw [firstWeight_eq_sq g h v₁ v hs]
  simp [sub_eq_zero]

/-- On the remaining support, the second local weights also sum to a
sum of squares in the integers. -/
theorem secondWeight_eq_sum_sq (v₁ : ℤ) (v : ι → ℤ)
    (hs : ∑ j, v j = Fintype.card ι * v₁) :
    ∑ j, v j ^ 2 - Fintype.card ι * v₁ ^ 2 = ∑ j, (v j - v₁) ^ 2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_right_comm (2 : ℤ) _ v₁]
  rw [← Finset.mul_sum, hs]
  simp
  ring

end IntegerWeights

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookDilation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Blowing up a bounded three-page book

The central unit ball in the spine, together with the unit depth of each
page, suffices to realize every finite configuration after shrinking by the
same factor. At integer magnifications every fixed pair of points eventually
has exactly its original distance. Thus any isometric copy of this bounded
book gives a copy of the whole book in a pointed metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter HyperbolicObstruction WithLp
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bookShrink (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹

theorem bookShrink_cancel (n : ℕ) : ((n : ℝ) + 1) * (bookShrink n : ℝ) = 1 := by
  simp [bookShrink, show (n : ℝ) + 1 ≠ 0 by positivity]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SiteTensor_Nonzero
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

/-- The zero tensor is a restriction of every tensor. -/
theorem zero_le_tensor [Nonempty I] (X : TensorClass.{v} I K) : 0 ≤ X := by
  induction X using Quotient.inductionOn with
  | h x =>
    change (Raw.zero I K).Restricts x
    refine ⟨fun _ _ _ => 0, fun y => ?_⟩
    exact (y (Classical.arbitrary I)).elim

end Semiring

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SpectralSpace
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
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

open SiteTensor

namespace SpectralPlacementPrices

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

/-- Restrict all tensor prices to an isometrically embedded metric subspace. -/
def pullback {Y : Type*} [MetricSpace Y] (P : SpectralPlacementPrices K X) (f : Y → X)
    (hf : Isometry f) : SpectralPlacementPrices K Y where
  price T x := P.price T (f ∘ x)
  zero_tensor T h x := P.zero_tensor T h (f ∘ x)
  collapsed T p := P.collapsed T (f p)
  group T σ x := P.group T σ (f ∘ x)
  wire x := (P.wire (f ∘ x)).trans (hf.dist_eq (x 0) (x 1))
  transport T x y := by simpa only [Function.comp_apply, hf.dist_eq] using P.transport T (f ∘ x) (f ∘ y)
  dist_le_diagonal x i j := by simpa only [Function.comp_apply, hf.dist_eq] using P.dist_le_diagonal (f ∘ x) i j
  normalized x := P.normalized (x.trans ⟨f, hf.injective⟩)

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookDilationPrices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral prices on the whole three-page book

An isometric copy of the central bounded slabs in a spectral space over a
field induces a spectral price on the entire book over that same field.
All finite placed tensors use the same ultrafilter of integer magnifications.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology

variable {E X K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoMetricSpace X] [Field K]

/-- The prices are divided by this length scale at the integer magnifications. -/
def bookScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookFiber
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local coordinates in singleton and empty placement fibers -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Reading the unique occupied tensor coordinate in a placement fiber. -/
def fiberAtEquiv {I J : Type} (σ : I → J) (A : I → Type) (i : I)
    (h : ∀ k, σ k = σ i → k = i) : ((k : {k // σ k = σ i}) → A k.val) ≃ A i where
  toFun f := f ⟨i, rfl⟩
  invFun x k := (h k.val k.property).symm ▸ x
  left_inv f := by
    funext ⟨k, hk⟩
    obtain rfl := h k hk
    rfl
  right_inv _ := rfl

/-- A tensor with an empty placement fiber has a one-dimensional leg there. -/
def fiberEmptyEquiv {I J : Type} (σ : I → J) (A : I → Type) (j : J)
    (h : ∀ i, σ i ≠ j) : ((k : {k // σ k = j}) → A k.val) ≃ Unit where
  toFun _ := ()
  invFun _ k := (h k.val k.property).elim
  left_inv _ := funext fun k => (h k.val k.property).elim
  right_inv _ := rfl

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookGroupSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping a tensor inside its set of occupied sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I S : Type} {K : Type*} [Fintype I] [Fintype S] [CommSemiring K]

def supportFiber (σ : I → S) (A : I → Type) (O : Type) (s : S) :
    ((k : {i // (Sum.inl (σ i) : S ⊕ O) = Sum.inl s}) → A k.val) ≃
      ((k : {i // σ i = s}) → A k.val) where
  toFun f k := f ⟨k.val, congrArg Sum.inl k.property⟩
  invFun f k := f ⟨k.val, Sum.inl.inj k.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BookSlabs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The bounded book in a doubled cube

The common upper facet supplies the spine. Its inward slab lies in both charts,
and each chart supplies a separate outward slab. Their cross-distance formula
identifies the metric on their union with the metric on the bounded book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Set
open scoped NNReal

variable {ι X : Type*} [Fintype ι] [MetricSpace X]

/-- Coordinates at signed height `t` over the facet with normal axis `none`. -/
def slabCoordinates (p : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ (Option ι) :=
  WithLp.toLp 2 (fun j ↦ j.elim (1 + t) p)

variable [DecidableEq ι]

def slabPage (b c : EuclideanSpace ℝ (Option ι) → X) (i : Fin 3)
    (r : ℝ≥0) (p : EuclideanSpace ℝ ι) : X :=
  if i = 0 then b (slabCoordinates p (-r)) else if i = 1 then b (slabCoordinates p r)
  else c (slabCoordinates p r)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BorderBaseChange
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scalar extension for closures of polynomially parametrized sets

The parameter spaces and even the set of shapes may be infinite. Polynomial identities in
the parameters extend from an infinite ground field, and linear functionals on the extension
field detect whether a polynomial with extension-field coefficients vanishes at a ground point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open MvPolynomial

variable {K : Type*} [Field K] {ι Shape : Type*} {P : Shape → Type*}

/-- The union, over all shapes, of the images of the polynomial maps given by `coords`,
evaluated at points with coordinates in `L`. -/
def polynomialFamilyImage (L : Type*) [Field L] [Algebra K L]
    (coords : (s : Shape) → ι → MvPolynomial (P s) K) : Set (ι → L) :=
  {y | ∃ (s : Shape) (a : P s → L), (fun i ↦ aeval a (coords s i)) = y}

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PolynomialOverhead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing polynomial overheads from tensor-power inequalities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology NNReal

/-- A fixed polynomial overhead in a comparison of all positive powers
disappears at the level of exponential growth rates. -/
theorem le_of_pow_le_polynomial_mul_pow {x y : ℝ} (hy : 0 ≤ y) (L : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → x ^ m ≤ ((m : ℝ) + 1) ^ L * y ^ m) : x ≤ y := by
  by_contra! hxy
  have hx := hy.trans_lt hxy
  have hr := tendsto_pow_const_mul_const_pow_of_lt_one L (div_nonneg hy hx.le)
    ((div_lt_one hx).2 hxy)
  have hlim : Tendsto (fun m : ℕ => (2 : ℝ) ^ L * ((m : ℝ) ^ L * (y / x) ^ m))
      atTop (𝓝 0) := by simpa using hr.const_mul ((2 : ℝ) ^ L)
  have hone : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : ((m : ℝ) + 1) ^ L ≤ (2 * (m : ℝ)) ^ L :=
      pow_le_pow_left₀ (by positivity) (by linarith) L
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (pow_pos hx _), one_mul,
      ← mul_assoc, ← mul_pow]
    exact (h m hm).trans (mul_le_mul_of_nonneg_right hp (pow_nonneg hy _)))
  norm_num at hone

/-- The growth-rate comparison in nonnegative reals. -/
theorem nnreal_le_of_pow_le_polynomial_mul_pow {x y : ℝ≥0} (L : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → x ^ m ≤ ((m : ℝ≥0) + 1) ^ L * y ^ m) : x ≤ y := by
  apply NNReal.coe_le_coe.mp
  apply le_of_pow_le_polynomial_mul_pow y.2 L
  intro m hm
  exact_mod_cast h m hm

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SiteTransportChain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport by moving one site at a time

Summing single-index price estimates along local moves gives the full transport
bound. Symmetry of the move costs supplies the bound for the absolute difference.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

section

variable {I J : Type*} [Fintype I]

/-- A price with a one-index transport bound has a global one-sided transport bound. -/
theorem price_transport_le_sum (p : (I → J) → ℝ) (d : J → J → ℝ) (c : I → ℝ)
    (step : ∀ (a b : I → J) (i : I), (∀ j, j ≠ i → a j = b j) →
      p b ≤ p a + d (a i) (b i) * c i)
    (x y : I → J) : p y ≤ p x + ∑ i, d (x i) (y i) * c i := by
  classical
  let move (s : Finset I) (i : I) := if i ∈ s then y i else x i
  have bound (s : Finset I) :
      p (move s) ≤ p x + ∑ i ∈ s, d (x i) (y i) * c i := by
    induction s using Finset.induction_on with
    | empty => simp [move]
    | @insert i s hi ih =>
      have hs := step (move s) (move (insert i s)) i fun j hj => by simp [move, hj]
      simp only [move, hi, ↓reduceIte, Finset.mem_insert_self] at hs
      rw [Finset.sum_insert hi, ← add_assoc, add_right_comm]
      exact hs.trans (add_le_add_left ih _)
  simpa [move] using bound Finset.univ

/-- Symmetric costs bound the absolute change of the price between placements. -/
theorem abs_price_sub_le_transport (p : (I → J) → ℝ) (d : J → J → ℝ) (c : I → ℝ)
    (symm : ∀ a b, d a b = d b a)
    (step : ∀ (a b : I → J) (i : I), (∀ j, j ≠ i → a j = b j) →
      p b ≤ p a + d (a i) (b i) * c i)
    (x y : I → J) : |p x - p y| ≤ ∑ i, d (x i) (y i) * c i := by
  obtain hxy := price_transport_le_sum p d c step x y
  obtain hyx := price_transport_le_sum p d c step y x
  simp_rw [fun i => symm (y i) (x i)] at hyx
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_FinitePlacementDiameter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wire distance is bounded by the price of a diagonal

A grouped diagonal distributes one common basis label to every recipient.
Projecting, or copying, the local basis indices restricts this tensor to any
list of recipients selected from the original placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical

variable {H I J : Type} {K : Type*} [Fintype H] [Fintype I] [Fintype J]

omit [Fintype J] in
theorem grouped_diagonal_coeff [CommSemiring K] (σ : I → J) (D : Type) [Fintype D] :
    ((Raw.diagonal I K D).group σ).coeff =
      pushCoeff (fun d (j : J) (_ : {i // σ i = j}) ↦ d) (fun _ : D ↦ (1 : K)) := by
  funext x
  apply Finset.sum_congr rfl
  intro d _
  change (if (fun i ↦ x (σ i) ⟨i, rfl⟩) = (fun _ ↦ d) then 1 else 0) =
    (if (fun _ _ ↦ d) = x then 1 else 0)
  congr 1
  apply propext
  constructor
  · intro hx
    funext j p
    obtain ⟨i, rfl⟩ := p
    exact (congrFun hx i).symm
  · intro hx
    funext i
    exact (congrFun (congrFun hx (σ i)) ⟨i, rfl⟩).symm

/-- A list of recipients, with repetitions allowed, receives a common label
by selecting basis indices independently at each occupied site. -/
theorem Raw.group_diagonal_restricts_of_comp [CommSemiring K] (σ : I → J) (f : H → I)
    (D : Type) [Fintype D] :
    ((diagonal H K D).group (σ ∘ f)).Restricts ((diagonal I K D).group σ) := by
  let crop (j : J) (a : {i // σ i = j} → D) (p : {h // (σ ∘ f) h = j}) : D :=
    a ⟨f p.val, p.property⟩
  have h := pushCoeff_restricts crop ((diagonal I K D).group σ).coeff
  change Crossing.IsRestriction _ _
  have he : ((diagonal H K D).group (σ ∘ f)).coeff =
      pushCoeff (fun x j ↦ crop j (x j)) ((diagonal I K D).group σ).coeff := by
    rw [grouped_diagonal_coeff, grouped_diagonal_coeff]
    erw [pushCoeff_comp]
    rfl
  rw [he]
  exact h

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PriceOrdinary
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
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

/-- The local map at each site adds its two direct-sum blocks. Applying all
these maps to a tensor direct sum gives ordinary addition in the fixed format. -/
theorem ordinary_add_restricts {I K : Type*} [Fintype I] [CommSemiring K]
    {A : I → Type*} [∀ i, Fintype (A i)] (T U : (∀ i, A i) → K) :
    Crossing.IsRestriction (T + U) (sumCoeff T U) := by
  classical
  let fold (i : I) (a : A i) (s : A i ⊕ A i) : K := if Sum.elim id id s = a then 1 else 0
  refine ⟨fold, fun x => ?_⟩
  simp only [sumCoeff, add_mul, Finset.sum_add_distrib, Pi.add_apply]
  rw [sum_pushCoeff_mul, sum_pushCoeff_mul]
  have elim (V : (∀ i, A i) → K) :
      (∑ a, V a * ∏ i, (if a i = x i then (1 : K) else 0)) = V x := by
    simp_rw [Fintype.prod_boole]
    simp [← funext_iff, mul_ite]
  exact congrArg₂ (· + ·) (elim T).symm (elim U).symm

universe v
noncomputable section

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {A : I → Type v} [∀ i, Fintype (A i)]

/-- Local block addition also gives a restriction from a finite direct sum. -/
theorem ordinary_sum_le {J : Type*} [Fintype J] (T : J → (∀ i, A i) → K) :
    ofCoeffs (∑ j, T j) ≤ ∑ j, ofCoeffs (T j) := by
  classical
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (ofRaw_le_iff.mpr (ordinary_add_restricts _ _)).trans (add_mono le_rfl ih)

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

theorem ordinary_sum_value_le {J : Type*} [Fintype J] (T : J → (∀ i, A i) → K) :
    coeffValue φ (∑ j, T j) ≤ ∑ j, coeffValue φ (T j) := by
  have h := φ.2.2.2.2.2 _ _ (ordinary_sum_le T)
  change coeffValue φ (∑ j, T j) ≤ normalizedSpectrum.toRingHom φ (∑ j, ofCoeffs (T j)) at h
  rw [map_sum] at h
  exact h

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_CutSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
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

variable [Nonempty I] [Nonempty {i // s i}] [Nonempty {i // ¬ s i}]

/-- Every site set with at least two sites admits a normalized spectral point. -/
theorem spectrum_nonempty (I : Type u) [Fintype I] [Nontrivial I] (K : Type w) [Field K] :
    (normalizedSpectrum (fun x y : TensorClass.{v} I K => x ≤ y)).Nonempty := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  let s (x : I) := x = i
  let : Nonempty {x // s x} := ⟨⟨i, rfl⟩⟩
  let : Nonempty {x // ¬ s x} := ⟨⟨j, Ne.symm hij⟩⟩
  exact Set.nonempty_of_mem (cutSpectrum.{v} s K).property

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_ClassComparison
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

variable {I K}

/-- Representatives for an ordinary sum all have the target's local coordinates. -/
def ClassOrdinarySum (X : NonzeroProduct.{v} I K) (L : ℕ) (Z : Fin L → NonzeroProduct.{v} I K) :
    Prop :=
  ∃ (R : Raw.{v} I K) (z : Fin L → (∀ i, R.Leg i) → K),
    ofRaw R = classOfProduct X ∧ R.coeff = ∑ l, z l ∧
    ∀ l, ofRaw { R with coeff := z l } = classOfProduct (Z l)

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
-- module Solutions.OAIQ682EF.SpectralBooks_ComparisonPreorder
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
-- module Solutions.OAIQ682EF.SpectralBooks_SiteTensor_ComparisonBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding one tensor by copies of a nonzero tensor

A finite upper bound for tensor rank and a restriction to the unit from any
nonzero tensor give Strassen's boundedness condition for the restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I]

instance instIsOrderedAddMonoidTensorClass [CommSemiring K] : IsOrderedAddMonoid (TensorClass.{v} I K) where
  add_le_add_left _ _ h _ := add_mono h le_rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SiteTensor_TreeWirePacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tree straightening for a packet of two crossing wires

Each wire is the two-site equality tensor grouped at its actual endpoints.
At cyclically ordered terminals `a,b,c,d` the crossing pairs `a,c` and
`b,d`. The two side matchings pair `a,b` with `c,d` and `a,d` with `b,c`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] (K : Type*) [Field K]

/-- Two independent equality tensors of dimension `q`, on the pairs
`(i,j)` and `(k,l)` with the other tensor legs trivial. -/
def wireMatching (q : ℕ) (i j k l : I) : Raw.{0} I K :=
  ((Raw.diagonal (Fin 2) K (Fin q)).group ![i, j]).mul
    ((Raw.diagonal (Fin 2) K (Fin q)).group ![k, l])

/-- A packet of parallel crossing wires decomposes with the prescribed
overhead into local linear images of the two adjacent matchings. -/
def HasWirePacket (a b c d : I) (σ : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    let R := wireMatching K (2 ^ m) a c b d
    ∃ L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧ ∃ z : Fin L → (∀ i, R.Leg i) → K,
      R.coeff = ∑ l, z l ∧ ∀ l, ∃ u v : ℕ, u + v = m ∧
        ({R with coeff := z l} : Raw I K).Restricts
          ((wireMatching K (2 ^ u) a b c d).mul (wireMatching K (2 ^ v) a d b c))

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TensorGroupCompose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identity and composition of tensor groupings -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe u v
variable {I J : Type u} {D K : Type*} [Fintype I] [Fintype J] [Fintype D] [CommSemiring K]

/-- Grouping first over the fibers of `p` and then of `q` reindexes the local
basis of the tensor grouped directly along their composite. -/
theorem group_group_equivalent (T : Raw.{max u v} I K) (p : I → J) (q : J → D) :
    ((T.group p).group q).Equivalent (T.group (q ∘ p)) := by
  apply reindex_equivalent (X := (T.group p).group q) (Y := T.group (q ∘ p)) (fun d => {
    toFun := fun f t => f ⟨p t.1, t.2⟩ ⟨t.1, rfl⟩
    invFun := fun f j i => f ⟨i.1, (congrArg q i.2).trans j.2⟩
    left_inv := by
      intro f
      funext ⟨j, hj⟩ ⟨i, hi⟩
      change p i = j at hi
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortWiring
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contracting the wiring tensor against vertex tables

Writing the state of each vertex independently turns the edge identifications
into a tensor coefficient. After a local restriction of this tensor, the
original tables can be multiplied by the transposes of the restricting
matrices. The entries may lie in any commutative algebra over the field
of the restricting matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

/-- The pairing of a tensor with a family of local tables, allowing the
tables to have coefficients in an extension algebra. -/
def tablePairing {V K R : Type*} [Fintype V] [CommSemiring K] [CommSemiring R]
    (h : K →+* R) {A : V → Type*} [∀ v, Fintype (A v)] (X : (∀ v, A v) → K)
    (U : ∀ v, A v → R) : R :=
  ∑ x, h (X x) * ∏ v, U v (x v)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchPruneAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contractions of one- and two-input tables

These identities implement pruning a labelled tree by summing a constant branch and
absorbing linear maps into a neighbouring vertex. All dimensions may vary independently.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

abbrev TriTable (K : Type*) (q i j : ℕ) := Fin q → Fin i → Fin j → K

variable {K : Type*} [CommSemiring K] {q i j k l p : ℕ}

def triEval (B : TriTable K q i j) (v : Fin i → K) (w : Fin j → K) (o : Fin q) : K :=
  ∑ a, ∑ b, B o a b * v a * w b

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchPrune
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Trivalent pruning of ordered patch tensor trees

Rooting at a distinguished boundary stub orders the children at each vertex.
A scalar subtree can be summed out. A unary table can be composed with the
adjacent table. The surviving branches retain their left-to-right boundary
labels, with one trivalent vertex for each binary branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K : Type*} [CommSemiring K] {d : V → ℕ}

/-- A stub has no internal table. Every table in the normalized representation has
three ports, including the output port at the root. -/
inductive TrivalentTree (K : Type*) {V : Type*} (d : V → ℕ) : ℕ → Type _
  | port (v : V) : TrivalentTree K d (d v)
  | branch {q i j} (B : TriTable K q i j) (left : TrivalentTree K d i)
      (right : TrivalentTree K d j) : TrivalentTree K d q

def boundaryValue (x : ∀ v, Fin (d v)) (v : V) (i : Fin (d v)) : K :=
  if i = x v then 1 else 0

namespace TrivalentTree

def labels : {q : ℕ} → TrivalentTree K d q → List V
  | _, .port v => [v]
  | _, .branch _ t u => t.labels ++ u.labels

def eval (x : ∀ v, Fin (d v)) : {q : ℕ} → TrivalentTree K d q → Fin q → K
  | _, .port v => boundaryValue x v
  | _, .branch B t u => triEval B (t.eval x) (u.eval x)

def vertices : {q : ℕ} → TrivalentTree K d q → ℕ
  | _, .port _ => 0
  | _, .branch _ t u => t.vertices + u.vertices + 1

def Bounded (m : ℕ) : {q : ℕ} → TrivalentTree K d q → Prop
  | _, .port v => d v ≤ m
  | q, .branch _ t u => q ≤ m ∧ t.Bounded m ∧ u.Bounded m

end TrivalentTree

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchEntries
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The table entries of a trivalent patch

Each entry has an address identifying its vertex and the values at the three
incident ports. A common dimension bound gives at most its cube per vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K : Type*} {d : V → ℕ}

namespace TrivalentTree

/-- Addresses of scalar table entries at the internal vertices. -/
def Entry : {q : ℕ} → TrivalentTree K d q → Type
  | _, .port _ => Empty
  | q, .branch (i := i) (j := j) _ t u =>
    (Fin q × Fin i × Fin j) ⊕ (Entry t ⊕ Entry u)

instance instFintypeEntry : {q : ℕ} → (t : TrivalentTree K d q) → Fintype t.Entry
  | _, .port _ => inferInstanceAs (Fintype Empty)
  | q, .branch (i := i) (j := j) _ t u => by
    letI := instFintypeEntry t
    letI := instFintypeEntry u
    exact inferInstanceAs (Fintype ((Fin q × Fin i × Fin j) ⊕ (Entry t ⊕ Entry u)))

/-- Read the three-index table at a given address. -/
def entry : {q : ℕ} → (t : TrivalentTree K d q) → t.Entry → K
  | _, .port _ => Empty.elim
  | _, .branch B t u => Sum.elim (fun p ↦ B p.1 p.2.1 p.2.2) (Sum.elim t.entry u.entry)

end TrivalentTree

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchFormula
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Formula sizes for contractions in a tree patch

The weight of a division-free expression is its number of arithmetic gates plus one.
Weights add under binary gates. This gives one bound for all the contractions
that eliminate scalar branches and absorb matrices at adjacent vertices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PlanarPatch

open Arithmetic MvPolynomial

variable {F I : Type*} [Field F]

/-- The polynomial is represented formally by a formula of the indicated weight. -/
def HasFormula (n : ℕ) (p : MvPolynomial I F) : Prop :=
  ∃ e : Expression F I, expressionPolynomial e = p ∧ e.cost + 1 ≤ n

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchPruneCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gate cost of pruning a tree of patch tables

We run the scalar, unary, and trivalent pruning operations on formal polynomials
in the original patch entries. Each level performs at most two successive finite
contractions. The resulting expressions compile to one division-free program,
with an output register for every table entry of the pruned tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PlanarPatch

open Arithmetic
noncomputable section

variable {F I V : Type*} [Field F] {d : V → ℕ}

abbrev Poly := MvPolynomial I F

/-- A common formula-weight bound on the coefficient tables of the output tree. -/
def TrivalentTree.FormulaBound {q : ℕ} (C : ℕ) (t : TrivalentTree (MvPolynomial I F) d q) :=
  ∀ e : t.Entry, HasFormula C (t.entry e)

/-- A single table contraction on at most two summed indices grows the
weight bound by at most this factor. -/
def contractionFactor (D : ℕ) := 4 * (D+1)^2

def budget (D C h : ℕ) := contractionFactor D ^ (2*h) * C

end
end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchTriangleTable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The trivalent table of a polygon triangle -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical
namespace PlanarPatch

variable {K : Type*} [CommSemiring K]

/-- A triangle receives one pair of vertex states across each of its three
sides. Its scalar weight is the check belonging to its root edge. -/
def triangleTable {A B C : Type*} (e : A → C → K) (p : A × C) (q : A × B) (r : B × C) : K :=
  if q.1 = p.1 ∧ r.2 = p.2 ∧ r.1 = q.2 then e p.1 p.2 else 0

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchTriangulation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Completing noncrossing wires to a triangulation

A triangulation rooted at the closing polygon side splits a vertex interval
at a third corner. The maximal neighbour of the left endpoint determines a
split such that every prescribed chord belongs to one of the two intervals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

/-- The rooted dual of a triangulation, including the polygon sides as leaves. -/
inductive Triangulation : ℕ → ℕ → Type
  | side (lo : ℕ) : Triangulation lo (lo+1)
  | split {lo mid hi : ℕ} (h₁ : lo < mid) (h₂ : mid < hi)
      (left : Triangulation lo mid) (right : Triangulation mid hi) : Triangulation lo hi

namespace Triangulation

/-- Sorted vertex pairs of every rooted side, both boundary and internal. -/
def edges {lo hi : ℕ} (T : Triangulation lo hi) : Finset (ℕ × ℕ) :=
  match T with
  | .side lo => {(lo, lo+1)}
  | .split (lo := lo) (hi := hi) _ _ left right => insert (lo,hi) (left.edges ∪ right.edges)

def HasEdge {lo hi : ℕ} (T : Triangulation lo hi) (a b : ℕ) := (a,b) ∈ T.edges

@[simp] theorem side_hasEdge {lo a b : ℕ} :
    (side lo).HasEdge a b ↔ a=lo ∧ b=lo+1 := by simp [HasEdge, edges]

@[simp] theorem split_hasEdge {lo mid hi a b : ℕ} {hl : lo < mid} {hr : mid < hi}
    {l : Triangulation lo mid} {r : Triangulation mid hi} :
    (split hl hr l r).HasEdge a b ↔ (a=lo ∧ b=hi) ∨ l.HasEdge a b ∨ r.HasEdge a b := by
  simp [HasEdge, edges]

@[simp] theorem root_mem {lo hi : ℕ} (T : Triangulation lo hi) : (lo,hi) ∈ T.edges := by
  cases T <;> simp [edges]

end Triangulation

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchGluing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contracting tables across the dual tree of a triangulated patch

Each internal separator transmits the states at its two endpoints. The
trivalent triangle table enforces equality of the shared states. Contracting
the whole tree amounts to summing once over the state at each polygon vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical
namespace PlanarPatch

variable {K : Type*} [CommSemiring K]

namespace Triangulation

variable {l h : ℕ}

/-- The message on a side is a table in its two endpoint states. Vertex factors
are assigned to outgoing polygon sides and each edge factor to its root side. -/
def eval {l h : ℕ} (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, S i → K) (E : ∀ i j, S i → S j → K) : S l → S h → K :=
  match T with
  | .side i => fun x y ↦ E i (i+1) x y * U i x
  | .split (lo := i) (mid := m) (hi := j) _ _ L R =>
    fun x y ↦ E i j x y * ∑ z : S m, L.eval S U E x z * R.eval S U E z y

abbrev Interior (S : ℕ → Type*) (l h : ℕ) := (i : Set.Ioo l h) → S i.val

def splitInterior (S : ℕ → Type*) {l m h : ℕ} (hl : l < m) (hr : m < h) :
    Interior S l h ≃ S m × Interior S l m × Interior S m h where
  toFun a := (a ⟨m,hl,hr⟩,fun i ↦ a ⟨i.val,i.property.1,i.property.2.trans hr⟩,
    fun i ↦ a ⟨i.val,hl.trans i.property.1,i.property.2⟩)
  invFun v i := if h₁ : i.val < m then v.2.1 ⟨i.val,i.property.1,h₁⟩
    else if h₂ : m < i.val then v.2.2 ⟨i.val,h₂,i.property.2⟩
    else (show m = i.val by omega) ▸ v.1
  left_inv a := by
    funext ⟨i,hi⟩
    dsimp only
    split_ifs with h₁ h₂
    · rfl
    · rfl
    · have he : m = i := by omega
      subst i
      rfl
  right_inv v := by
    obtain ⟨x,y,z⟩ := v
    apply Prod.ext
    · simp
    · apply Prod.ext
      · funext i
        simp [i.property.2]
      · funext i
        simp [i.property.1, i.property.1.not_gt]

def summand {l h : ℕ} (T : Triangulation l h) (S : ℕ → Type*) (U : ∀i, S i → K)
    (E : ∀i j, S i → S j → K) : S l → S h → Interior S l h → K :=
  match T with
  | .side i => fun x y _ ↦ E i (i+1) x y * U i x
  | .split (lo := i) (hi := j) h₁ h₂ L R => fun x y a ↦
    let z := splitInterior S h₁ h₂ a
    E i j x y * (L.summand S U E x z.1 z.2.1 * R.summand S U E z.1 y z.2.2)


def polygonSplit (S : ℕ → Type*) (h : ℕ) (hh : 0 < h) :
    ((i : Fin (h+1)) → S i.val) ≃ (S 0 × S h) × Interior S 0 h where
  toFun a := ((a 0, a (Fin.last h)), fun i ↦ a ⟨i.val, by have := i.property.2; omega⟩)
  invFun z i := if hl : i.val = 0 then cast (congrArg S hl.symm) z.1.1
    else if hr : i.val = h then cast (congrArg S hr.symm) z.1.2
    else z.2 ⟨i.val, by omega, by have := i.isLt; omega⟩
  left_inv a := by
    funext ⟨i,hi⟩
    dsimp only
    split_ifs with hl hr
    · subst i; rfl
    · subst i; rfl
    · rfl
  right_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · simp [Fin.last, Nat.ne_of_gt hh]
    · funext i
      simp [Nat.ne_of_gt i.property.1, Nat.ne_of_lt i.property.2]

/-- Extend the finite independent state assignment for evaluating factors on
natural-number-labelled vertices. Only vertices in the polygon enter the product. -/
def polygonState {S : ℕ → Type*} [∀i,Nonempty (S i)] {h : ℕ}
    (a : (i : Fin (h+1)) → S i.val) (v : ℕ) : S v :=
  if hv : v < h+1 then a ⟨v,hv⟩ else Classical.choice inferInstance

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchTreeTables
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pairing the state channels of a triangulated patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch

open scoped BigOperators

/-- A channel index records the two endpoint states of an edge. -/
def statePair (A B : Type*) [Fintype A] [Fintype B] :
    Fin (Fintype.card (A × B)) ≃ A × B := (Fintype.equivFin (A × B)).symm

variable {K : Type*} [CommSemiring K]

/-- The triangle contraction table on the numbered channels of the three edges. -/
def pairingTable {A : Type*} (B : Type*) {C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (E : A → C → K) : TriTable K (Fintype.card (A × C))
      (Fintype.card (A × B)) (Fintype.card (B × C)) :=
  fun u v w ↦ triangleTable E (statePair A C u) (statePair A B v) (statePair B C w)

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchTree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordered tensor trees from a patch triangulation

Each vertex table is assigned to its outgoing side. The leaf on that side
exposes a physical port when the table has a free index. A triangle joins
its two child messages by matching the three pairs of corner states.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch

variable {K V : Type*} [CommSemiring K] {d : V → ℕ}

/-- A corner table with its incident state and at most one physical boundary leg. -/
inductive CornerTable (K : Type*) {V : Type*} (d : V → ℕ) (A : Type*)
  | scalar (table : A → K)
  | stub (v : V) (table : A → Fin (d v) → K)

namespace CornerTable

def label {A : Type*} (U : CornerTable K d A) : Option V :=
  match U with
  | .scalar _ => none
  | .stub v _ => some v

def value {A : Type*} (U : CornerTable K d A) (x : ∀ v, Fin (d v)) : A → K :=
  match U with
  | .scalar f => f
  | .stub v f => fun a ↦ f a (x v)

end CornerTable

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_BoundedPatchReplacementTerm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An ordered tensor tree for a noncrossing wiring

The triangulation sums the states at the ends of its separators. Only the
positive-width wires need an edge in the triangulation. The last corner supplies
the distinguished root stub and the other stubs appear in polygon order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical BigOperators

section

open PlanarPatch

namespace CornerReplacement

def site (n i : ℕ) : Fin (n+1) := ⟨min i n, by omega⟩

end CornerReplacement

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Comparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The squared midpoint comparison from tangent sectors

On a Euclidean sector the squared distance from a point of one boundary ray to
a fixed point of the other is a quadratic polynomial. For opposite boundary rays the
triangle inequality forces a sign on the sum of the linear coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set HyperbolicObstruction

/-- The boundary distance formula in the Euclidean sector with edge speeds
`A`, `B` and equal-parameter separation speed `c`, including degenerate sectors. -/
def QuadraticRaySectors (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a b : ℝ → X) (A B c : ℝ), a 0 = b 0 →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (a s) (a t) = |s - t| * A) →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (b s) (b t) = |s - t| * B) →
    (∀ t : ℝ, 0 ≤ t → dist (a t) (b t) = t * c) →
    ∀ T : ℝ, 0 < T → dist (a T) (b 1) ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (c ^ 2 - A ^ 2 - B ^ 2)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_PlanarPortViews
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local certificates for bounded-radius port views

The four slots at each visit are indexed by departure port number. Each occupied
slot gives the arrival port at the other end of that same wire and the view from
there. Padding unoccupied slots with `none` gives one encoding even for a vertex
of degree zero. The alphabet `A` carries the base fields and the vertex type.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E : Type*}

universe u

/-- The tree of walks of length at most `r`, including a slot for every possible
one-port continuation, including immediate reversal of the previous step. -/
def PortView (A : Type u) : ℕ → Type u
  | 0 => A
  | r + 1 => A × (Fin 4 → Option (Fin 4 × PortView A r))

namespace PortView

variable {A : Type u}

/-- Remove the final layer of a view, retaining all earlier arrival ports. -/
def truncate : (r : ℕ) → PortView A (r + 1) → PortView A r
  | 0, z => z.1
  | r + 1, z => (z.1, fun i => (z.2 i).map (fun a => (a.1, truncate r a.2)))

variable {G}
  (base : V → A)

/-- The view alphabet is finite at every fixed radius. -/
noncomputable instance instFintype [Fintype A] (r : ℕ) : Fintype (PortView A r) := by
  classical
  induction r with
  | zero => exact ‹Fintype A›
  | succ r ih =>
    letI := ih
    exact inferInstanceAs (Fintype (A × (Fin 4 → Option (Fin 4 × PortView A r))))

theorem card_succ [Fintype A] (r : ℕ) :
    Fintype.card (PortView A (r + 1)) = Fintype.card A * (4 * Fintype.card (PortView A r) + 1) ^ 4 := by
  change Fintype.card (A × (Fin 4 → Option (Fin 4 × PortView A r))) = _
  simp

/-- A polynomial bound on the base alphabet gives a polynomial bound on the
entire bounded-radius view alphabet, uniformly in the graph. -/
theorem card_le_pow [Fintype A] (r : ℕ) {d N : ℕ} (hN : 0 < N)
    (hA : Fintype.card A ≤ (2 * N) ^ d) :
    Fintype.card (PortView A r) ≤ (2 * N) ^ ((d + 12) * 5 ^ r) := by
  have htwo : 2 ≤ 2 * N := by omega
  have hone : 1 ≤ 2 * N := by omega
  induction r with
  | zero =>
    change Fintype.card A ≤ _
    exact hA.trans (pow_le_pow_right' hone (by simp))
  | succ r ih =>
    let m := (d + 12) * 5 ^ r
    have hm : d + 12 ≤ m := by
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have hslot : 4 * Fintype.card (PortView A r) + 1 ≤ (2 * N) ^ (m + 3) := by
      have hpos : 0 < (2 * N) ^ m := pow_pos (by omega) _
      calc
        _ ≤ (2 * N) ^ m * 5 := by change Fintype.card (PortView A r) ≤ (2 * N) ^ m at ih; omega
        _ ≤ (2 * N) ^ m * (2 * N) ^ 3 := by
          apply Nat.mul_le_mul_left
          exact (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left htwo 3)
        _ = _ := (pow_add ..).symm
    rw [card_succ]
    calc
      _ ≤ (2 * N) ^ d * ((2 * N) ^ (m + 3)) ^ 4 := Nat.mul_le_mul hA (Nat.pow_le_pow_left hslot 4)
      _ = (2 * N) ^ (d + (m + 3) * 4) := by rw [pow_add (2 * N) d _, pow_mul (2 * N) (m + 3) 4]
      _ ≤ _ := by
        apply pow_le_pow_right' hone
        rw [pow_succ, ← Nat.mul_assoc]
        change d + (m + 3) * 4 ≤ m * 5
        omega

end PortView
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchRounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous rounds of planar patch removal

A patch has an injective integer name list, obtained by sorting its vertex names.
In each round, select every candidate strictly preceding all *other* candidates
that meet it. The graph enters through the family of candidates on each
remaining vertex set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*}
variable (key : V ↪ ℕ)

/-- Lexicographic priority in the manuscript's patch rule. -/
def nameList (P : Finset V) : List ℕ := (P.map key).sort (· ≤ ·)

variable [DecidableEq V]

/-- The local minima in the intersection graph of the candidates. -/
def selected (C : Finset (Finset V)) : Finset (Finset V) :=
  C.filter fun P => ∀ Q ∈ C, ¬ Disjoint P Q → nameList key P ≤ nameList key Q

@[simp] theorem mem_selected {P : Finset V} {C : Finset (Finset V)} :
    P ∈ selected key C ↔
      P ∈ C ∧ ∀ Q ∈ C, ¬ Disjoint P Q → nameList key P ≤ nameList key Q :=
  Finset.mem_filter

variable (candidates : Finset V → Finset (Finset V))

/-- The patches chosen on the induced graph on the remaining vertices. -/
def roundSelected (R : Finset V) : Finset (Finset V) := selected key (candidates R)

/-- Delete the union of the selected patches simultaneously. -/
def nextRemaining (R : Finset V) : Finset V := R \ (roundSelected key candidates R).biUnion id

/-- The vertices present after the first `t` rounds. -/
def residual (R : Finset V) : ℕ → Finset V
  | 0 => R
  | t + 1 => nextRemaining key candidates (residual R t)

@[simp] theorem residual_zero (R : Finset V) : residual key candidates R 0 = R := rfl

@[simp] theorem residual_succ (R : Finset V) (t : ℕ) :
    residual key candidates R (t + 1) = nextRemaining key candidates (residual key candidates R t) :=
  rfl

/-- The chronologically ordered families of simultaneously removed patches. -/
def patchRounds (R : Finset V) : ℕ → List (Finset (Finset V))
  | 0 => []
  | t + 1 => roundSelected key candidates R :: patchRounds (nextRemaining key candidates R) t

@[simp] theorem length_patchRounds (R : Finset V) (n : ℕ) : (patchRounds key candidates R n).length = n := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih => simp [patchRounds, ih]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchCertificates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vertex certificates for simultaneous planar patch removal

Each vertex reports its one-based removal round and the least vertex name of
its patch. In round `t + 1` the verifier uses all vertices reporting a round
strictly greater than `t`. The checks force these reported residual sets to
coincide with the true residuals, even before exhaustion is known.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*} [DecidableEq V]
variable (key : V ↪ ℕ) (candidates : Finset V → Finset (Finset V))

/-- The label carried by all vertices removed in a given patch. -/
def leastName (P : Finset V) : ℕ :=
  if h : P.Nonempty then (P.map key).min' (h.map) else 0

/-- The vertex set that the reported removal times give after `t` rounds. -/
def reportedRemaining (R : Finset V) (record : V → ℕ × ℕ) (t : ℕ) : Finset V :=
  R.filter fun v => t < (record v).1

/-- A vertex performs its membership and minimum-name checks in each round up
to and including the round it reports. -/
def RecordsValid (R : Finset V) (N : ℕ) (record : V → ℕ × ℕ) : Prop :=
  (∀ v ∈ R, 0 < (record v).1 ∧ (record v).1 ≤ N) ∧
  ∀ v ∈ R, ∀ t < (record v).1,
    let B := roundSelected key candidates (reportedRemaining R record t)
    ((record v).1 = t + 1 ↔ ∃ P ∈ B, v ∈ P) ∧
      ∀ P ∈ B, v ∈ P → (record v).2 = leastName key P

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchPartition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing connected patches with small edge boundary

Edges carry distinct identifiers, allowing parallel edges and loops. Boundaries
count identifiers, with both orientations admitted. The existence of candidates
in induced subgraphs is the input supplied by the planar separator argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*}

variable [DecidableEq V] [Fintype E]

/-- Edges leaving a patch in the graph induced by the remaining vertices. -/
def boundary (tail head : E → V) (R P : Finset V) : Finset E :=
  Finset.univ.filter fun e =>
    (tail e ∈ P ∧ head e ∈ R \ P) ∨ (head e ∈ P ∧ tail e ∈ R \ P)

/-- The edges induced by `R` whose endpoints lie in distinct partition blocks. -/
noncomputable def crossing (tail head : E → V) (R : Finset V)
    (blocks : Finset (Finset V)) : Finset E := by
  classical
  exact Finset.univ.filter fun e =>
    tail e ∈ R ∧ head e ∈ R ∧ ¬ ∃ P ∈ blocks, tail e ∈ P ∧ head e ∈ P

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchLocality
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Locality of planar patch selection

The boundary tests inspect both endpoints of every incident edge, including
edges with the same endpoints. A radius of `2 * K + 1` therefore suffices to
decide whether a specified patch containing the root is selected in a round.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*} {tail head : E → V}

/-- Agreement of two purported remaining vertex sets on a closed graph ball. -/
def AgreeOnBall (G : SimpleGraph V) (x : V) (n : ℕ) (R S : Finset V) : Prop :=
  ∀ y, G.edist x y ≤ n → (y ∈ R ↔ y ∈ S)

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchAveraging
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Boundary averaging after planar separator deletions

In the proof of the map-labels lemma, the components left after deleting
vertices have total edge boundary at most four times the number of deletions.
Each boundary edge joins a unique surviving component to a deleted vertex.
Parallel edges are counted separately through their identifiers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- The edge identifiers incident to a vertex, ignoring their orientation. -/
def incidentEdges (tail head : E → V) (v : V) : Finset E :=
  univ.filter fun e => tail e = v ∨ head e = v

/-- Membership of a surviving block is constant across every surviving edge. -/
def EdgeClosed (tail head : E → V) (S P : Finset V) : Prop :=
  ∀ e, tail e ∈ S → head e ∈ S → (tail e ∈ P ↔ head e ∈ P)

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarSeparatorCharge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging balanced separators to vertices

The planar separator theorem supplies a hereditary bound on the size of a vertex
separator. Splitting at that separator recursively until all components are small
deletes a uniformly small fraction of the vertices. The argument applies to any
finite induced subgraph satisfying the same separator bound.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

universe u

variable {V : Type*} [DecidableEq V]

/-- The connected components of a finite induced subgraph, as vertex sets. -/
structure ComponentPieces (G : SimpleGraph V) (T : Finset V) (blocks : Finset (Finset V)) : Prop where
  subset : ∀ P ∈ blocks, P ⊆ T
  cover : ∀ x ∈ T, ∃ P ∈ blocks, x ∈ P
  disjoint : (blocks : Set (Finset V)).PairwiseDisjoint id
  closed : ∀ P ∈ blocks, ∀ x ∈ P, ∀ y ∈ T, G.Adj x y → y ∈ P
  connected : ∀ P ∈ blocks, (G.induce (P : Set V)).Connected

/-- Every nonempty induced subgraph has a square-root separator whose remaining
components have size at most two thirds of the original size. -/
def BalancedSeparators (G : SimpleGraph V) (S : Finset V) (c : ℝ) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ D ⊆ T, ∃ blocks, ComponentPieces G (T \ D) blocks ∧
    (D.card : ℝ) ≤ c * Real.sqrt T.card ∧ ∀ P ∈ blocks, 3 * P.card ≤ 2 * T.card

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarTreeTotals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Certifying totals and preorder labels by parent and child equations

A parent map with strictly decreasing depth at every nonroot gives two
well-founded recursions. Totals are computed from the leaves upward and
preorder labels from the root downward. The root's total counts the
contribution of each vertex exactly once.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Children of a vertex exclude the root regardless of its stored parent. -/
def treeChildren (r : V) (parent : V → V) (v : V) : Finset V :=
  univ.filter fun w => w ≠ r ∧ parent w = v

/-- Each reported subtree total is the local contribution plus the child totals. -/
def SubtreeTotals (r : V) (parent : V → V) (weight total : V → ℕ) : Prop :=
  ∀ v, total v = weight v + ∑ w ∈ treeChildren r parent v, total w

/-- Summing the equations charges every nonroot total once at its parent.
Cancellation leaves exactly the root total. -/
theorem root_total_eq_sum {r : V} {parent : V → V} {weight total : V → ℕ}
    (ht : SubtreeTotals r parent weight total) : total r = ∑ v, weight v := by
  have hchildren (v : V) : treeChildren r parent v = (univ.erase r).filter (parent · = v) := by
    ext w
    simp [treeChildren]
  have h := congrArg (fun t : V → ℕ => ∑ v, t v) (funext ht)
  change ∑ v, total v = ∑ v, (weight v + ∑ w ∈ treeChildren r parent v, total w) at h
  simp only [sum_add_distrib, hchildren, sum_fiberwise] at h
  have := sum_erase_add univ total (mem_univ r)
  omega

/-- Unit local contributions count the vertices at the root. -/
theorem root_subtreeSize_eq_card {r : V} {parent : V → V} {size : V → ℕ}
    (hs : SubtreeTotals r parent (fun _ => 1) size) : size r = Fintype.card V := by
  simpa using root_total_eq_sum hs

/-- The root is numbered one. Each child's name skips the parent and all
subtrees at earlier parent-side slots. -/
def PreorderNames (r : V) (parent : V → V) (slot size name : V → ℕ) : Prop :=
  name r = 1 ∧ ∀ w, w ≠ r → name w = name (parent w) + 1 +
    ∑ u ∈ (treeChildren r parent (parent w)).filter (fun u => slot u < slot w), size u

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarCertificateCounts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounds for the subtree counts in a planar map certificate

Every child contributes its entire count to its parent. At the root, summing
the local counts groups each wire by its tail and each marked dart by its
incident vertex. This keeps parallel wires and the two ports of a loop distinct.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {r : V} {parent : V → V} {depth weight total : V → ℕ}

/-- Nonnegative subtree totals increase along every parent edge. -/
theorem subtreeTotal_le_parent (ht : SubtreeTotals r parent weight total) {v : V} (hv : v ≠ r) :
    total v ≤ total (parent v) := by
  have hmem : v ∈ treeChildren r parent (parent v) := by simp [treeChildren, hv]
  calc
    total v ≤ ∑ w ∈ treeChildren r parent (parent v), total w :=
      single_le_sum (fun _ _ => Nat.zero_le _) hmem
    _ ≤ total (parent v) := by rw [ht (parent v)]; omega

/-- Following decreasing depths to the root bounds every accepted count. -/
theorem subtreeTotal_le_root (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent weight total) (v : V) : total v ≤ total r := by
  induction v using (measure depth).wf.induction with
  | h v ih =>
    by_cases hv : v = r
    · exact hv ▸ le_rfl
    · exact (subtreeTotal_le_parent ht hv).trans (ih _ (hd v hv))

theorem subtreeSize_le_card (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (fun _ => 1) total) (v : V) : total v ≤ Fintype.card V :=
  (subtreeTotal_le_root hd ht v).trans_eq (root_subtreeSize_eq_card ht)

variable {A E : Type*} {s : Finset A} {owner : A → V}

/-- Assigning each object to one owner counts exactly the selected objects at the root. -/
theorem rootTotal_eq_card_fibers
    (ht : SubtreeTotals r parent (fun v => (s.filter (fun a => owner a = v)).card) total) :
    total r = s.card :=
  (root_total_eq_sum ht).trans (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarFace_PlanarFaceCertificate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certificates for the face permutation of a planar map

Order the ports by vertex name and port number. Each port reports the least
port on its face cycle and the forward distance to that port. The local
successor equations force both reports. Counting one minimum per orbit
recovers the face count in the Euler test.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarFace

open Equiv Equiv.Perm

variable {D : Type*} [LinearOrder D] [Fintype D] (φ : Perm D)

/-- Ports visited on the face through `d`. -/
def orbit (d : D) : Finset D := Finset.univ.filter (φ.SameCycle d)

@[simp] theorem mem_orbit {d e : D} : e ∈ orbit φ d ↔ φ.SameCycle d e := by
  simp [orbit]

theorem self_mem_orbit (d : D) : d ∈ orbit φ d := (mem_orbit φ).2 .rfl

/-- True least port on the directed face cycle. -/
def leastPort (d : D) : D := (orbit φ d).min' ⟨d, self_mem_orbit φ d⟩

theorem sameCycle_leastPort (d : D) : φ.SameCycle d (leastPort φ d) :=
  (mem_orbit φ).1 (Finset.min'_mem ..)

theorem leastPort_le {d e : D} (h : φ.SameCycle d e) : leastPort φ d ≤ e :=
  Finset.min'_le _ _ ((mem_orbit φ).2 h)

theorem leastPort_congr {d e : D} (h : φ.SameCycle d e) : leastPort φ d = leastPort φ e :=
  le_antisymm (leastPort_le φ (h.trans (sameCycle_leastPort φ e)))
    (leastPort_le φ (h.symm.trans (sameCycle_leastPort φ d)))

@[simp] theorem leastPort_apply (d : D) : leastPort φ (φ d) = leastPort φ d :=
  leastPort_congr φ SameCycle.rfl.apply_left

/-- The number of forward steps to the first visit to the least port. -/
def forwardDistance (d : D) : ℕ := Nat.find (sameCycle_leastPort φ d).exists_nat_pow_eq

theorem forwardDistance_hits (d : D) : (φ ^ forwardDistance φ d) d = leastPort φ d :=
  Nat.find_spec (sameCycle_leastPort φ d).exists_nat_pow_eq

theorem forwardDistance_le {d : D} {k : ℕ} (h : (φ ^ k) d = leastPort φ d) :
    forwardDistance φ d ≤ k := Nat.find_min' _ h

theorem forwardDistance_zero_iff {d : D} : forwardDistance φ d = 0 ↔ leastPort φ d = d := by
  constructor
  · intro h
    have hf := forwardDistance_hits φ d
    simpa [h] using hf.symm
  · intro h
    exact Nat.eq_zero_of_le_zero (forwardDistance_le φ (k := 0) (by simpa using h.symm))

theorem forwardDistance_succ {d : D} (h : leastPort φ d ≠ d) :
    forwardDistance φ d = forwardDistance φ (φ d) + 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt (forwardDistance_zero_iff φ).1 h)
  have hhit := forwardDistance_hits φ d
  rw [hk, pow_succ, mul_apply, ← leastPort_apply φ d] at hhit
  have h₁ := forwardDistance_le φ hhit
  have h₂ := forwardDistance_hits φ (φ d)
  rw [leastPort_apply, ← mul_apply, ← pow_succ] at h₂
  have h₃ := forwardDistance_le φ h₂
  omega

theorem forwardDistance_lt_card (d : D) : forwardDistance φ d < Fintype.card D := by
  have hcycle : φ.IsCycleOn (orbit φ d) := by
    constructor
    · refine ⟨fun x hx => (mem_orbit φ).2 ((mem_orbit φ).1 hx).apply_right,
        φ.injective.injOn, ?_⟩
      exact fun y hy => ⟨φ.symm y, (mem_orbit φ).2 ((mem_orbit φ).1 hy).symm_apply_right,
        φ.apply_symm_apply y⟩
    · exact fun _ hx _ hy => ((mem_orbit φ).1 hx).symm.trans ((mem_orbit φ).1 hy)
  have hm := (mem_orbit φ).2 (sameCycle_leastPort φ d)
  obtain ⟨k, hk, hhit⟩ := hcycle.exists_pow_eq (self_mem_orbit φ d) hm
  exact lt_of_le_of_lt (forwardDistance_le φ hhit) (hk.trans_le (Finset.card_le_univ _))

variable {φ} {record : D → D × ℕ}

variable (φ)

/-- Ports witnessing one face each. -/
def minima : Finset D := Finset.univ.filter fun d => leastPort φ d = d

@[simp] theorem mem_minima {d : D} : d ∈ minima φ ↔ leastPort φ d = d := by simp [minima]

/-- The least ports are in bijection with the cycles, including one-port cycles. -/
def classEquivMinima : Quotient (SameCycle.setoid φ) ≃ ↥(minima φ) where
  toFun := Quotient.lift (fun d => ⟨leastPort φ d,
    (mem_minima φ).2 (leastPort_congr φ (sameCycle_leastPort φ d).symm)⟩)
    (fun _ _ h => Subtype.ext (leastPort_congr φ h))
  invFun d := Quotient.mk _ d.val
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | h d => exact Quotient.sound (sameCycle_leastPort φ d).symm
  right_inv d := Subtype.ext ((mem_minima φ).1 d.property)

/-- The reported face count uses the single exterior face for an edgeless,
one-vertex connected map. -/
def faceCount (record : D → D × ℕ) : ℕ :=
  if Fintype.card D = 0 then 1 else (Finset.univ.filter fun d => (record d).1 = d).card

end PlanarFace

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarCertSize_PlanarCertificateSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Size of the base fields in the map certificate

The base data at each vertex consist of its type, eight integers, and three
integers for each of its four port positions. The port positions beyond its
degree have fixed zero fields. Counting all possible padded records gives an
upper bound on the number of base labels even before the local tests run.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarCertSize

open PlanarPatch

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The patch name is a vertex name or the fixed zero for unused fields. -/
theorem leastName_le (key : V ↪ ℕ) {N : ℕ} (hk : ∀ v, key v ≤ N) (P : Finset V) :
    leastName key P ≤ N := by
  by_cases hp : P.Nonempty
  · obtain ⟨v,hv⟩ := hp.exists_mem
    simpa [leastName, hp] using
      (Finset.min'_le (P.map key) (key v) (Finset.mem_map.mpr ⟨v,hv,rfl⟩)).trans (hk v)
  · simp [leastName, hp]

omit [Fintype V] [Fintype E] in
/-- Both integers in an accepted partition report are at most the vertex cap. -/
theorem patchRecord_le (key : V ↪ ℕ) (C : Finset V → Finset (Finset V))
    {N : ℕ} {R : Finset V} {rec : V → ℕ × ℕ} (hk : ∀ v, key v ≤ N)
    (hc : RecordsValid key C R N rec) {v : V} (hv : v ∈ R) :
    (rec v).1 ≤ N ∧ (rec v).2 ≤ N := by
  have hpos := (hc.1 v hv).1
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hcheck := hc.2 v hv t (by omega)
  obtain ⟨P, hP, hin⟩ := hcheck.1.mp ht
  exact ⟨(hc.1 v hv).2, (hcheck.2 P hP hin).trans_le (leastName_le key hk P)⟩

end PlanarCertSize

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarSlotIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Intervals of ordered slots

Ordering a finite collection by distinct natural-number slots, and assigning a
length to each slot, partitions the positions strictly below the total length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

/-- Each position in the concatenation lies in the interval of a slot. -/
theorem exists_slot_interval {V : Type*} (s : Finset V) (slot size : V → ℕ)
    (hinj : Set.InjOn slot ↑s) {k : ℕ} (hk : k < ∑ w ∈ s, size w) :
    ∃ w ∈ s, (∑ u ∈ s.filter (fun u => slot u < slot w), size u) ≤ k ∧
      k < (∑ u ∈ s.filter (fun u => slot u < slot w), size u) + size w := by
  classical
  let before (n : ℕ) := ∑ u ∈ s.filter (fun u => slot u < n), size u
  have hbound : ∃ n, k < before n := by
    refine ⟨s.sup slot + 1, ?_⟩
    have hall : s.filter (fun u => slot u < s.sup slot + 1) = s :=
      Finset.filter_true_of_mem (fun u hu => Nat.lt_succ_of_le (Finset.le_sup (f := slot) hu))
    change k < ∑ u ∈ s.filter (fun u => slot u < s.sup slot + 1), size u
    rw [hall]
    exact hk
  have hlast := Nat.find_spec hbound
  cases hcut : Nat.find hbound with
  | zero =>
    simp [hcut, before] at hlast
  | succ i =>
    rw [hcut] at hlast
    have hfirst : before i ≤ k := Nat.le_of_not_lt
      (Nat.find_min hbound (show i < Nat.find hbound by omega))
    have hex : ∃ w ∈ s, slot w = i := by
      by_contra! hn
      have hsame : s.filter (fun u => slot u < i + 1) = s.filter (fun u => slot u < i) := by
        ext u
        simp only [Finset.mem_filter]
        exact and_congr_right fun hu => by
          have := hn u hu
          omega
      refine (Nat.not_lt_of_ge hfirst) ?_
      change k < ∑ u ∈ s.filter (fun u => slot u < i), size u
      rw [← hsame]
      exact hlast
    obtain ⟨w, hw, hslot⟩ := hex
    refine ⟨w, hw, hslot ▸ hfirst, ?_⟩
    have hsplit : s.filter (fun u => slot u < i + 1) =
        insert w (s.filter (fun u => slot u < i)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hu, hle⟩
        by_cases heq : slot u = i
        · exact Or.inl (hinj hu hw (heq.trans hslot.symm))
        · exact Or.inr ⟨hu, by omega⟩
      · rintro (rfl | ⟨hu, hlt⟩)
        · exact ⟨hw, by omega⟩
        · exact ⟨hu, by omega⟩
    rw [hslot]
    have h2 : k < ∑ u ∈ insert w (s.filter (fun u => slot u < i)), size u := by
      rw [← hsplit]
      exact hlast
    rw [Finset.sum_insert (by simp [hslot])] at h2
    omega

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPreorderIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preorder names from the local tree equations

Starting at a vertex's preorder name, the next positions run through the
consecutive intervals belonging to its children, in increasing port order.
At the root these intervals together with the root position fill the entire
range of vertex names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (root : V) (parent : V → V) (slot size name : V → ℕ)
    (hslot : ∀ v, Set.InjOn slot ↑(treeChildren root parent v))
    (hsize : ∀ v, size v = 1 + ∑ w ∈ treeChildren root parent v, size w)
    (hrootSize : size root = Fintype.card V) (hrootName : name root = 1)
    (hname : ∀ w, w ≠ root → name w = name (parent w) + 1 +
      ∑ u ∈ (treeChildren root parent (parent w)).filter (fun u => slot u < slot w), size u)

include hslot hsize hrootSize hrootName hname

/-- The names form the entire interval from one to the number of vertices. -/
theorem preorderName_image_eq :
    Finset.univ.image name = Finset.Ico 1 (1 + Fintype.card V) := by
  classical
  have cover (v : V) : ∀ k < size v, ∃ x, name x = name v + k := by
    induction v using (measure size).wf.induction with
    | h v ih =>
      intro k hk
      cases k with
      | zero => exact ⟨v, by simp⟩
      | succ k =>
        have hs := hsize v
        have hk' : k < ∑ w ∈ treeChildren root parent v, size w := by omega
        obtain ⟨w, hw, hleft, hright⟩ :=
          exists_slot_interval _ slot size (hslot v) hk'
        have hw' : w ≠ root ∧ parent w = v := (Finset.mem_filter.mp hw).2
        have hle := Finset.single_le_sum (f := size) (fun _ _ => Nat.zero_le _) hw
        have hlt : size w < size v := by omega
        let offset := ∑ u ∈ (treeChildren root parent v).filter (fun u => slot u < slot w), size u
        change offset ≤ k at hleft
        change k < offset + size w at hright
        have hn : name w = name v + 1 + offset := by simpa only [hw'.2] using hname w hw'.1
        obtain ⟨x, hx⟩ := ih w hlt (k - offset) (by omega)
        exact ⟨x, by omega⟩
  have sub : Finset.Ico 1 (1 + Fintype.card V) ⊆ Finset.univ.image name := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    obtain ⟨x, hx⟩ := cover root (j - 1) (by omega)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by omega⟩
  apply (Finset.eq_of_subset_of_card_le sub ?_).symm
  simpa using (Finset.card_image_le (s := Finset.univ) (f := name))

/-- The local preorder numbering equations give an injective vertex name. -/
theorem preorderName_injective : Function.Injective name := by
  have himg := preorderName_image_eq root parent slot size name hslot hsize hrootSize hrootName hname
  have injOn := Finset.injOn_of_card_image_eq (s := Finset.univ) (f := name)
    (by rw [himg]; simp)
  exact fun _ _ h => injOn (Finset.mem_univ _) (Finset.mem_univ _) h

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarNamingCertificates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unique locally certified vertex names

These are the tree-based records in the proof of the map-labels lemma. The
numbered ports determine the parent map from reported distances alone, so
the size and preorder tests can use the children recognized at each vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*}
  (r : V)

variable [Fintype V] [DecidableEq V]

/-- The integers each vertex supplies to the tree tests. -/
structure TreeNameRecord (V : Type*) where
  distance : V → ℕ
  size : V → ℕ
  name : V → ℕ

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_CompleteMapLabelsCore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical records for rooted, numbered maps

The root-size and Euler checks use the very same tree as the preorder
certificate. Face minima are ordered by the certified names and the
actual port numbers. The patch records are indexed by those names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.RootedMap

open PlanarPatch PlanarCertSize
universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]

/-- All fields before replacing the face-minimum dart by its two integer coordinates. -/
@[ext] structure Certificate (V E : Type*) extends TreeNameRecord V where
  face : E × Bool → (E × Bool) × ℕ
  edges : V → ℕ
  faces : V → ℕ
  patch : V → ℕ × ℕ

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_CompleteMapLabelsPartition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the canonical partition from the vertex labels

Taking the fiber of a reported patch name recovers the entire selected patch.
In particular each crossing edge is counted exactly as in the partition
inequality, including when different wires have the same pair of endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.RootedMap

open PlanarPatch Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {N K : ℕ}
  {ε : ℝ}
  {c : Certificate V E}

/-- The partition specified by the label's minimum-name coordinate. -/
def patchFiber (id : V → ℕ) (v : V) : Finset V :=
  univ.filter (fun x => id x = id v)

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_ContractSum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contraction of a block direct sum -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

universe v
variable {I : Type*}

abbrev extendIndex {L : Option I → Type v} (b : L none) (a : ∀ i, L (some i)) :
    ∀ j, L j := Equiv.piOptionEquivProd.symm (b, a)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_ZariskiCurve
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

theorem subset_affineZariskiClosure (S : Set (ι → K)) : S ⊆ affineZariskiClosure S :=
  fun x hx _ hp ↦ hp x hx

@[simp] theorem affineZariskiClosure_idem (S : Set (ι → K)) :
    affineZariskiClosure (affineZariskiClosure S) = affineZariskiClosure S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_affineZariskiClosure _)

/-- Substitution into a polynomial equation transports vanishing along any
polynomial map of affine coordinate spaces. -/
theorem mapsTo_affineZariskiClosure_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (affineZariskiClosure S)
      (affineZariskiClosure T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)

/-- Fixed coordinate scalings preserving a set also preserve its closure. -/
theorem mapsTo_affineZariskiClosure_of_mul (s : ι → K) {S : Set (ι → K)}
    (hs : Set.MapsTo (fun x i ↦ s i * x i) S S) :
    Set.MapsTo (fun x i ↦ s i * x i) (affineZariskiClosure S) (affineZariskiClosure S) := by
  let f (i : ι) : MvPolynomial ι K := MvPolynomial.C (s i) * MvPolynomial.X i
  have heval (x : ι → K) (i : ι) : MvPolynomial.eval x (f i) = s i * x i := by simp [f]
  simpa only [heval] using mapsTo_affineZariskiClosure_of_polynomial f (S := S) (T := S)
    (by simpa only [heval] using hs)

/-- A polynomial curve contained in `S` away from zero specializes to a point
of its Zariski closure. This also applies to curves arising from local Laurent
weights when their total exponents on the support are nonnegative. -/
theorem polynomialCurve_zero_mem_affineZariskiClosure [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ affineZariskiClosure S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PowerSpan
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

/-- Every linear subspace of a finite-dimensional coordinate space is affine
Zariski closed. -/
theorem affineZariskiClosure_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    affineZariskiClosure (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_affineZariskiClosure _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_GroupedPower
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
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

/-- The value of the grouped tensor power in the tensor semiring. -/
theorem ofRaw_groupedPower (n : ℕ) (T : (∀ i, A i) → K) :
    ofRaw (I := I) (K := K) ⟨fun i ↦ Fin n → A i, fun _ ↦ inferInstance, groupedPower n T⟩ =
      ofRaw (⟨A, inferInstance, T⟩ : Raw I K) ^ n := by
  classical
  induction n with
  | zero =>
    rw [pow_zero]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i ↦ Equiv.equivPUnit (Fin 0 → A i))
    intro x
    change ∏ j : Fin 0, T (fun i ↦ x i j) = 1
    simp
  | succ n ih =>
    rw [pow_succ', ← ih, ← ofRaw_mul]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i ↦ (Fin.consEquiv (fun _ : Fin (n + 1) ↦ A i)).symm)
    intro x
    exact Fin.prod_univ_succ (fun j ↦ T (fun i ↦ x i j))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_CrossingWireClass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The crossing as a product of ordinary wires

The coefficient tensor with equality constraints on the diameters is the
tensor product, in the semiring of marked-site tensors, of those diameter
wires. Thus every normalized spectral point evaluates it as their product.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Group local coordinates of finitely many, possibly different, factors. -/
def Raw.finProduct {n : ℕ} (T : Fin n → Raw.{v} I K) : Raw.{v} I K :=
  ⟨fun i => ∀ j, (T j).Leg i, fun _ => inferInstance,
    fun x => ∏ j, (T j).coeff (fun i => x i j)⟩

end SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_DiagonalProduct
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restriction and multiplication of common-label diagonals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped BigOperators Classical

universe v
variable {I K : Type*} {α β : Type v} [Fintype I] [CommSemiring K]

namespace Raw

/-- A diagonal coefficient is one when all sites agree with the fixed site. -/
theorem diagonal_coeff_at (i₀ : I) [Fintype α] (x : I → α) :
    (diagonal I K α).coeff x = if ∀ i, x i = x i₀ then 1 else 0 := by
  classical
  simp only [diagonal]
  rw [Finset.sum_eq_single (x i₀)]
  · simp [funext_iff]
  · intro b _ hb
    apply ite_eq_right
    intro hx
    exact hb (congrFun hx i₀).symm
  · simp

/-- Tensor multiplication pairs the two independent common labels. -/
theorem diagonal_product_equivalent [Nonempty I] [Fintype α] [Fintype β] :
    ((diagonal I K α).mul (diagonal I K β)).Equivalent (diagonal I K (α × β)) := by
  classical
  let i₀ : I := Classical.choice inferInstance
  apply reindex_equivalent (X := (diagonal I K α).mul (diagonal I K β))
    (Y := diagonal I K (α × β)) (fun _ => Equiv.refl _)
  intro (x : I → α × β)
  change (diagonal I K α).coeff (fun i => (x i).1) *
    (diagonal I K β).coeff (fun i => (x i).2) = (diagonal I K (α × β)).coeff x
  simp only [diagonal_coeff_at i₀, Prod.ext_iff, forall_and,
    ← ite_and, ite_mul, one_mul, zero_mul]

end Raw
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_IncrementDegeneration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local diagonal specializations for the common-label increment

After coefficient extraction, the surviving coordinates satisfy an integer
equation. Two successive local rescalings, with Laurent powers allowed at
the individual sites, give polynomial curves on this support. Their final
value at zero is the coefficient of the product of two independent diagonals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

theorem exists_weight_polynomial (F : Type*) [Field F]
    (S T : Prop) [Decidable S] [Decidable T] (e : ℤ) (hne : S → 0 ≤ e)
    (hz : S ∧ e = 0 ↔ T) :
    ∃ P : F[X], (∀ t : F, t ≠ 0 → P.eval t = (if S then 1 else 0) * t ^ e) ∧
      P.eval 0 = if T then 1 else 0 := by
  by_cases hS : S
  · refine ⟨X ^ e.toNat, ?_, ?_⟩
    · intro t _
      simp only [eval_X_pow, hS, ite_true, if_true, one_mul]
      rw [← zpow_natCast, Int.toNat_of_nonneg (hne hS)]
    · by_cases he : e = 0
      · simp [he, hz.mp ⟨hS, he⟩]
      · have he' : e.toNat ≠ 0 := by have := hne hS; omega
        have hT : ¬T := fun h ↦ he (hz.mpr h).2
        simp [zero_pow he', hT]
  · have hT : ¬T := fun h ↦ hS (hz.mpr h).1
    exact ⟨0, by simp [hS], by simp [hT]⟩

theorem zpow_sum_eq_prod {F ι : Type*} [Field F] (t : F) (ht : t ≠ 0)
    (s : Finset ι) (w : ι → ℤ) : t ^ (∑ j ∈ s, w j) = ∏ j ∈ s, t ^ w j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj, zpow_add₀ ht, ih]

/-- The first polynomial path uses the local rescalings at the new site, at
site 1 and at the remaining sites, respectively. Its fiber at zero enforces
`g = h` and the averaging equation on the old intersection. -/
theorem firstDiagonalSpecialization (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    (g h a : ℤ) (v : ι → ℤ) :
    ∃ P : F[X],
      (∀ t : F, t ≠ 0 → P.eval t =
        (if g = h + ∑ j, v j - Fintype.card ι * a then 1 else 0) *
          (t ^ (g ^ 2) * t ^ (-h ^ 2 + 2 * h * (Fintype.card ι * a)) *
            ∏ j, t ^ (-(2 * h * v j)))) ∧
      P.eval 0 = if g = h ∧ ∑ j, v j = Fintype.card ι * a then 1 else 0 := by
  let e := g ^ 2 + (-h ^ 2 + 2 * h * (Fintype.card ι * a)) + ∑ j, -(2 * h * v j)
  have hweight (hs : g = h + ∑ j, v j - Fintype.card ι * a) : e = (g - h) ^ 2 :=
    firstWeight_eq_sq g h a v hs
  obtain ⟨P, hP, hP₀⟩ := exists_weight_polynomial F
    (g = h + ∑ j, v j - Fintype.card ι * a)
    (g = h ∧ ∑ j, v j = Fintype.card ι * a) e
    (fun hs ↦ hweight hs ▸ sq_nonneg _) (by
      constructor
      · rintro ⟨hs, he⟩
        obtain heq := (firstWeight_eq_zero_iff g h a v hs).mp he
        exact ⟨heq, by linarith⟩
      · rintro ⟨heq, hc⟩
        have hs : g = h + ∑ j, v j - Fintype.card ι * a := by rw [hc, add_sub_cancel_right, heq]
        exact ⟨hs, (firstWeight_eq_zero_iff g h a v hs).mpr heq⟩)
  refine ⟨P, fun t ht ↦ ?_, hP₀⟩
  rw [hP t ht]
  simp only [e, zpow_add₀ ht, zpow_sum_eq_prod t ht]

/-- On the first special fiber, a second local rescaling specializes to the
product of the common `h`-label diagonal and the independent common `a`-label
diagonal. Each listed power is local to a single site. -/
theorem secondDiagonalSpecialization (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    (g h a : ℤ) (v : ι → ℤ) [Decidable (∀ j, v j = a)] :
    ∃ P : F[X],
      (∀ t : F, t ≠ 0 → P.eval t =
        (if g = h ∧ ∑ j, v j = Fintype.card ι * a then 1 else 0) *
          (t ^ (-(Fintype.card ι : ℤ) * a ^ 2) * ∏ j, t ^ (v j ^ 2))) ∧
      P.eval 0 = if g = h ∧ ∀ j, v j = a then 1 else 0 := by
  let e := -(Fintype.card ι : ℤ) * a ^ 2 + ∑ j, v j ^ 2
  have hweight (hc : ∑ j, v j = Fintype.card ι * a) : e = ∑ j, (v j - a) ^ 2 := by
    rw [← secondWeight_eq_sum_sq a v hc]
    dsimp [e]
    ring
  obtain ⟨P, hP, hP₀⟩ := exists_weight_polynomial F
    (g = h ∧ ∑ j, v j = Fintype.card ι * a) (g = h ∧ ∀ j, v j = a) e
    (fun hs ↦ hweight hs.2 ▸ Finset.sum_nonneg (fun j _ ↦ sq_nonneg _)) (by
      constructor
      · rintro ⟨⟨hg, hc⟩, he⟩
        refine ⟨hg, ?_⟩
        rw [hweight hc, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)] at he
        simpa [sub_eq_zero] using he
      · rintro ⟨hg, hv⟩
        have hc : ∑ j, v j = Fintype.card ι * a := by simp [hv]
        exact ⟨⟨hg, hc⟩, by simp [hweight hc, hv]⟩)
  refine ⟨P, fun t ht ↦ ?_, hP₀⟩
  rw [hP t ht]
  simp only [e, zpow_add₀ ht, zpow_sum_eq_prod t ht]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_InterpolationSupport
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

theorem complement_sum_add (v : Fin k → Fin q) :
    (∑ j, (q - 1 - (v j).val)) + (∑ j, (v j).val) = k * (q - 1) := by
  rw [← Finset.sum_add_distrib]
  have h (j : Fin k) : q - 1 - (v j).val + (v j).val = q - 1 := by
    have := (v j).isLt
    omega
  simp [h]

/-- Extracting the coefficient at degree `(k + 1) * (q - 1)` selects the
specified integer equation independently of the characteristic of the field. -/
theorem supportExponent_eq_iff (h g a : Fin q) (v : Fin k → Fin q) :
    supportExponent h g a v = (k + 1) * (q - 1) ↔
      (g.val : ℤ) = h.val + (∑ j, ((v j).val : ℤ)) - (k : ℤ) * a.val := by
  rw [eq_sub_iff_add_eq]
  have heq : ((g.val + k * a.val : ℕ) : ℤ) = (g.val : ℤ) + (k : ℤ) * a.val := by
    norm_cast
  have hsum : ((h.val + ∑ j, (v j).val : ℕ) : ℤ) = (h.val : ℤ) + ∑ j, ((v j).val : ℤ) := by
    norm_cast
  rw [← heq, ← hsum, Nat.cast_inj]
  have hcomp := complement_sum_add v
  have hh := h.isLt
  simp only [supportExponent, Nat.add_mul, Nat.one_mul]
  omega

/-- The degree bound gives `2 * (k + 1) * (q - 1) + 1` evaluation points. -/
theorem supportExponent_le (h g a : Fin q) (v : Fin k → Fin q) :
    supportExponent h g a v ≤ 2 * (k + 1) * (q - 1) := by
  have ha : a.val ≤ q - 1 := by have := a.isLt; omega
  have hg : g.val ≤ q - 1 := by have := g.isLt; omega
  have hmul := Nat.mul_le_mul_left k ha
  have hcomp := complement_sum_add v
  rw [supportExponent, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  omega

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Interpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation for the common-label restriction

The coefficient of a prescribed monomial of degree at most `D` is a linear
combination of evaluations at `D + 1` distinct field elements. Applying this
to the monomial obtained by multiplying the local label weights gives a
restriction from a diagonal of dimension `2r(q-1)+1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators
open Polynomial

section

/-- The weights are independent of the monomial being tested. This allows a
single shared diagonal label to select the evaluation at all sites. -/
theorem exists_monomial_coefficient_weights (F : Type*) [Field F] [Infinite F] (D d : ℕ) :
    ∃ x : Fin (D + 1) ↪ F, ∃ w : Fin (D + 1) → F, ∀ e ≤ D,
      ∑ i, w i * x i ^ e = if e = d then 1 else 0 := by
  classical
  let x : Fin (D + 1) ↪ F := Fin.valEmbedding.trans (Infinite.natEmbedding F)
  refine ⟨x, fun i ↦ (Lagrange.basis Finset.univ x i).coeff d, ?_⟩
  intro e he
  have hdeg : (X ^ e : F[X]).degree < (Finset.univ : Finset (Fin (D + 1))).card := by
    rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le he
  have h := congrArg (fun f : F[X] ↦ f.coeff d) (Lagrange.eq_interpolate x.injective.injOn hdeg)
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X,
    coeff_X_pow] at h
  simpa only [mul_comm, eq_comm] using h.symm

/-- The shared evaluation label implements the equation from the proof of
intersecting submodularity. The three factors on the left are respectively
local to the first site, the other `k` sites of the intersection, and the
new site. The equation on the right is an equality of integers in every
field characteristic. -/
theorem exists_equation_restriction (F : Type*) [Field F] [Infinite F] (q k : ℕ) :
    ∃ x : Fin (2 * (k + 1) * (q - 1) + 1) ↪ F,
      ∃ w : Fin (2 * (k + 1) * (q - 1) + 1) → F,
        ∀ (h g a : Fin q) (v : Fin k → Fin q),
          ∑ l, (w l * x l ^ (q - 1 - h.val + k * a.val)) *
              (∏ j, x l ^ (q - 1 - (v j).val)) * x l ^ g.val =
            if (g.val : ℤ) = h.val + (∑ j, ((v j).val : ℤ)) - (k : ℤ) * a.val then 1 else 0 := by
  obtain ⟨x, w, hw⟩ := exists_monomial_coefficient_weights F (2 * (k + 1) * (q - 1))
    ((k + 1) * (q - 1))
  refine ⟨x, w, fun h g a v ↦ ?_⟩
  simp only [← supportExponent_eq_iff h g a v]
  rw [← hw _ (supportExponent_le h g a v)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_pow_eq_pow_sum]
  simp only [supportExponent, pow_add, mul_assoc]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SourceRestrictions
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

/-- Scaling each output basis by its local factors amounts to scaling the
rows of the corresponding local coefficient maps. -/
theorem localScaling_preserves_commonLabelRestrictions {F : Type*} [Field F] (q k m L : ℕ)
    (u : Fin q → Fin q → F) (b : Fin k → Fin q → Fin q → F) (z : Fin q → F) :
    Set.MapsTo (fun T c ↦ (u c.h c.a * (∏ j, b j (c.hOther j) (c.v j)) * z c.g) * T c)
      (commonLabelRestrictions F q k m L) (commonLabelRestrictions F q k m L) := by
  rintro T ⟨U, V, Z, hT⟩
  refine ⟨fun h a l ↦ u h a * U h a l, fun j h v l ↦ b j h v * V j h v l,
    fun g l ↦ z g * Z g l, fun c ↦ ?_⟩
  simp only [hT c]
  by_cases hc : c.shared
  · simp only [hc, ite_true, if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.prod_mul_distrib]
    ac_rfl
  · simp [hc]

/-- The interpolation construction is a restriction by local maps at all
sites, with the same one of `2 * (k + 1) * (q - 1) + 1` evaluation labels. -/
theorem commonLabelEquation_mem_restrictions (F : Type*) [Field F] [Infinite F] (q k m : ℕ) :
    (fun c : IncrementCoordinate q k m ↦
      if c.shared ∧ (c.g.val : ℤ) = c.h.val + (∑ j, ((c.v j).val : ℤ)) - (k : ℤ) * c.a.val
      then 1 else 0) ∈ commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1) := by
  obtain ⟨x, w, h⟩ := exists_equation_restriction F q k
  refine ⟨fun h a l ↦ w l * x l ^ (q - 1 - h.val + k * a.val),
    fun _ _ v l ↦ x l ^ (q - 1 - v.val), fun g l ↦ x l ^ g.val, fun c ↦ ?_⟩
  by_cases hc : c.shared
  · simpa only [hc, true_and, ite_true, if_true] using (h c.h c.g c.a c.v).symm
  · simp [hc]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_DiagonalRestriction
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

theorem specialize_local_scalings {F : Type*} [Field F] [Infinite F]
    {q k m L : ℕ} {S T : IncrementCoordinate q k m → F}
    (u : F → Fin q → Fin q → F) (b : F → Fin k → Fin q → Fin q → F)
    (z : F → Fin q → F)
    (hS : S ∈ affineZariskiClosure (commonLabelRestrictions F q k m L))
    (hcurve : ∀ c, ∃ P : F[X],
      (∀ t : F, t ≠ 0 → P.eval t =
        (u t c.h c.a * (∏ j, b t j (c.hOther j) (c.v j)) * z t c.g) * S c) ∧
      P.eval 0 = T c) :
    T ∈ affineZariskiClosure (commonLabelRestrictions F q k m L) := by
  choose P hP hP₀ using hcurve
  rw [← affineZariskiClosure_idem, ← funext hP₀]
  apply polynomialCurve_zero_mem_affineZariskiClosure
  intro t ht
  simp only [hP _ t ht]
  exact mapsTo_affineZariskiClosure_of_mul _
    (localScaling_preserves_commonLabelRestrictions q k m L (u t) (b t) (z t)) hS

/-- Starting with the two diagonals of dimensions `q` and
`2 (k + 1) (q - 1) + 1`, the product of the desired independent
`q`-diagonals belongs to the Zariski closure of their local restrictions. -/
theorem commonLabelTarget_mem_closure (F : Type*) [Field F] [Infinite F] (q k m : ℕ) :
    commonLabelTarget F ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) := by
  classical
  let S (c : IncrementCoordinate q k m) : F :=
    if c.shared ∧ (c.g.val : ℤ) = c.h.val + (∑ j, ((c.v j).val : ℤ)) - (k : ℤ) * c.a.val
    then 1 else 0
  let T (c : IncrementCoordinate q k m) : F :=
    if c.shared ∧ (c.g.val : ℤ) = c.h.val ∧ (∑ j, ((c.v j).val : ℤ)) = (k : ℤ) * c.a.val
    then 1 else 0
  have hS : S ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) :=
    subset_affineZariskiClosure _ (commonLabelEquation_mem_restrictions F q k m)
  have hT : T ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) := by
    apply specialize_local_scalings
      (fun t h a ↦ t ^ (-(h.val : ℤ) ^ 2 + 2 * h.val * ((k : ℤ) * a.val)))
      (fun t _ h v ↦ t ^ (-(2 * (h.val : ℤ) * v.val)))
      (fun t g ↦ t ^ ((g.val : ℤ) ^ 2)) hS
    intro c
    by_cases hc : c.shared
    · obtain ⟨P, hP, hP₀⟩ := firstDiagonalSpecialization F
        (c.g.val : ℤ) c.h.val c.a.val (fun j ↦ ((c.v j).val : ℤ))
      refine ⟨P, fun t ht ↦ ?_, ?_⟩
      · rw [hP t ht]
        simp only [Fintype.card_fin, hc.1, S, hc, true_and]
        ac_rfl
      · simpa only [Fintype.card_fin, T, hc, true_and] using hP₀
    · exact ⟨0, by simp [S, hc], by simp [T, hc]⟩
  apply specialize_local_scalings
    (fun t _ a ↦ t ^ (-(k : ℤ) * (a.val : ℤ) ^ 2))
    (fun t _ _ v ↦ t ^ ((v.val : ℤ) ^ 2)) (fun _ _ ↦ 1) hT
  intro c
  by_cases hc : c.shared
  · obtain ⟨P, hP, hP₀⟩ := secondDiagonalSpecialization F
      (c.g.val : ℤ) c.h.val c.a.val (fun j ↦ ((c.v j).val : ℤ))
    refine ⟨P, fun t ht ↦ ?_, ?_⟩
    · rw [hP t ht]
      simp only [Fintype.card_fin, T, hc, true_and, one_mul, mul_comm]
    · simpa only [commonLabelTarget, hc, true_and, Nat.cast_inj, Fin.val_inj] using hP₀
  · exact ⟨0, by simp [T, hc], by simp [commonLabelTarget, hc]⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_DualNorming
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Norming by derivatives of the norm

The derivative of a norm at any nonzero differentiability point also occurs
at the normalization of that point. In finite dimension these derivatives
approximate the norm of every vector from below.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of the norm at its differentiable unit vectors. -/
def smoothNormDerivatives (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] ℝ) :=
  {f | ∃ x : E, ‖x‖ = 1 ∧ HasFDerivAt (fun z : E => ‖z‖) f x}

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_EnergyStates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite fermionic energy states and their partition function

Modes have energies `i + 1/2` and may each be occupied at most once. Expanding the
product over modes gives the sum of Boltzmann weights over finite states.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset Real

noncomputable section

/-- Energy of a state with occupied modes `s`. -/
def fermionEnergy (s : Finset ℕ) : ℝ := ∑ i ∈ s, ((i : ℝ) + 1 / 2)

/-- Logarithm of the partition function written as a sum over modes. -/
def fermionLogPartition (a : ℝ) : ℝ :=
  ∑' i : ℕ, Real.log (1 + Real.exp (-a * ((i : ℝ) + 1 / 2)))

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_EnergyPartition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The free-energy limit of the fermionic partition function

The midpoint sum on modes of energy `i + 1/2` lies between the left and right sums
for a decreasing integrable profile. Their difference is its first summand.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open MeasureTheory Real Set Filter Topology

/-- Free energy contributed by a single mode at scaled energy `x`. -/
def fermionProfile (x : ℝ) : ℝ := log (1 + exp (-x))

/-- The coefficient of the reciprocal inverse temperature in the log partition function. -/
def fermionFreeEnergy : ℝ := ∫ x in Ioi (0 : ℝ), fermionProfile x

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Fermion_FermionScales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Logarithmic dimensions of the shifted fermionic crossing

At quadratic cutoffs the state-count asymptotic gives linear logarithmic
dimensions. Rounding the cutoffs and shifting the two intermediate energies
gives the two different square-root rates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace Fermion

open Filter Real
open scoped Topology

abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2

def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊

def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_FiniteMetricModel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite metric configurations for spectral norm rigidity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- A separate positive scale is allowed for each finite configuration. -/
def ScaledFiniteMetricModel (X E : Type*) [PseudoMetricSpace X] [PseudoMetricSpace E] : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → E), ∃ c : ℝ, 0 < c ∧ ∃ q : I → X,
    ∀ i j, dist (q i) (q j) = c * dist (p i) (p j)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_RestrictionProfiles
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

theorem prod_histogram {V : Type*} [Fintype V] {n : ℕ} (w : Fin n → V) (f : V → E) :
    ∏ v, f v ^ (localHistogram w v : ℕ) = ∏ j, f (w j) := by
  simpa only [localHistogram, Finset.prod_const] using Finset.prod_fiberwise' Finset.univ w f

theorem profileRestriction_restricts (n : ℕ) (S : (∀ i, A i) → K) (p : RestrictionProfile A B n) :
    Crossing.IsRestriction (profileRestriction n S p) (groupedPower n S) :=
  ⟨profileMatrix n p, fun _ ↦ rfl⟩

omit [∀ i, Fintype (B i)] in
/-- A power of a restriction multiplies the corresponding local matrix entries
across the copies of each leg. -/
theorem groupedPower_restrict_eq (n : ℕ) (S : (∀ i, A i) → E)
    (T : (∀ i, B i) → E) (M : ∀ i, B i → A i → E)
    (h : ∀ b, T b = ∑ a, S a * ∏ i, M i (b i) (a i)) (b : ∀ i, Fin n → B i) :
    groupedPower n T b = ∑ a, groupedPower n S a * ∏ i, ∏ j, M i (b i j) (a i j) := by
  unfold groupedPower coordinatePower
  simp_rw [h, Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin n) i ↦ A i))
  intro a
  rw [Finset.prod_mul_distrib, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ M i (b i j) (a j i))]
  rfl

/-- A family independent of the extension and restriction matrices spans all
`n`th powers of restrictions over the extension. -/
theorem groupedPower_mem_span_profileRestrictions [Algebra K E] (n : ℕ)
    (S : (∀ i, A i) → K) {T : (∀ i, B i) → E}
    (h : Crossing.IsRestriction T (fun a ↦ algebraMap K E (S a))) :
    groupedPower n T ∈ Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
      fun x ↦ algebraMap K E (profileRestriction n S p x))) := by
  classical
  obtain ⟨M, hM⟩ := h
  let w (p : RestrictionProfile A B n) := ∏ i, ∏ v : B i × A i, M i v.1 v.2 ^ (p ⟨i, v⟩ : ℕ)
  apply (Submodule.mem_span_range_iff_exists_fun E).mpr
  refine ⟨w, ?_⟩
  ext b
  rw [groupedPower_restrict_eq n _ T M hM b]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, profileRestriction,
    map_sum, map_mul, map_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let p₀ : RestrictionProfile A B n := fun ⟨i,v⟩ ↦ localHistogram (fun j ↦ (b i j, a i j)) v
  have hind (p : RestrictionProfile A B n) :
      (∏ i, algebraMap K E (profileMatrix n p i (b i) (a i))) = if p = p₀ then 1 else 0 := by
    simp only [profileMatrix, apply_ite, map_one, map_zero, Fintype.prod_boole]
    have heq : (∀ i, (localHistogram fun j ↦ (b i j, a i j)) = fun v ↦ p ⟨i, v⟩) ↔ p = p₀ := by
      constructor
      · intro h
        funext ⟨i,v⟩
        exact (congrFun (h i) v).symm
      · rintro rfl i
        rfl
    simp only [heq]
    split <;> simp_all
  simp only [hind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  have hw : w p₀ = ∏ i, ∏ j, M i (b i j) (a i j) :=
    Finset.prod_congr rfl (fun i _ ↦ prod_histogram (fun j ↦ (b i j, a i j)) (fun v ↦ M i v.1 v.2))
  simp only [hw, groupedPower, coordinatePower, map_prod, mul_comm]

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_ScalarSpanDescent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Descent of span membership under scalar extension -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- If scalar extension expresses a ground-field function in the span of a finite
family of ground-field functions, an expansion already exists over the ground field. -/
theorem mem_span_of_map_mem_span {F E X J : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype J] (x : X → F) (U : J → X → F)
    (h : (fun i => algebraMap F E (x i)) ∈
      Submodule.span E (Set.range (fun j i => algebraMap F E (U j i)))) :
    x ∈ Submodule.span F (Set.range U) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)
  have retract (t : F) : l (algebraMap F E t) = t := LinearMap.congr_fun hl t
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp h
  refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨fun j => l (a j), ?_⟩
  funext i
  have hi := congrFun ha i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  have hli := congrArg l hi
  rw [map_sum, retract] at hli
  convert hli using 1
  all_goals try with_reducible_and_instances rfl
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (a j), ← Algebra.smul_def, l.map_smul]
  exact mul_comm _ _

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SpanValue
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral evaluation on finite linear spans and tensor powers

A scalar coefficient can be absorbed at one site. Thus a linear combination
has spectral value at most the sum of the spectral values of its generators,
independently of the field coefficients. Powers evaluate multiplicatively.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

open scoped NNReal

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- Grouped powers evaluate as powers at every point of the tensor spectrum. -/
theorem coeffValue_groupedPower (n : ℕ) (T : (∀ i, A i) → K) :
    coeffValue φ (groupedPower n T) = coeffValue φ T ^ n := by
  change normalizedSpectrum.toRingHom φ (ofRaw _) = normalizedSpectrum.toRingHom φ (ofRaw _) ^ n
  rw [ofRaw_groupedPower, map_pow]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_GeometricRestriction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ground-field spectral values respect geometric border restriction

In a tensor power of fixed format the matrix-entry profiles give polynomially
many restrictions defined over the ground field. Their linear span contains
the powers of all restrictions over the extension field and consequently
of their Zariski closure. Descending span membership and taking powers
bounds the value at each individual spectral point of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped NNReal

universe v

variable {I K E : Type*} [Fintype I] [Nonempty I] [Field K] [Field E] [Algebra K E]
    {A B : I → Type v} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [Nonempty I] in
/-- The power of a geometric degeneration of `S` belongs to the ground-field
span of the profile restrictions in every degree. -/
theorem groupedPower_mem_span_of_geometric_restriction (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) (n : ℕ) :
    groupedPower n T ∈ Submodule.span K (Set.range (profileRestriction (B := B) n S)) := by
  classical
  apply mem_span_of_map_mem_span (E := E)
  let U := Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
    fun x ↦ algebraMap K E (profileRestriction n S p x)))
  let f (b : ∀ i, Fin n → B i) : MvPolynomial (∀ i, B i) E := ∏ j, MvPolynomial.X (fun i ↦ b i j)
  have hmap : Set.MapsTo (fun Y w ↦ MvPolynomial.eval Y (f w))
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))} (U : Set _) := by
    intro Y hY
    have heval : (fun w ↦ MvPolynomial.eval Y (f w)) = groupedPower n Y := by
      funext w
      simp [f, groupedPower, coordinatePower]
    change (fun w ↦ MvPolynomial.eval Y (f w)) ∈ U
    rw [heval]
    exact groupedPower_mem_span_profileRestrictions n S hY
  have hh := mapsTo_affineZariskiClosure_of_polynomial f hmap hTS
  simpa [affineZariskiClosure_submodule, groupedPower, coordinatePower, f, U] using hh

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlaneCompression
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterating the compression of spherical maps

In the Tree case of the circuit dichotomy, each network compression replaces
the size bound `N` by `max 1 (N / a)`. Its table width satisfies
`w' ≤ 10 w + B log(2N)`. Here we count all successive table-building gates,
including the last contraction, and recover the exponent `log_a 10` in the
planar network bound used to exclude Tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The remaining vertex bound after `j` compression rounds. -/
def compressedVertexBound (a N j : ℕ) : ℕ := max 1 (N / a ^ j)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_GridRecurrence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composing planar map table circuits

The cost at `(N,w)` is the minimum size of a straight-line program for the
universal map polynomial in independent width-`w` table entries. Substitution
places a previously computed table entry in one register, shared by every
subsequent occurrence. This gives addition of costs when the map identity is
iterated.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
open scoped Classical

variable {F I J : Type*} [Field F]

/-- A fixed multiple of `log(2N)` bounds the number of bits needed for `2N` symbols. -/
theorem clog_two_mul_le {n : ℕ} (hn : 0 < n) :
    (Nat.clog 2 (2*n) : ℝ) ≤ (2 / Real.log 2) * Real.log (2*n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log (2 * n) :=
    Real.log_le_log (by norm_num) (by linarith)
  have htwo : (1:ℝ) ≤ (2 * n : ℕ) := by simp only [Nat.cast_mul, Nat.cast_ofNat] <;> linarith
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) htwo)
  rw [← Real.natCeil_logb_natCast 2 (2*n)]
  simp only [Nat.cast_ofNat, Nat.cast_mul] at h ⊢
  unfold Real.logb at h
  have ht := (lt_div_iff₀ hl).mp (show (⌈Real.log (2 * n) / Real.log 2⌉₊ : ℝ) - 1 <
    Real.log (2*n) / Real.log 2 by linarith)
  unfold Real.logb
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_ParseSpan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homogeneous components of arithmetic circuits in the parse table

For each degree, expand linear dependencies between gates in topological order.
In degree one only variable inputs remain. In a higher degree only products of
positive-degree components of earlier registers remain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial Finset.HasAntidiagonal

noncomputable section

variable {K σ : Type*} [CommRing K]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Multiplication of homogeneous components is convolution in the total degree. -/
theorem homogeneousComponent_product (d : ℕ) (f g : MvPolynomial σ K) :
    homogeneousComponent d (f * g) =
      ∑ uv ∈ antidiagonal d,
        homogeneousComponent uv.1 f * homogeneousComponent uv.2 g := by
  let A := homogeneousSubmodule σ K
  have h (x : MvPolynomial σ K) (j : ℕ) :
      (DirectSum.decompose A x j : MvPolynomial σ K) = homogeneousComponent j x :=
    MvPolynomial.decomposition.decompose'_apply x j
  rw [← h]
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  simp_rw [h]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_HomogeneousCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extracting homogeneous components with shared registers

At every gate the circuit retains one register per degree through `D`.
The Cauchy product at a multiplication gate costs at most `2*(D+1)^2`
operations for all its components together.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial

noncomputable section

variable {F σ : Type*} [Field F]

abbrev ComponentState (σ : Type*) (r D : ℕ) := σ ⊕ Fin r × Fin (D + 1)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_IncrementFormat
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

/-- A coordinate of the tensor product of the two target diagonals survives
exactly when both labels are shared on their respective sets of sites. -/
theorem incrementTargetBasis_apply (F : Type*) [Field F] (q k m : ℕ)
    (x : ∀ i, incrementSiteOutput q k m i) :
    Crossing.basisTensor (F := F) (incrementTargetBasis q k m) x =
      let c := incrementOutputCoordinate q k m x
      if c.shared ∧ c.g = c.h ∧ (∀ j, c.v j = c.a) then 1 else 0 := by
  classical
  let c := incrementOutputCoordinate q k m x
  have match_iff (s : Fin q × Fin q) : x = incrementTargetBasis q k m s ↔
      (c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a) ∧ s = (c.h, c.a) := by
    constructor
    · intro heq
      subst x
      exact ⟨⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl, fun _ ↦ rfl⟩, rfl⟩
    · rintro ⟨⟨hshare, hg, hv⟩, rfl⟩
      funext i
      rcases i with j | j
      · refine Fin.cases ?_ (fun t ↦ ?_) j
        · rfl
        · exact Prod.ext (hshare.1 t) (hv t)
      · cases j with
        | none => exact hg
        | some j => exact hshare.2 j
  unfold Crossing.basisTensor
  simp_rw [match_iff]
  by_cases hc : c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a <;> simp [hc, c] at *

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_MaskDiagonal
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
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

/-- A basis presentation with two independent labels factors into the partial
diagonals on the supports where the labels are read. -/
theorem basisTensor_eq_maskDiagonal_mul {K : Type*} [Field K]
    {C : I → Type} [∀ i, Fintype (C i)] {J L : Type} [Fintype J] [Fintype L]
    (S T : Finset I) (c : J × L → ∀ i, C i)
    (e : ∀ i, C i ≃ MaskLeg S J i × MaskLeg T L i)
    (h : ∀ s t i, e i (c (s,t) i) = (fun _ ↦ s, fun _ ↦ t)) :
    ofRaw (I := I) (K := K) ⟨C, inferInstance, Crossing.basisTensor c⟩ =
      ofRaw (Raw.maskDiagonal K S J) * ofRaw (Raw.maskDiagonal K T L) := by
  let (i : I) : Fintype (MaskLeg S J i) := (Raw.maskDiagonal K S J).finiteLeg i
  let (i : I) : Fintype (MaskLeg T L i) := (Raw.maskDiagonal K T L).finiteLeg i
  exact basisTensor_paired_eq_mul (K := K) (A := MaskLeg S J) (B := MaskLeg T L)
    (fun a _ _ ↦ a) (fun b _ _ ↦ b) c e h

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_IncrementMasks
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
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

/-- The supplied tensor is the product of the old and auxiliary diagonals. -/
theorem ofCoeffs_incrementSourceBasis (K : Type*) [Field K] (q k m L : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (incrementSourceBasis q k m L)) =
      ofRaw (Raw.maskDiagonal K (incrementOldMask k m) (Fin q)) *
        ofRaw (Raw.maskDiagonal K (incrementAuxMask k m) (Fin L)) := by
  classical
  apply basisTensor_eq_maskDiagonal_mul (K := K) (incrementOldMask k m) (incrementAuxMask k m)
    (incrementSourceBasis q k m L) (sourceLegEquiv q k m L)
  intro s t i
  rcases i with j | j
  · rfl
  · cases j with
    | none => exact Prod.ext (funext fun h ↦ by simp [incrementOldMask] at h) rfl
    | some j => exact Prod.ext rfl (funext fun h ↦ by simp [incrementAuxMask, incrementJointMask] at h)

/-- On the target, the first independent label occurs at all sites and the
second independent label occurs precisely in the intersection. -/
theorem ofCoeffs_incrementTargetBasis (K : Type*) [Field K] (q k m : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (incrementTargetBasis q k m)) =
      ofRaw (Raw.maskDiagonal K (Finset.univ : Finset (IncrementSite k m)) (Fin q)) *
        ofRaw (Raw.maskDiagonal K (incrementJointMask k m) (Fin q)) := by
  classical
  apply basisTensor_eq_maskDiagonal_mul (K := K) Finset.univ (incrementJointMask k m)
    (incrementTargetBasis q k m) (targetLegEquiv q k m)
  intro s t i
  rcases i with j | j
  · rfl
  · exact Prod.ext rfl (funext fun h ↦ by simp [incrementJointMask] at h)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_IncrementEmbedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Enumerating the sites in a one-site increment -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Embed the coordinate format for an increment into the original site space.
The joint, old, auxiliary and full masks map to the four sets in the
diminishing-increments inequality. -/
theorem exists_incrementSite_embedding {X : Type*} [DecidableEq X]
    {I A : Finset X} (hI : I.Nonempty) (hIA : I ⊆ A) {z : X} (hz : z ∉ A) :
    ∃ e : IncrementSite (I.card - 1) (A \ I).card ↪ X,
      (incrementJointMask _ _).map e = I ∧ (incrementOldMask _ _).map e = A ∧
      (incrementAuxMask _ _).map e = insert z I ∧ Finset.univ.map e = insert z A := by
  have hcard : 0 < I.card := Finset.card_pos.mpr hI
  let i := (I.equivFinOfCardEq (show I.card = (I.card - 1) + 1 by omega)).symm
  let j := (A \ I).equivFin.symm
  let f : IncrementSite (I.card - 1) (A \ I).card → X
    | .inl k => i k
    | .inr none => z
    | .inr (some k) => j k
  have hInject : Function.Injective f := by
    have hi (k) := (i k).property
    have hj (k) := Finset.mem_sdiff.mp (j k).property
    rintro (a | _ | a) (b | _ | b) h <;> dsimp only [f] at h
    · exact congrArg Sum.inl (i.injective (Subtype.ext h))
    · exact (hz (h ▸ hIA (hi a))).elim
    · exact ((hj b).2 (h ▸ hi a)).elim
    · exact (hz (h.symm ▸ hIA (hi b))).elim
    · rfl
    · exact (hz (h.symm ▸ (hj b).1)).elim
    · exact ((hj a).2 (h.symm ▸ hi b)).elim
    · exact (hz (h ▸ (hj a).1)).elim
    · exact congrArg (fun k => Sum.inr (some k)) (j.injective (Subtype.ext h))
  let e : IncrementSite (I.card - 1) (A \ I).card ↪ X := ⟨f, hInject⟩
  have joint : (incrementJointMask _ _).map e = I := by
    ext x
    simp only [incrementJointMask, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply, exists_exists_eq_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact (i k).property
    · intro hx
      exact ⟨i.symm ⟨x,hx⟩, by change (i (i.symm _) : X) = x; simp⟩
  have old : (incrementOldMask _ _).map e = A := by
    ext x
    simp only [incrementOldMask, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases k with k | _ | k
      · exact hIA (i k).property
      · exact (hk rfl).elim
      · exact (Finset.mem_sdiff.mp (j k).property).1
    · intro hx
      by_cases hin : x ∈ I
      · exact ⟨.inl (i.symm ⟨x,hin⟩), by simp, by change (i (i.symm _) : X) = x; simp⟩
      · have hj : x ∈ A \ I := Finset.mem_sdiff.mpr ⟨hx,hin⟩
        exact ⟨.inr (some (j.symm ⟨x,hj⟩)), by simp, by change (j (j.symm _) : X) = x; simp⟩
  have ez : e (.inr none) = z := rfl
  refine ⟨e, joint, old, ?_, ?_⟩
  · rw [incrementAuxMask, Finset.map_insert, ez, joint]
  · calc
      Finset.univ.map e = (insert (.inr none) (incrementOldMask _ _)).map e := by
        simp [incrementOldMask]
      _ = insert z A := by rw [Finset.map_insert, old, ez]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_IncrementLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from finite diagonal labels to the one-site increment inequality -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The finite diagonal comparison for labels of size `q` implies the one-site
increment bound. Here `a, az, i, iz` are the prices of `A, A ∪ {z}, I, I ∪ {z}`
respectively. Restricting to `q = 2^n` bounds the logarithmic overhead independently of `n`. -/
theorem priceIncrement_of_finite_diagonal {r : ℕ} (hr : 0 < r) {a az i iz : ℝ}
    (hiz : 0 ≤ iz)
    (hfinite : ∀ q : ℕ, 2 ≤ q →
      (az + i) * Real.logb 2 q ≤ a * Real.logb 2 q +
        iz * Real.logb 2 (2 * r * (q - 1) + 1 : ℕ)) :
    az - a ≤ iz - i := by
  by_contra! h
  have hgap : 0 < az + i - a - iz := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((iz * Real.logb 2 (2 * r : ℕ)) / (az + i - a - iz))
  let n := m + 1
  let q := 2 ^ n
  have hq : 2 ≤ q := by
    dsimp [q, n]
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ m := by positivity
    omega
  have hlogq : Real.logb 2 q = n := by
    simp [q, Nat.cast_pow, Real.logb_pow]
  have hsize : 2 * r * (q - 1) + 1 ≤ 2 * r * q := by
    have heq : q = (q - 1) + 1 := by omega
    conv_rhs => rw [heq, Nat.mul_add, Nat.mul_one]
    omega
  have hlogL : Real.logb 2 (2 * r * (q - 1) + 1 : ℕ) ≤
      Real.logb 2 (2 * r : ℕ) + n := by
    rw [← hlogq, ← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast hsize
  have hcomp := (hfinite q hq).trans (add_le_add_right (mul_le_mul_of_nonneg_left hlogL hiz) _)
  rw [hlogq] at hcomp
  have hlarge : iz * Real.logb 2 (2 * r : ℕ) < n * (az + i - a - iz) := by
    exact (div_lt_iff₀ hgap).mp (hm.trans_le (by exact_mod_cast Nat.le_succ m))
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_IndependentSetGraph_IndependentSetIncidence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Incidence subdivision and the signed projection to independent sets

The left vertices are the original vertices and the right vertices are the
original edges. Summing a right vertex of weights (1,-1) enforces coverage
by an endpoint. Complementing the original bits turns a vertex cover into an
independent set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph

open scoped Classical BigOperators

variable {m n : ℕ} {R : Type*} [CommRing R]

def edgeTerm (a b c : Bool) : R :=
  if c then (if a || b then 0 else -1) else 1

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_MaskDiagonalPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass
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

variable [Nonempty I]

/-- Increasing dimension gives a restriction comparison inside the fixed ambient format. -/
theorem maskDiagonalHom_mono (S : Finset I) (hS : S.Nonempty) : Monotone (maskDiagonalHom K S hS) :=
  fun _ _ h ↦ Raw.maskDiagonal_restricts_of_embedding S hS (Fin.castLEEmb h)

omit [Nonempty I] in
/-- A partial diagonal on a nonempty support with at least one label is nonzero. -/
theorem Raw.maskDiagonal_ne_zero (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] : (Raw.maskDiagonal K S α).coeff ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  let a : α := Classical.choice inferInstance
  intro hzero
  have h := congrFun hzero (fun _ _ ↦ a)
  change (Raw.maskDiagonal K S α).coeff (fun _ _ ↦ a) = 0 at h
  exact one_ne_zero (by simpa only [Raw.maskDiagonal_coeff_at (K := K) S hi (fun _ _ ↦ a),
    implies_true, ite_true, if_true] using h)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlacementDiagonal
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Partial diagonals at a finite placement

Grouping a diagonal along an injection assigns a single label at each site
of its image and a trivial slot elsewhere. Hence the prices of all subsets of
one finite placement can be read from its single normalized spectral point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

section

open SiteTensor

namespace SiteTensor.Raw

/-- Grouping by an injection produces the common diagonal on its image. -/
theorem ofRaw_group_diagonal_eq_mask {J I : Type} {K : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Field K] (σ : J ↪ I) (S : Finset I)
    (hS : ∀ i, i ∈ S ↔ ∃ j, σ j = i) (α : Type) [Fintype α] :
    ofRaw ((diagonal J K α).group σ) = ofRaw (maskDiagonal K S α) := by
  classical
  let fiber (i : I) (h : i ∈ S) : {j : J // σ j = i} :=
    ⟨((hS i).mp h).choose, ((hS i).mp h).choose_spec⟩
  have unique (i : I) (a b : {j : J // σ j = i}) : a = b :=
    Subtype.ext (σ.injective (a.property.trans b.property.symm))
  let e (i : I) : ((j : {j : J // σ j = i}) → α) ≃ (i ∈ S → α) :=
    { toFun := fun x h ↦ x (fiber i h)
      invFun := fun x j ↦ x ((hS i).mpr ⟨j, j.property⟩)
      left_inv := fun x ↦ funext fun j ↦ congrArg x (unique i _ j)
      right_inv := fun _ ↦ rfl }
  apply ofRaw_eq_iff.mpr (reindex_equivalent e ?_)
  intro x
  simp only [Raw.group, Raw.diagonal, Raw.maskDiagonal, Crossing.basisTensor]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply propext
  constructor
  · intro hx
    funext i hi
    change x i (fiber i hi) = a
    obtain ⟨j, hj⟩ := fiber i hi
    subst i
    exact congrFun hx j
  · intro hx
    funext j
    have hj : σ j ∈ S := (hS _).mpr ⟨j,rfl⟩
    exact (congrArg (x _) (unique _ _ (fiber _ hj))).trans (congrFun (congrFun hx _) hj)

end SiteTensor.Raw

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_IntersectingSubmodularity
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
instance instNontrivialSumQ682EF_p1 {α β : Type*} [Nonempty α] [Nonempty β] :
    Nontrivial (α ⊕ β) :=
  ⟨⟨Sum.inl (Classical.arbitrary α), Sum.inr (Classical.arbitrary β), Sum.inl_ne_inr⟩⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SiteRestrictionBridge
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction at the common site and the two private site families

A tensor with a distinguished site and two private site families is a tensor on
their disjoint union. This identifies the two matrix descriptions of tensor restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section

universe u v

variable {K B C : Type*}
variable {U : Type u} {X : B → Type u} {Y : C → Type u}
variable {U' : Type v} {X' : B → Type v} {Y' : C → Type v}

variable [CommSemiring K] [Fintype B] [Fintype C]
  [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

local instance (priority := 4000) instDecidableEq_solutions {A : Type*} : DecidableEq A := Classical.decEq A

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_MultinomialExpansion
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Counting exponent vectors in a multinomial expansion

The degree-`m` terms in a power of a finite sum are indexed by the functions
in `Finset.piAntidiag univ m`. The number of such profiles grows polynomially
in `m`, and each coefficient is bounded by the total number of words.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Placing every letter at a single index gives a degree profile. -/
theorem degreeProfiles_nonempty [Nonempty ι] (m : ℕ) :
    (piAntidiag (univ : Finset ι) m).Nonempty := by
  let i := Classical.arbitrary ι
  refine ⟨fun j ↦ if j = i then m else 0, ?_⟩
  simp

/-- Each entry of a degree profile lies between zero and its total degree. -/
theorem degreeProfiles_card_le (m : ℕ) :
    (piAntidiag (univ : Finset ι) m).card ≤ (m + 1) ^ Fintype.card ι := by
  let S := piAntidiag (univ : Finset ι) m
  let encode (k : S) (i : ι) : Fin (m + 1) :=
    ⟨k.val i, Nat.lt_succ_of_le (by
      rw [← (mem_piAntidiag.mp k.property).1]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i))⟩
  have h : Function.Injective encode := by
    intro k l hkl
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun hkl i)
  simpa [S] using Fintype.card_le_of_injective encode h

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_MarkedRelocation
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separating a distinguished factor of a placed tensor

Splitting off an arbitrary index preserves the restriction class after grouping
at the occupied sites. This allows the exterior factorizations to apply to an
update of any single index in a placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J]

/-- Placing the separated factor back at its original index restores the tensor. -/
theorem marked_group_equivalent [DecidableEq I] [CommSemiring K] (T : Raw.{0} I K) (i : I) :
    ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).group
      (placeMark Subtype.val i)).Equivalent T := by
  classical
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let p := placeMark (Subtype.val : {j // j ≠ i} → I) i
  let e (j : I) : (U.group p).Leg j ≃ T.Leg j := {
    toFun := fun z => if h : j = i then h.symm ▸ z ⟨.inr (), h.symm⟩
      else z ⟨.inl ⟨j,h⟩, rfl⟩
    invFun := fun x t => match t with
      | ⟨.inl ⟨k,_⟩,h⟩ => cast (congrArg T.Leg (show j = k from h.symm)) x
      | ⟨.inr (),h⟩ => cast (congrArg T.Leg (show j = i from h.symm)) x
    left_inv := by
      intro z
      funext t
      rcases t with ⟨⟨k,hk⟩ | ⟨⟩,h⟩
      · change k = j at h
        subst j
        simp [hk]
        rfl
      · change i = j at h
        subst j
        simp
        rfl
    right_inv := by
      intro x
      by_cases h : j = i
      · subst j
        simp
        rfl
      · simp [h]
        rfl }
  apply Raw.reindex_equivalent (X := U.group p) (Y := T) e
  intro x
  apply congrArg T.coeff
  funext j
  by_cases h : j = i
  · subst j
    simp [e]
    rfl
  · simp [e,h]
    rfl

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_MidpointTower_GeodesicExtensionUnion
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The increasing union of finite spectral extensions

Each stage embeds into a single pointed ultralimit by following the site
through all later stages. The union of these images is closed under taking
midpoints and inherits every tensor price from the ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace MidpointTower

open Filter Topology HyperbolicObstruction SiteTensor

variable {K : Type*}
  [Field K]

abbrev tailU := Ultrafilter.of (atTop : Filter ℕ)

end MidpointTower

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_RankLimit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The limit defining asymptotic tensor rank

Splitting Kronecker powers gives a submultiplicative sequence of natural
ranks. Applying Fekete's lemma to their logarithms identifies the manuscript's
limit with the infimum of the positive-index rank roots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

def splitPowerWord {A : Type*} (m n : ℕ) (x : Fin (m + n) → A) :
    (Fin m → A) × (Fin n → A) :=
  (x ∘ Fin.castAdd n, x ∘ Fin.natAdd m)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_RankProfileHistogram
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Histograms of the factor indices of a tensor power -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

/-- Counts the positions bearing each pair of a summand index and a basis index. -/
noncomputable def rankProfileHistogram {n r : ℕ} {X : Type*}
    (s : Fin n → Fin r) (x : Fin n → X) (p : Fin r × X) : Fin (n + 1) := by
  classical
  refine ⟨(Finset.univ.filter fun k => (s k, x k) = p).card, Nat.lt_succ_of_le ?_⟩
  simpa using Finset.card_filter_le Finset.univ (fun k => (s k, x k) = p)

/-- The monomial with exponent vector given by the joint histogram. -/
def rankProfileWeight {F X : Type*} [CommMonoid F] [Fintype X] {r n : ℕ}
    (L : Fin r → X → F) (a : Fin r × X → Fin (n + 1)) : F :=
  ∏ p, L p.1 p.2 ^ (a p : ℕ)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_RankProfiles
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Type-count expansion of bounded-rank tensors

In the expansion of a tensor power, the product of the first-site factors depends
only on the histogram of rank summands and first-site letters. Grouping all three
sites by their histograms gives a fixed spanning family over the ground field.
Each member is itself a sum indexed by the words of rank summands.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section

noncomputable section

variable {F X Y Z : Type*} [Field F] {r n : ℕ}

/-- Joint multiplicities of a rank summand and a letter in a word of length `n`. -/
abbrev RankProfile (r n : ℕ) (X : Type*) := Fin r × X → Fin (n + 1)

/-- One local histogram at each site of a three-tensor. -/
abbrev TripleRankProfile (r n : ℕ) (X Y Z : Type*) :=
  RankProfile r n X × RankProfile r n Y × RankProfile r n Z

/-- An indicator vector for words of a prescribed joint histogram with `s`. -/
def rankProfileIndicator (s : Fin n → Fin r) (a : RankProfile r n X) (x : Fin n → X) : F := by
  classical
  exact if rankProfileHistogram s x = a then 1 else 0

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SpectralPoint
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

namespace RankFunctional

variable {F : Type*} [Field F] (φ : RankFunctional F)
variable {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype U] [Fintype V] [Fintype W]

def uncons {A : Type} (n : ℕ) : (Fin (n + 1) → A) ≃ A × (Fin n → A) where
  toFun f := (f 0, fun i => f i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv f := by funext i; induction i using Fin.cases <;> simp
  right_inv x := by ext <;> simp

end RankFunctional
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SiteWireClasses
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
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

variable (F : Type*) [Field F]

theorem coeff_pair {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]
    (i j : I) (x : ∀ k, MaskLeg {i, j} α k) :
    (Raw.maskDiagonal F {i, j} α).coeff x =
      if x i (by simp) = x j (by simp) then 1 else 0 := by
  classical
  rw [Raw.maskDiagonal_coeff_at (K := F) {i, j} (Finset.mem_insert_self _ _) x]
  congr 1
  apply propext
  constructor
  · intro h
    exact (h j (by simp)).symm
  · intro h k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rfl
    · obtain rfl := Finset.mem_singleton.mp hk
      exact h.symm

/-- The first two factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire12 (n : ℕ) :
    ofRaw (ofThree (wire12 F n)) = ofRaw (Raw.maskDiagonal F ({0, 1} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {0, 1}
  let e : ∀ i, (ofThree (wire12 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (occupiedLeg (by decide)) (occupiedLeg (by decide)) (emptyLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (0 : Fin 3) 1 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire12]
  split_ifs <;> first | rfl | contradiction

/-- The last two factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire23 (n : ℕ) :
    ofRaw (ofThree (wire23 F n)) = ofRaw (Raw.maskDiagonal F ({1, 2} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {1, 2}
  let e : ∀ i, (ofThree (wire23 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (emptyLeg (by decide)) (occupiedLeg (by decide)) (occupiedLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (1 : Fin 3) 2 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire23]
  split_ifs <;> first | rfl | contradiction

/-- The third and first factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire31 (n : ℕ) :
    ofRaw (ofThree (wire31 F n)) = ofRaw (Raw.maskDiagonal F ({2, 0} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {2, 0}
  let e : ∀ i, (ofThree (wire31 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (occupiedLeg (by decide)) (emptyLeg (by decide)) (occupiedLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (2 : Fin 3) 0 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire31]
  split_ifs <;> first | rfl | contradiction

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlacedSpectralWires
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix multiplication wires at an injective placement

All three edge prices and the full diagonal price are evaluated at the same
three-site spectral point. This converts the binary metric-price law of a
spectral space into wire evaluations in every positive dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical NNReal
noncomputable section

section

open SiteTensor

/-- When every site is occupied, the masked diagonal is the full diagonal. -/
theorem SiteTensor.ofRaw_maskDiagonal_univ {I F : Type*} [Fintype I] [Field F]
    (α : Type) [Fintype α] :
    ofRaw (Raw.maskDiagonal F (Finset.univ : Finset I) α) = ofRaw (Raw.diagonal I F α) := by
  let e (i : I) : MaskLeg Finset.univ α i ≃ α :=
    { toFun := fun g => g (Finset.mem_univ i)
      invFun := fun a _ => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Raw.diagonal]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  apply propext
  constructor
  · rintro rfl
    rfl
  · exact fun h => funext (fun i => funext (fun _ => congrFun h i))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarBookConstruction
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral placement prices on the planar book

In the square case the tangent coordinate of the common facet is scalar.
The singleton orthonormal basis identifies it with the real line, preserving
the unit spine ball. The bounded book inside the two squares therefore
induces placement prices for every finite tensor on the full planar book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open MeasureTheory Set

/-- Scalar coordinates on a Euclidean space with one axis. -/
def singletonSpineEquiv (ι : Type*) [Unique ι] [Fintype ι] [DecidableEq ι] :
    ℝ ≃ᵢ EuclideanSpace ℝ ι where
  toFun := EuclideanSpace.single default
  invFun := (· default)
  left_inv x := by simp
  right_inv x := by
    apply PiLp.ext
    intro i
    rw [Unique.eq_default i]
    simp
  isometry_toFun := Isometry.of_dist_eq (PiLp.dist_single_same 2 (fun _ : ι ↦ ℝ) default)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_PlanarPatchPruneMap
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing table entries in a single ordered pruning

The tree and all its edge dimensions are shared across evaluations of the input tables.
Specializing a table by a homomorphism commutes with contraction at every boundary assignment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K R : Type*} {d : V → ℕ}

namespace TrivalentTree

/-- Apply a scalar map to every trivalent table. The ports retain their labels and dimensions. -/
def map (f : K → R) : {q : ℕ} → TrivalentTree K d q → TrivalentTree R d q
  | _, .port j => .port j
  | _, .branch B t u => .branch (fun o a b => f (B o a b)) (t.map f) (u.map f)

@[simp] theorem labels_map (f : K → R) {q : ℕ} (t : TrivalentTree K d q) :
    (t.map f).labels = t.labels := by induction t <;> simp [map, labels, *]

@[simp] theorem vertices_map (f : K → R) {q : ℕ} (t : TrivalentTree K d q) :
    (t.map f).vertices = t.vertices := by induction t <;> simp [map, vertices, *]

@[simp] theorem bounded_map (f : K → R) {q m : ℕ} (t : TrivalentTree K d q) :
    (t.map f).Bounded m ↔ t.Bounded m := by induction t <;> simp [map, Bounded, *]

end TrivalentTree

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_TrivalentPortTree
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Internal port graph of a pruned trivalent tensor tree

A role is the address of a trivalent table in the ordered tree. Left and
right children are encoded by appending `false` and `true`, respectively.
Each nonroot role supplies one wire directed to its parent. Boundary stubs
have no role, including the free output at the root.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j : ℕ}

/-- The addresses of all branch constructors of the pruned tree. -/
def branchAddresses : {q : ℕ} → TrivalentTree K d q → Finset (List Bool)
  | _, .port _ => ∅
  | _, .branch _ l r =>
    insert [] ((l.branchAddresses.image (List.cons false)) ∪
      (r.branchAddresses.image (List.cons true)))

@[simp] theorem nil_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) :
    [] ∈ (branch B l r).branchAddresses := Finset.mem_insert_self ..

@[simp] theorem left_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) (p : List Bool) :
    false :: p ∈ (branch B l r).branchAddresses ↔ p ∈ l.branchAddresses := by
  simp [branchAddresses]

@[simp] theorem right_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) (p : List Bool) :
    true :: p ∈ (branch B l r).branchAddresses ↔ p ∈ r.branchAddresses := by
  simp [branchAddresses]

theorem card_branchAddresses (t : TrivalentTree K d q) : t.branchAddresses.card = t.vertices := by
  induction t with
  | port => rfl
  | branch B l r hl hr =>
    have hd : Disjoint (l.branchAddresses.image (List.cons false))
        (r.branchAddresses.image (List.cons true)) := by
      refine Finset.disjoint_left.mpr ?_
      rintro _ h h'
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
      simp at h'
    simp [branchAddresses, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ List.cons_injective, hl, hr, vertices]

/-- Deleting the last step of an internal address stays in the internal tree. -/
theorem dropLast_mem_branchAddresses (t : TrivalentTree K d q) {p : List Bool}
    (hp : p ∈ t.branchAddresses) : p.dropLast ∈ t.branchAddresses := by
  induction t generalizing p with
  | port => simp [branchAddresses] at hp
  | branch B l r hl hr =>
    cases p with
    | nil => simp
    | cons b p =>
      by_cases h : p = []
      · subst p
        simp
      · rw [List.dropLast_cons_of_ne_nil h]
        cases b
        · exact (left_mem_branchAddresses ..).mpr (hl ((left_mem_branchAddresses ..).mp hp))
        · exact (right_mem_branchAddresses ..).mpr (hr ((right_mem_branchAddresses ..).mp hp))

/-- Each role carries one ternary table of the given tree. -/
abbrev Role (t : TrivalentTree K d q) := {p // p ∈ t.branchAddresses}

/-- Each internal wire is indexed by its child role, which differs from the root. -/
abbrev InternalWire (t : TrivalentTree K d q) := {v : t.Role // v.val ≠ []}

theorem card_role (t : TrivalentTree K d q) : Fintype.card t.Role = t.vertices :=
  (Fintype.card_coe _).trans t.card_branchAddresses

/-- The role at the root exists whenever pruning retains two or more input stubs. -/
theorem root_mem_of_two_labels (t : TrivalentTree K d q) (h : 2 ≤ t.labels.length) :
    [] ∈ t.branchAddresses := by
  cases t with
  | port => simp [labels] at h
  | branch => exact nil_mem_branchAddresses ..

end PlanarPatch.TrivalentTree

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_ReplacementAssembly
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assembling patches by their named boundary ports

The cut wires and their attachment to the *named stubs* survive replacement.
The vertex at a stub can change. A single boundary pairing therefore specifies
both the old and new closed graphs, even in configurations with parallel wires
or loops inside a patch. Each cut wire has exactly one tail and one head.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

universe u

/-- A pairing of the stubs of the different occurrences. The equivalence
keeps both ports of every exterior edge and precludes dangling stubs. -/
structure StubPairing {J : Type u} (S : J → Type u) where
  Wire : Type u
  [wireFintype : Fintype Wire]
  ends : Wire × Bool ≃ Σ j, S j
  cross : ∀ e, (ends (e,false)).1 ≠ (ends (e,true)).1

attribute [instance] StubPairing.wireFintype

namespace StubPairing

variable {J : Type u}
  {S : J → Type u}
  (C : StubPairing S)

def localFiber {D V : J → Type u} (f : (j : J) → D j → V j) (j : J) (v : V j) :
    {q : Σ j, D j // (⟨q.1,f q.1 q.2⟩ : Σ j, V j) = ⟨j,v⟩} ≃ {d : D j // f j d = v} where
  toFun := by
    rintro ⟨⟨k,d⟩,h⟩
    obtain rfl : k = j := congrArg Sigma.fst h
    exact ⟨d, (Sigma.mk.inj_iff.mp h).2.eq⟩
  invFun d := ⟨⟨j,d.1⟩, congrArg (Sigma.mk j) d.2⟩
  left_inv := by
    rintro ⟨⟨k,d⟩,h⟩
    obtain rfl : k = j := congrArg Sigma.fst h
    rfl
  right_inv _ := rfl

end StubPairing
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_ReplacementEncoder
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Labelling a forward tree replacement

Each occurrence chooses its record and list index. The occurrence identifier
is recoverable from this tag since distinct old patches have distinct patch
identifiers. Ports inherit their numbers from the chosen trees and each paired
stub retains its saved direction. These data give the local decoder tests on
the assembled graph and recover the original occurrences and boundary pairing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

universe u
variable {O J : Type u}

namespace Forward

variable (tag : O ↪ J)

/-- Retain the template tag on an occurrence-indexed name. -/
def liftTag (F : J → Type u) : (Σ i, F (tag i)) ↪ (Σ j, F j) :=
  tag.sigmaMap (fun _ => Function.Embedding.refl _)

end Forward
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_TrivalentOpenShape
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual three incident ports at every vertex of a pruned tensor tree

Paths follow the ordered children. The root output and the leaf inputs are
stubs; every other output is an internal wire to the parent. At a branch the
three incident positions are the output, left input and right input.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch.TrivalentTree

open PortGraph
open scoped Classical

variable {K V : Type*} {d : V → ℕ} {q : ℕ}

/-- The leaf addresses in left-to-right order, including repeated labels at distinct addresses. -/
def leafPaths : {a : ℕ} → TrivalentTree K d a → List (List Bool)
  | _, .port _ => [[]]
  | _, .branch _ l r => l.leafPaths.map (false :: ·) ++ r.leafPaths.map (true :: ·)

@[simp] theorem leafPaths_length (t : TrivalentTree K d q) : t.leafPaths.length = t.labels.length := by
  induction t <;> simp [leafPaths, labels, *]

theorem leafPaths_nodup (t : TrivalentTree K d q) : t.leafPaths.Nodup := by
  induction t with
  | port => simp [leafPaths]
  | branch B l r hl hr =>
    rw [leafPaths, List.nodup_append]
    exact ⟨hl.map List.cons_injective, hr.map List.cons_injective, by simp⟩

theorem cons_mem_leaves {a i j : ℕ} (B : TriTable K a i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) (b : Bool) (p : List Bool) :
    b :: p ∈ (branch B l r).leafPaths ↔ if b then p ∈ r.leafPaths else p ∈ l.leafPaths := by
  cases b <;> simp [leafPaths]

theorem nil_not_mem_leaves {a i j : ℕ} (B : TriTable K a i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) : [] ∉ (branch B l r).leafPaths := by
  simp [leafPaths]

theorem leaf_not_branch (t : TrivalentTree K d q) {p : List Bool}
    (hp : p ∈ t.leafPaths) : p ∉ t.branchAddresses := by
  induction t generalizing p with
  | port => simp [branchAddresses]
  | branch B l r hl hr =>
    cases p with
    | nil => exact False.elim (nil_not_mem_leaves B l r hp)
    | cons b p => cases b <;> simp_all [cons_mem_leaves]

theorem leaf_parent (t : TrivalentTree K d q) {p : List Bool}
    (hp : p ∈ t.leafPaths) (hn : p ≠ []) : p.dropLast ∈ t.branchAddresses := by
  induction t generalizing p with
  | port => simp [leafPaths, hn] at hp
  | branch B l r hl hr =>
    cases p with
    | nil => contradiction
    | cons b p =>
      by_cases h : p = []
      · subst p; simp
      rw [List.dropLast_cons_of_ne_nil h]
      cases b <;> simp_all [cons_mem_leaves]

/-- Both child paths exist at a branch. Branch addresses and leaf addresses are disjoint. -/
theorem child_mem (t : TrivalentTree K d q) {p : List Bool} (hp : p ∈ t.branchAddresses)
    (b : Bool) : p ++ [b] ∈ t.branchAddresses ∨ p ++ [b] ∈ t.leafPaths := by
  induction t generalizing p with
  | port => simp [branchAddresses] at hp
  | branch B l r hl hr =>
    cases p with
    | nil =>
      cases b
      · cases l <;> simp [branchAddresses, leafPaths]
      · cases r <;> simp [branchAddresses, leafPaths]
    | cons a p =>
      cases a <;> simp_all [cons_mem_leaves]

abbrev Leaf (t : TrivalentTree K d q) := {p : List Bool // p ∈ t.leafPaths}
abbrev Stub (t : TrivalentTree K d q) := Option t.Leaf

theorem leaf_nonempty (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) (p : t.Leaf) :
    p.val ≠ [] := fun he => t.leaf_not_branch p.property (he ▸ h)

/-- The root output touches the root and each leaf input touches its parent. -/
def attach (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) : t.Stub → t.Role
  | none => ⟨[],h⟩
  | some p => ⟨p.val.dropLast, t.leaf_parent p.property (t.leaf_nonempty h p)⟩

abbrev TreeEnd (t : TrivalentTree K d q) := (t.InternalWire × Bool) ⊕ t.Stub

/-- The output has index `none`, followed by indices `some false` and `some true`. -/
def endPosition (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) : t.TreeEnd → Option Bool
  | .inl (_,false) => none
  | .inl (w,true) => some (w.val.val.getLast w.property)
  | .inr none => none
  | .inr (some p) => some (p.val.getLast (t.leaf_nonempty h p))

/-- A branch's output belongs to the parent wire unless it is the root. -/
def openOutputEnd (t : TrivalentTree K d q) (v : t.Role) : t.TreeEnd :=
  if h : v.val = [] then .inr none else .inl (⟨v,h⟩,false)

/-- The left/right port connects either to the corresponding child branch or to the child stub. -/
def openChildEnd (t : TrivalentTree K d q) (v : t.Role) (b : Bool) : t.TreeEnd :=
  if h : v.val ++ [b] ∈ t.branchAddresses then
    .inl (⟨⟨v.val ++ [b],h⟩, by simp⟩,true)
  else .inr (some ⟨v.val ++ [b], (t.child_mem v.property b).resolve_left h⟩)

/-- Linear port numbers at a branch: 0 is the output, 1 is the left input
and 2 is the right input. This fixes the cyclic order used in the disk. -/
def slotOfPosition : Option Bool ≃ Fin 3 where
  toFun
    | none => 0
    | some false => 1
    | some true => 2
  invFun i := if i = 0 then none else some (i != 1)
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_TrivalentContour
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The oriented disk boundary of a trivalent tensor tree

A turn visits output, left input, and right input in that order. Crossing an
internal edge before turning visits the left subtree before the right one.
The root output and the leaf inputs are the unpaired darts of this walk.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch.TrivalentTree

open Equiv
open scoped Classical

variable {F V D : Type*} {d : V → ℕ} {q : ℕ}

/-- Progress to the next slot in the positive rotation. -/
def positivePosition : Perm (Option Bool) where
  toFun | none => some false | some false => some true | some true => none
  invFun | none => some true | some false => none | some true => some false
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

abbrev Slots (D : Type*) := List Bool → Option Bool → D

def descend (f : Slots D) (b : Bool) : Slots D := fun p => f (b :: p)

/-- `Run f a xs b` visits the entries of `xs` in order, starting at `a`, and ends
one step beyond the final entry at `b`. -/
inductive Run (f : D → D) : D → List D → D → Prop
  | nil (a : D) : Run f a [] a
  | cons {a b : D} {xs : List D} : Run f (f a) xs b → Run f a (a :: xs) b

theorem Run.append {f : D → D} {a b c : D} {xs ys : List D}
    (hx : Run f a xs b) (hy : Run f b ys c) : Run f a (xs ++ ys) c := by
  induction hx with
  | nil => exact hy
  | cons _ ih => exact .cons (ih hy)

theorem Run.one {f : D → D} {a b : D} (h : f a = b) : Run f a [a] b :=
  h ▸ Run.cons (Run.nil _)

theorem Run.get_next {f : D → D} {a b : D} {xs : List D} (r : Run f a xs b) :
    ∀ i (hi : i < xs.length), f xs[i] = (xs ++ [b])[i+1]'(by simp; omega) := by
  induction r with
  | nil => simp
  | @cons a b xs h ih =>
    intro i hi
    cases i with
    | zero =>
      cases h <;> rfl
    | succ i =>
      exact ih i (by simpa using hi)

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_TrivalentNamedContour
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Boundary names and numbered turns of a trivalent replacement

The names on the disk walk occur in the prescribed boundary order. Numbering
the slots as output, left, right identifies the disk's positive vertex rotation
with addition of one modulo three.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PlanarPatch.TrivalentTree

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
    (h : [] ∈ t.branchAddresses)

theorem slotOfPosition_positive (a : Option Bool) :
    slotOfPosition (positivePosition a) = finRotate 3 (slotOfPosition a) := by
  rcases a with _ | (_ | _) <;> decide

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_TrivalentRoleCoefficients
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local tables at the internal addresses of a trivalent tree -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j : ℕ}

/-- The local tensor with its output, ordered input dimensions, and subtrees. -/
structure BranchData (K : Type*) {V : Type*} (d : V → ℕ) where
  q : ℕ
  i : ℕ
  j : ℕ
  coeff : TriTable K q i j
  left : TrivalentTree K d i
  right : TrivalentTree K d j

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

def rootRole : (branch B l r).Role :=
  ⟨[], nil_mem_branchAddresses ..⟩

def leftRole (v : l.Role) : (branch B l r).Role :=
  ⟨false :: v.val, (left_mem_branchAddresses ..).mpr v.property⟩

def rightRole (v : r.Role) : (branch B l r).Role :=
  ⟨true :: v.val, (right_mem_branchAddresses ..).mpr v.property⟩

@[simp] theorem rootRole_val : (rootRole B l r).val = [] := rfl

@[simp] theorem leftRole_val (v : l.Role) : (leftRole B l r v).val = false :: v.val := rfl

@[simp] theorem rightRole_val (v : r.Role) : (rightRole B l r v).val = true :: v.val := rfl

/-- An internal address is the root or an internal address in exactly one child. -/
def branchRoleEquiv : (branch B l r).Role ≃ Unit ⊕ (l.Role ⊕ r.Role) where
  toFun
    | ⟨[], _⟩ => .inl ()
    | ⟨false :: p, h⟩ => .inr (.inl ⟨p, (left_mem_branchAddresses ..).mp h⟩)
    | ⟨true :: p, h⟩ => .inr (.inr ⟨p, (right_mem_branchAddresses ..).mp h⟩)
  invFun
    | .inl _ => rootRole B l r
    | .inr (.inl v) => leftRole B l r v
    | .inr (.inr v) => rightRole B l r v
  left_inv := by
    rintro ⟨_ | ⟨b,p⟩, _⟩
    · rfl
    · cases b <;> rfl
  right_inv := by
    rintro (⟨⟩ | (v | v)) <;> rfl

@[simp] theorem branchRoleEquiv_rootRole :
    branchRoleEquiv B l r (rootRole B l r) = .inl () := rfl

@[simp] theorem branchRoleEquiv_leftRole (v : l.Role) :
    branchRoleEquiv B l r (leftRole B l r v) = .inr (.inl v) := rfl

@[simp] theorem branchRoleEquiv_rightRole (v : r.Role) :
    branchRoleEquiv B l r (rightRole B l r v) = .inr (.inr v) := rfl

@[simp] theorem branchRoleEquiv_symm_root :
    (branchRoleEquiv B l r).symm (.inl ()) = rootRole B l r := rfl

@[simp] theorem branchRoleEquiv_symm_left (v : l.Role) :
    (branchRoleEquiv B l r).symm (.inr (.inl v)) = leftRole B l r v := rfl

@[simp] theorem branchRoleEquiv_symm_right (v : r.Role) :
    (branchRoleEquiv B l r).symm (.inr (.inr v)) = rightRole B l r v := rfl

end

/-- Recover the actual ordered coefficient tensor at an internal address. -/
def branchAt : {q : ℕ} → (t : TrivalentTree K d q) → t.Role → BranchData K d
  | _, .port _, ⟨_, h⟩ => False.elim (Finset.notMem_empty _ h)
  | _, .branch B l r, ⟨[], _⟩ => ⟨_, _, _, B, l, r⟩
  | _, .branch _ l _, ⟨false :: p, h⟩ =>
    l.branchAt ⟨p, (left_mem_branchAddresses ..).mp h⟩
  | _, .branch _ _ r, ⟨true :: p, h⟩ =>
    r.branchAt ⟨p, (right_mem_branchAddresses ..).mp h⟩

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

@[simp] theorem branchAt_rootRole :
    (branch B l r).branchAt (rootRole B l r) = ⟨q, i, j, B, l, r⟩ := rfl

@[simp] theorem branchAt_leftRole (v : l.Role) :
    (branch B l r).branchAt (leftRole B l r v) = l.branchAt v := rfl

@[simp] theorem branchAt_rightRole (v : r.Role) :
    (branch B l r).branchAt (rightRole B l r v) = r.branchAt v := rfl

end

end PlanarPatch.TrivalentTree

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_TrivalentOpenContraction
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient contraction on the internal wires of a trivalent tree

All internal wires may use the same upper bound on their index dimensions.
A local ternary table vanishes outside its three original index ranges. Summing
over shared indices then gives the recursive evaluation at every boundary tuple.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j D : ℕ}

/-- The input index at a leaf address. Values at addresses that are not leaves
are immaterial to contraction. -/
def leafRead (x : ∀ v, Fin (d v)) : {q : ℕ} → TrivalentTree K d q → List Bool → ℕ
  | _, .port v, [] => (x v).val
  | _, .branch _ l _, false :: p => leafRead x l p
  | _, .branch _ _ r, true :: p => leafRead x r p
  | _, _, _ => 0

/-- The index on the output of the subtree at an address. -/
def wireRead (t : TrivalentTree K d q) (x : ∀ v, Fin (d v)) (y : t.Role → Fin D)
    (p : List Bool) : ℕ :=
  if h : p ∈ t.branchAddresses then (y ⟨p, h⟩).val else t.leafRead x p

/-- Boundary and internal indices on the output of a subtree when the root is fixed. -/
def fixedRead (t : TrivalentTree K d q) (x : ∀ v, Fin (d v)) (c : Fin q)
    (y : t.InternalWire → Fin D) (p : List Bool) : ℕ :=
  if h0 : p = [] then c.val else
    if h : p ∈ t.branchAddresses then (y ⟨⟨p, h⟩, h0⟩).val else t.leafRead x p

variable [CommSemiring K]

/-- Zero-extension of a coefficient to ambient integer coordinates. -/
def BranchData.paddedCoeff (A : BranchData K d) (a b c : ℕ) : K :=
  if ha : a < A.q then if hb : b < A.i then if hc : c < A.j then
    A.coeff ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ else 0 else 0 else 0

/-- Product of the ternary coefficients for a complete assignment to the
outputs of all branches, including the root. -/
def roleProduct (t : TrivalentTree K d q) (x : ∀ v, Fin (d v))
    (y : t.Role → Fin D) : K :=
  ∏ v : t.Role, (t.branchAt v).paddedCoeff (t.wireRead x y v.val)
    (t.wireRead x y (v.val ++ [false])) (t.wireRead x y (v.val ++ [true]))

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

/-- The output at the branch root and the assignments in the two subtrees
are independent. -/
def branchAssignments :
    ((branch B l r).Role → Fin D) ≃ Fin D × ((l.Role → Fin D) × (r.Role → Fin D)) where
  toFun y := (y (rootRole B l r), y ∘ leftRole B l r, y ∘ rightRole B l r)
  invFun z v := match branchRoleEquiv B l r v with
    | .inl _ => z.1
    | .inr (.inl a) => z.2.1 a
    | .inr (.inr b) => z.2.2 b
  left_inv y := by
    funext v
    obtain ⟨⟨⟩ | (a | a), rfl⟩ := (branchRoleEquiv B l r).symm.surjective v <;> rfl
  right_inv z := rfl

end

/-- Split the root coordinate from the assignment on the nonroot wires. -/
def rootAssignments (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) :
    (t.Role → Fin D) ≃ Fin D × (t.InternalWire → Fin D) where
  toFun y := (y ⟨[], h⟩, fun e => y e.val)
  invFun z v := if hp : v.val = [] then z.1 else z.2 ⟨v, hp⟩
  left_inv y := by
    funext v
    dsimp only
    split_ifs with hv
    · exact congrArg y (Subtype.ext hv.symm)
    · rfl
  right_inv z := by
    refine Prod.ext (by simp) ?_
    funext e
    simp [e.property]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_CompleteMapLabelsViews
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform type and edge tables for port-walk certificates

At each vertex a test reads its complete claimed view. Every occupied slot
compares its suffix with the truncated view at its opposite endpoint.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph
open PlanarCertSize

namespace PortView

def shorten {A : Type*} : {r s : ℕ} → (s ≤ r) → PortView A r → PortView A s
  | 0, 0, _, z => z
  | r+1, s, h, z => if h' : s ≤ r then shorten h' (truncate r z)
      else cast (congrArg (PortView A) (by omega : r+1 = s)) z

end PortView

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_ReplacementOldMap
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Expanding local patch records to a certified old map

The saved slots on the records give a consecutive numbering on the expanded
graph. A passing exterior edge reads the named stubs at both endpoints.
Together with the internal checks in each record these are exactly the old
map verifier on the glued graph, including both ends of internal loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {J A : Type}
  {K : ℕ}

def fiberSlot {V : Type} {F : V → Type} (v : V) :
    {q : Σ v, F v // q.1 = v} ≃ F v where
  toFun := fun ⟨⟨_,i⟩,h⟩ => h ▸ i
  invFun i := ⟨⟨v,i⟩, rfl⟩
  left_inv := by rintro ⟨⟨_,i⟩,rfl⟩; rfl
  right_inv _ := rfl

theorem fiberSlot_val {V : Type} {F : V → ℕ} (v : V)
    (q : {q : Σ v, Fin (F v) // q.1 = v}) : (fiberSlot v q).val = q.val.2.val := by
  rcases q with ⟨⟨_,i⟩,rfl⟩
  rfl

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_PlanarAssemblyIncidence
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Darts of a glued ribbon graph

In occurrence coordinates each vertex rotation is computed in its own piece.
Internal wires switch their two sides in the piece. Exterior wires switch two
named stubs according to the common boundary pairing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm

namespace PortGraph

theorem finCongr_rotate {m n : ℕ} (h : m = n) (x : Fin m) :
    finCongr h (finRotate m x) = finRotate n (finCongr h x) := by subst n; rfl

namespace StubPairing

universe u
variable {J : Type u}
  {S : J → Type u}
  (C : StubPairing S)

variable [∀ j, Fintype (S j)]

variable [Fintype J]

omit [∀ j, Fintype (S j)]

section OccurrenceCycles

variable {D I : Type*} {L : I → Type*}
    (e : D ≃ Σ i, L i) (g : Perm D) (p : ∀ i, Perm (L i))
    (h : ∀ d, e (g d) = Equiv.sigmaCongrRight p (e d))

include h

variable [Fintype D] [Fintype I] [∀ i, Fintype (L i)] [DecidableEq D] [∀ i, DecidableEq (L i)]

/-- The support consists exactly of the moved darts in each piece. -/
theorem support_card_of_piecePerm : g.support.card = ∑ i, (p i).support.card := by
  let forget : (Σ i, ↥(p i).support) → Σ i, L i := fun z => ⟨z.1,z.2.val⟩
  have inj : Function.Injective forget := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    obtain rfl : i = j := congrArg Sigma.fst he
    exact congrArg (Sigma.mk i) (Subtype.ext (Sigma.mk.inj_iff.mp he).2.eq)
  let a : ↥g.support ≃ Σ i, ↥(p i).support :=
    { toFun := fun ⟨d,hd⟩ => ⟨(e d).1, (e d).2, mem_support.mpr fun hh =>
        mem_support.mp hd (e.injective ((h d).trans (congrArg (Sigma.mk _) hh)))⟩
      invFun := fun ⟨i,d⟩ => ⟨e.symm ⟨i,d.val⟩, mem_support.mpr fun he =>
        mem_support.mp d.property (by
          have ht := (h (e.symm ⟨i,d.val⟩)).symm.trans (congrArg e he)
          simp only [Equiv.apply_symm_apply] at ht
          exact (Sigma.mk.inj_iff.mp ht).2.eq)⟩
      left_inv := fun d => Subtype.ext (e.symm_apply_apply d.val)
      right_inv := by
        rintro ⟨i,⟨d,hd⟩⟩
        exact inj (e.apply_symm_apply _) }
  simpa only [Fintype.card_coe, Fintype.card_sigma] using Fintype.card_congr a

end OccurrenceCycles

end StubPairing

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarPatch_TrivalentVertexCycles
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Vertex cycles and internal darts of a trivalent replacement tree -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm
namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)

theorem positivePosition_sameCycle (x y : Option Bool) :
    positivePosition.SameCycle x y := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarSurgery_PlanarFirstReturn
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Face cycles after suppressing the internal ports of a patch

Each patch contour encounters a genuine stub. Collapse a walk of unmarked
ports to the first stub reached in the forward direction. When the actual
external edges are paired, this gives a bijection between the face cycles on
all darts and the face cycles of the stub permutation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarSurgery

open Equiv Equiv.Perm

variable {D S : Type*} [Fintype D] (p : Perm D) (j : S ↪ D)

/-- Each contour has a marked port. -/
def Covers : Prop := ∀ x : D, ∃ s : S, p.SameCycle x (j s)

variable (hc : Covers p j)

include hc in
theorem eventually_marked (x : D) : ∃ n : ℕ, (p ^ n) x ∈ Set.range j := by
  obtain ⟨s, hs⟩ := hc x
  obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
  exact ⟨n,s,hn.symm⟩

open scoped Classical in
def arrivalTime (x : D) := Nat.find (eventually_marked p j hc x)

theorem arrival_mem (x : D) : (p ^ arrivalTime p j hc x) x ∈ Set.range j := by
  classical
  exact Nat.find_spec (eventually_marked p j hc x)

theorem arrival_min {x : D} {n : ℕ} (h : (p ^ n) x ∈ Set.range j) :
    arrivalTime p j hc x ≤ n := by
  classical
  exact Nat.find_min' (eventually_marked p j hc x) h

/-- The first marked stub at or after the specified dart. -/
def firstStub (x : D) : S := (arrival_mem p j hc x).choose

theorem firstStub_spec (x : D) :
    j (firstStub p j hc x) = (p ^ arrivalTime p j hc x) x := (arrival_mem p j hc x).choose_spec

@[simp] theorem arrivalTime_mark (s : S) : arrivalTime p j hc (j s) = 0 :=
  Nat.eq_zero_of_le_zero (arrival_min p j hc (n := 0) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))

@[simp] theorem firstStub_mark (s : S) : firstStub p j hc (j s) = s := by
  apply j.injective
  simp [firstStub_spec]

theorem arrivalTime_advance {x : D} (hx : x ∉ Set.range j) :
    arrivalTime p j hc x = arrivalTime p j hc (p x) + 1 := by
  have hn : arrivalTime p j hc x ≠ 0 := by
    intro h
    have := arrival_mem p j hc x
    exact hx (by simpa [h] using this)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hl := arrival_mem p j hc x
  rw [hk, pow_succ, mul_apply] at hl
  have h₁ := arrival_min p j hc hl
  have h₂ := arrival_min p j hc (n := arrivalTime p j hc (p x) + 1) (x := x)
    (by simpa only [pow_succ, mul_apply] using arrival_mem p j hc (p x))
  omega

theorem firstStub_advance {x : D} (hx : x ∉ Set.range j) :
    firstStub p j hc (p x) = firstStub p j hc x := by
  apply j.injective
  rw [firstStub_spec, firstStub_spec, arrivalTime_advance p j hc hx, pow_succ, mul_apply]

variable [Fintype S]

theorem nextSurjective : Function.Surjective (fun s : S => firstStub p j hc (p (j s))) := by
  let f := fun s : S => firstStub p j hc (p (j s))
  have closed (x : D) (hin : firstStub p j hc x ∈ Set.range f) : firstStub p j hc (p x) ∈ Set.range f := by
    by_cases h : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := h
      exact ⟨s,rfl⟩
    · rwa [firstStub_advance p j hc h]
  intro s
  have start : firstStub p j hc (p (j s)) ∈ Set.range f := ⟨s,rfl⟩
  have iter (n : ℕ) : firstStub p j hc ((p ^ n) (p (j s))) ∈ Set.range f := by
    induction n with
    | zero => simpa only [pow_zero, one_apply] using start
    | succ n ih => simpa only [pow_succ', mul_apply] using closed _ ih
  obtain ⟨n, hn⟩ := (SameCycle.rfl (f := p) (x := j s)).apply_right.symm.exists_nat_pow_eq
  change s ∈ Set.range f
  simpa only [hn, firstStub_mark] using iter n

/-- First positive return on marked ports, in the orientation of the contour. -/
def onStubs : Perm S := Equiv.ofBijective (fun s => firstStub p j hc (p (j s)))
  ⟨(Finite.surjective_iff_bijective.mp (nextSurjective p j hc)).1, nextSurjective p j hc⟩

@[simp] theorem onStubs_apply (s : S) : onStubs p j hc s = firstStub p j hc (p (j s)) := rfl

variable (e : Perm S) (g : Perm D) (hedge : ∀ s, g (j s) = p (j (e s)))
  (hghost : ∀ x, x ∉ Set.range j → g x = p x)

include hghost in
theorem full_firstStub (x : D) : g.SameCycle x (j (firstStub p j hc x)) := by
  induction x using (measure (arrivalTime p j hc)).wf.induction with
  | h x ih =>
    by_cases h : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := h
      rw [firstStub_mark]
    · have hdecr : arrivalTime p j hc (p x) < arrivalTime p j hc x := by
        rw [arrivalTime_advance p j hc h]
        exact Nat.lt_succ_self _
      have hi := ih (p x) hdecr
      rw [firstStub_advance p j hc h] at hi
      apply (SameCycle.rfl (f := g) (x := x)).apply_right.trans
      rwa [hghost x h]

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarSurgery_PlanarReturnEmbedding
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The return permutation inside each glued occurrence -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarSurgery

open Equiv Equiv.Perm

variable {D A S T : Type*} [Fintype D] [Fintype A] (p : Perm D) (q : Perm A)
  (j : S ↪ D) (k : T ↪ A) (hp : Covers p j) (hq : Covers q k)
  (ι : D → A) (ιs : S → T)
  (hturn : ∀ x, ι (p x) = q (ι x)) (hmark : ∀ s, ι (j s) = k (ιs s))
  (hreflect : ∀ x, ι x ∈ Set.range k → x ∈ Set.range j)

include hturn hmark hreflect in
theorem firstStub_map (x : D) : firstStub q k hq (ι x) = ιs (firstStub p j hp x) := by
  induction x using (measure (arrivalTime p j hp)).wf.induction with
  | h x ih =>
    by_cases hx : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := hx
      rw [hmark, firstStub_mark, firstStub_mark]
    · have h₁ : ι x ∉ Set.range k := fun h => hx (hreflect x h)
      have h₂ : arrivalTime p j hp (p x) < arrivalTime p j hp x := by
        rw [arrivalTime_advance p j hp hx]
        exact Nat.lt_succ_self _
      rw [← firstStub_advance q k hq h₁, ← hturn, ← firstStub_advance p j hp hx]
      exact ih _ h₂

include hturn hmark hreflect in
theorem onStubs_map [Fintype S] [Fintype T] (s : S) :
    onStubs q k hq (ιs s) = ιs (onStubs p j hp s) := by
  rw [onStubs_apply, ← hmark, ← hturn]
  exact firstStub_map p q j k hp hq ι ιs hturn hmark hreflect _

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PlanarSurgery_PlanarReturnWord
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The boundary word of a first-return permutation

Filter the oriented contour word to its named stubs. At every surviving
letter the next surviving letter is the first marked port reached after
a positive step. Rotating the word treats its closing gap in the same way.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarSurgery
open Equiv Equiv.Perm

variable {D S : Type*} [DecidableEq D] [Fintype D]
    (p : Perm D) (j : S ↪ D) (hc : Covers p j)
    (read : D → Option S) (hr : Function.IsPartialInv j read)

include hr in
omit [DecidableEq D] [Fintype D] in
theorem filter_nodup {w : List D} (hw : w.Nodup) : (w.filterMap read).Nodup :=
  hw.filterMap fun x y s hx hy => ((hr s x).mp hx).symm.trans ((hr s y).mp hy)

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_PortWiringClass
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The tensor class of an arbitrary finite port wiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph

open SiteTensor
open scoped Classical BigOperators

variable {V E : Type}
  (K : Type*)
  [Field K]
  [Fintype V]
  [Nonempty V]
  [Fintype E]
  (A : E → Type)
  [∀ e, Fintype (A e)]

def endBit (j : Fin 2) : Bool := j != 0

def endIndex : Bool → Fin 2
  | false => 0
  | true => 1

theorem bit_index (b : Bool) : endBit (endIndex b) = b := by cases b <;> rfl

theorem index_bit (j : Fin 2) : endIndex (endBit j) = j := by fin_cases j <;> rfl

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_BoundedPatchReplacementClosure
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closing the named stubs of a patch

Each stub acquires its own polygon vertex carrying an identity matrix. The
old vertices and the stub vertices can occupy any prescribed polygon sites.
Closing the stubs this way does not change the value for any boundary indices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
noncomputable section

namespace PortGraph

open PlanarPatch

variable {V E B J : Type*}
  (attach : B → V)
  (order : V ⊕ B ≃ J)

/-- The cyclic polygon order lists precisely the named stubs, skipping ordinary vertices. -/
def stubLabel (order : V ⊕ B ≃ J) (i : J) : Option B :=
  (order.symm i).elim (fun _ => none) some

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_BoundedPatchReplacementOrder
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing a prescribed stub order by a polygon numbering -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph

variable {V B : Type*} {m b : ℕ}

def polygonOrder (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    V ⊕ B ≃ Fin (m+b+1) := (old.sumCongr stubs).trans finSumFinEquiv

@[simp] theorem polygonOrder_root (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    polygonOrder old stubs (.inr (stubs.symm (Fin.last b))) = Fin.last (m+b) := by
  simp [polygonOrder, finSumFinEquiv_apply_right]

end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_CompleteMapLabelsFace
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform one-edge tests for the face records

The proposed minimum is a pair of integers. Descent of the stated distance
forces it to be the code of an actual dart even on a malformed input.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize

variable {N : ℕ} {A D : Type*}

/-- Cyclically turn at the arrival end, using the type carried by that vertex. -/
def nextSlot (degree : ℕ) (i : Fin 4) : Fin 4 :=
  if h : i.val < degree ∧ degree ≤ 4 then
    Fin.castLE h.2 (finRotate degree ⟨i.val,h.1⟩) else 0

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_CompleteMapLabelsDecode
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding the minimum on each face from the one-edge equations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize Equiv.Perm

variable {N : ℕ}

variable {D : Type*}
  (φ : Equiv.Perm D)
  (dist : D → ℕ)

/-- Decode by actually walking forward the reported number of steps. -/
def decodeFace (d : D) : D × ℕ := ((φ ^ dist d) d, dist d)

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_CompleteMapLabelsPatchObservation
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One-step records throughout the ball observed by a map label -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {V E : Type*}
  [Fintype V]
  [Fintype E]
  [DecidableEq V]

variable {A : Type*}

/-- Keep the centered one-step view of every vertex reached in at most `r` steps. -/
def patchRows : (r : ℕ) → PortView A (r+1) → Finset (PortView A 1)
  | 0, z => {z}
  | r+1, z => by
      classical
      exact insert (PortView.shorten (show 1 ≤ r+1+1 by omega) z)
        (Finset.univ.biUnion fun i : Fin 4 =>
          match z.2 i with
          | none => ∅
          | some (_,s) => patchRows r s)

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_PatchRoleHeader
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Header bits and gates for the patch replacement catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph


/-- Encode the actual dependent family of record/list-position/role triples.
The factor for the list position contributes exactly one copy of the old
width to each endpoint's header. -/
theorem card_replacement_roles {R : Type*} [Fintype R] {n w tokens c b : ℕ}
    (hn : 0 < n) (hr : Fintype.card R ≤ (2*n)^tokens)
    (L : R → ℕ) (hL : ∀ r, L r ≤ 2^(w+c))
    (roles : (j : (r : R) × Fin (L r)) → Type*) [∀ j, Fintype (roles j)]
    (hroles : ∀ j, Fintype.card (roles j) ≤ b) :
    Fintype.card ((j : (r : R) × Fin (L r)) × roles j) ≤
      2^(w + (tokens+c+b)*Nat.clog 2 (2*n)) := by
  let ℓ := Nat.clog 2 (2*n)
  have hℓ : 1 ≤ ℓ := Nat.clog_pos (by decide) (by omega)
  have hr' : Fintype.card R ≤ 2^(tokens*ℓ) :=
    hr.trans (by
      rw [mul_comm tokens, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have hJ : Fintype.card ((r : R) × Fin (L r)) ≤ Fintype.card R * 2^(w+c) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _r : R, 2^(w+c) := Finset.sum_le_sum fun r _ => by simpa using hL r
      _ = _ := by simp
  calc
    _ = ∑ j, Fintype.card (roles j) := Fintype.card_sigma
    _ ≤ ∑ _j : (r : R) × Fin (L r), b := Finset.sum_le_sum fun j _ => hroles j
    _ = Fintype.card ((r : R) × Fin (L r)) * b := by simp
    _ ≤ (2^(tokens*ℓ) * 2^(w+c)) * 2^b :=
      Nat.mul_le_mul (hJ.trans (Nat.mul_le_mul_right _ hr')) Nat.lt_two_pow_self.le
    _ ≤ _ := by
      simp only [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change tokens * ℓ + (w+c) + b ≤ w+(tokens+c+b)*ℓ
      nlinarith only [Nat.mul_le_mul_left c hℓ, Nat.mul_le_mul_left b hℓ]

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_PlanarPatchRecordExtract
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the canonical old record from an induced patch

The vertex slots are the patch in increasing order of its certified names.
The actual wire determines its two numbered ports, and both are paired in
the record precisely when both endpoint vertices are in the patch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {V E A : Type*}
  [Fintype V]
  [Fintype E]
  [DecidableEq V]
  {n K : ℕ}
  (old : Fin n ↪ V)

/-- List a patch in increasing order of its distinct old vertex names. -/
def slotOrder (P : Finset V) (name : V ↪ ℕ) : Fin P.card ≃ ↥P :=
  let : LinearOrder ↥P := LinearOrder.lift' (fun v : P => name v) (name.injective.comp Subtype.val_injective)
  (Fintype.orderIsoFinOfCardEq ↥P (Fintype.card_coe _)).toEquiv

omit [Fintype V] [DecidableEq V] in
theorem slotOrder_strict (P : Finset V) (name : V ↪ ℕ) :
    StrictMono (fun i => name ((slotOrder P name i).val)) := by
  let : LinearOrder ↥P := LinearOrder.lift' (fun v : P => name v) (name.injective.comp Subtype.val_injective)
  exact (Fintype.orderIsoFinOfCardEq ↥P (Fintype.card_coe _)).strictMono

/-- The canonical injection of old vertices indexed by their record slots. -/
def slots (P : Finset V) (name : V ↪ ℕ) : Fin P.card ↪ V :=
  (slotOrder P name).toEmbedding.trans (Function.Embedding.subtype _)

omit [Fintype V] [DecidableEq V] in
theorem mem_slots_iff (P : Finset V) (name : V ↪ ℕ) (x : V) :
    (∃ i, slots P name i = x) ↔ x ∈ P := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (slotOrder P name i).property
  · intro h
    exact ⟨(slotOrder P name).symm ⟨x,h⟩, congrArg Subtype.val ((slotOrder P name).apply_symm_apply _)⟩

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_RecordReplacementContour
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The spanning-tree contour of a single numbered record

The vertex rotation reads the recorded slot numbers cyclically. Kruskal considers
internal wires in lexicographic order of their tail darts. On a connected record,
crossing just the retained wires and then turning gives one orbit on all darts.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm

namespace PortGraph.PatchShape

variable {K : ℕ}

theorem rotate_sameCycle {n : ℕ} (a b : Fin n) : (finRotate n).SameCycle a b := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    cases n with
    | zero => exact (show a = b by apply Fin.ext; omega).sameCycle _
    | succ n => exact isCycle_finRotate.sameCycle (by simp) (by simp)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SpectralNormalization
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Normalized spectral evaluations on a subset of sites

A multiplicative subadditive evaluation monotone under inclusion of summands
becomes additive after taking the reciprocal diagonal power. This gives the
normalization on a subset of positive diameter in the manuscript.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset
open scoped NNReal

variable {A : Type*} [CommSemiring A] (v : A →* ℝ≥0) {p : ℝ} (hp : 0 < p)
  (hnat : ∀ n : ℕ, 0 < n → v (n : A) = (n : ℝ≥0) ^ p)

/-- Reciprocal diagonal power on a subset of positive diagonal price. -/
noncomputable def normalizeSpectral (p : ℝ) : A →* ℝ≥0 := (NNReal.rpowMonoidHom p⁻¹).comp v

include hp hnat in
theorem normalizeSpectral_natCast (n : ℕ) (hn : 0 < n) :
    normalizeSpectral v p (n : A) = (n : ℝ≥0) := by
  change v (n : A) ^ p⁻¹ = _
  rw [hnat n hn, ← NNReal.rpow_mul, mul_inv_cancel₀ hp.ne', NNReal.rpow_one]

include hp hnat in
/-- The reciprocal power of a multiplicative, subadditive evaluation whose
value increases on adjoining direct summands is additive. -/
theorem normalizeSpectral_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (hadd : ∀ x y, v (x + y) ≤ v x + v y) (hsub : ∀ x y, v x ≤ v (x + y)) (x : ι → A) :
    normalizeSpectral v p (∑ i, x i) = ∑ i, normalizeSpectral v p (x i) := by
  classical
  let w := normalizeSpectral v p
  let a := ∑ i, x i
  let b := ∑ i, w (x i)
  have hw (z : A) : w z ^ p = v z := by
    change (v z ^ p⁻¹) ^ p = v z
    rw [← NNReal.rpow_mul, inv_mul_cancel₀ hp.ne', NNReal.rpow_one]
  have hpow (m : ℕ) : v a ^ m ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι * (b ^ p)^m ∧
      b^m ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι * (w a)^m := by
    let J := (univ : Finset ι).piAntidiag m
    let t (k : ι → ℕ) : A := (Nat.multinomial univ k : A) * ∏ i, (x i)^(k i)
    have ha : a ^ m = ∑ k ∈ J, t k := Finset.sum_pow_eq_sum_piAntidiag univ x m
    have hb : b ^ m = ∑ k ∈ J, w (t k) := by
      dsimp only [b]
      rw [Finset.sum_pow_eq_sum_piAntidiag]
      apply Finset.sum_congr rfl
      intro k _
      simp only [t, map_mul, map_prod, map_pow]
      rw [show w (Nat.multinomial univ k : A) = (Nat.multinomial univ k : ℝ≥0) from
        normalizeSpectral_natCast v hp hnat _ (Nat.multinomial_pos univ k)]
    have hcard : (J.card : ℝ≥0) ≤ ((m : ℝ≥0) + 1)^Fintype.card ι := by
      exact_mod_cast degreeProfiles_card_le (ι := ι) m
    constructor
    · have hterm (k : ι → ℕ) (hk : k ∈ J) : v (t k) ≤ (b ^ p)^m := by
        rw [← hw, ← NNReal.rpow_mul_natCast, mul_comm p (m : ℝ), NNReal.rpow_natCast_mul]
        apply NNReal.rpow_le_rpow _ hp.le
        rw [hb]
        exact Finset.single_le_sum (f := fun j => w (t j)) (fun _ _ => by positivity) hk
      rw [← map_pow, ha]
      calc
        v (∑ k ∈ J, t k) ≤ ∑ k ∈ J, v (t k) :=
          Finset.le_sum_nonempty_of_subadditive v hadd (degreeProfiles_nonempty m) t
        _ ≤ ∑ _k ∈ J, (b^p)^m := sum_le_sum hterm
        _ = (J.card : ℝ≥0) * (b^p)^m := by simp
        _ ≤ _ := by gcongr
    · have hterm (k : ι → ℕ) (hk : k ∈ J) : w (t k) ≤ (w a)^m := by
        rw [← map_pow, ha, ← J.add_sum_erase t hk]
        exact NNReal.rpow_le_rpow (hsub _ _) (inv_nonneg.mpr hp.le)
      rw [hb]
      calc
        ∑ k ∈ J, w (t k) ≤ ∑ _k ∈ J, (w a)^m := sum_le_sum hterm
        _ = (J.card : ℝ≥0) * (w a)^m := by simp
        _ ≤ _ := by gcongr
  change w a = b
  apply le_antisymm
  · apply (NNReal.rpow_le_rpow_iff hp).mp
    rw [hw]
    exact nnreal_le_of_pow_le_polynomial_mul_pow _ fun m _ => (hpow m).1
  · exact nnreal_le_of_pow_le_polynomial_mul_pow _ fun m _ => (hpow m).2

include hp hnat in
/-- Normalization produces the semiring homomorphism of the restricted
spectrum when the evaluation vanishes at zero. -/
noncomputable def normalizeSpectralHom (hzero : v 0 = 0)
    (hadd : ∀ x y, v (x + y) ≤ v x + v y) (hsub : ∀ x y, v x ≤ v (x + y)) : A →+* ℝ≥0 where
  __ := normalizeSpectral v p
  map_zero' := by
    change v 0 ^ p⁻¹ = 0
    rw [hzero, NNReal.zero_rpow (inv_ne_zero hp.ne')]
  map_add' a b := by
    simpa [Fin.sum_univ_two] using normalizeSpectral_sum v hp hnat hadd hsub ![a, b]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PriceMetricQuotient
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing zero distances from spectral placements

The transport inequality makes finite tensor prices independent of the choice
of representatives of points of the metric separation quotient.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SpectralPlacementPrices

open SiteTensor

variable {X K : Type*} [PseudoMetricSpace X] [Field K]

noncomputable def representative (x : SeparationQuotient X) : X :=
  (SeparationQuotient.surjective_mk x).choose

theorem mk_representative (x : SeparationQuotient X) :
    SeparationQuotient.mk (representative x) = x :=
  (SeparationQuotient.surjective_mk x).choose_spec

theorem isometry_representative : Isometry (representative (X := X)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← SeparationQuotient.dist_mk, mk_representative, mk_representative]

/-- Every pseudometric spectral placement descends to the metric quotient. -/
noncomputable def separationQuotient (P : SpectralPlacementPrices K X) :
    SpectralPlacementPrices K (SeparationQuotient X) :=
  P.pullback representative isometry_representative

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SiteTensor_ExtensionGenerator
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring the two wires incident to a new party -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor

variable {I : Type*} (K : Type*) [Field K]

abbrev wireFiber (a : I) (s : Option I) :=
  {j : Fin 2 // ![none, some a] j = s}

theorem wireFiber_ext (a : I) (s : Option I) (u v : wireFiber a s) : u = v := by
  apply Subtype.ext
  have h := u.property.trans v.property.symm
  rcases u with ⟨u, _⟩
  rcases v with ⟨v, _⟩
  fin_cases u <;> fin_cases v <;> simp_all

theorem wireFiber_eq {a i : I} (j : wireFiber a (some i)) : i = a := by
  obtain ⟨j, h⟩ := j
  fin_cases j <;> simp_all

def newLegEquiv (a : I) (A : Type) (s : Option I) :
    Option.rec A (fun i ↦ i = a → A) s ≃ (wireFiber a s → A) :=
  match s with
  | none =>
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f ⟨0, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ congrArg f (wireFiber_ext _ _ _ j) }
  | some i =>
    { toFun := fun f j ↦ f (wireFiber_eq j)
      invFun := fun g hi ↦ g ⟨1, by subst i; rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ congrArg f (wireFiber_ext _ _ _ j) }

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SiteTensor_ExtensionMatrix
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Endpoint matrices and their two wire bounds

A matrix on two occupied slots is obtained by applying its columns or its rows
to one end of an identity wire. All other tensor sites have trivial factors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace SiteTensor.Raw

variable {I K : Type*}

/-- A matrix placed at two named slots. The equality witnesses index exactly the
local factors present at a site. -/
def endpointMatrix (a b : I) (A B : Type) [Fintype A] [Fintype B] (M : A → B → K) :
    Raw.{0} I K :=
  ⟨fun i ↦ (i = a → A) × (i = b → B), fun _ ↦ Fintype.ofFinite _,
    fun x ↦ M ((x a).1 rfl) ((x b).2 rfl)⟩

variable [Fintype I] [Field K]

def endpointLegEquiv (a b i : I) (D : Type) :
    ({j : Fin 2 // ![a,b] j = i} → D) ≃ ((i = a → D) × (i = b → D)) where
  toFun x := (fun h ↦ x ⟨0,h.symm⟩, fun h ↦ x ⟨1,h.symm⟩)
  invFun x t := by
    obtain ⟨t,ht⟩ := t
    by_cases h : t = 0
    · exact x.1 ((h ▸ ht : ![a,b] (0 : Fin 2) = i).symm)
    · have h1 : t = 1 := by omega
      exact x.2 ((h1 ▸ ht : ![a,b] (1 : Fin 2) = i).symm)
  left_inv x := by
    funext ⟨t,ht⟩
    fin_cases t <;> rfl
  right_inv x := by rfl

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SiteTensor_IntervalGenerators
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price interpolation with two wires to a new site

A formal product records an old tensor, the numbers of copies of the two
new wires, and the number of copies of the full binary diagonal. Equal wire
counts give the products on which the contraction bound must be sharp.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor

variable {O T : Type*} [AddCommMonoid O] [AddCommMonoid T]

/-- Tensor product on the old tensors, with three independent copy counts. -/
abbrev IntervalMonomial (O : Type*) := O × ℕ × ℕ × ℕ

/-- Evaluate a formal product of an old tensor, two wires and a full diagonal. -/
def intervalEval (embed : O →+ T) (A B D : T) : IntervalMonomial O →+ T where
  toFun x := embed x.1 + x.2.1 • A + x.2.2.1 • B + x.2.2.2 • D
  map_zero' := by simp
  map_add' := by
    rintro ⟨x, m, n, k⟩ ⟨y, p, q, r⟩
    simp [add_nsmul]
    abel

/-- The target is additive, with prescribed prices on both new wires. -/
def intervalTarget (old : O →+ ℝ) (la lb : ℝ) : IntervalMonomial O →+ ℝ where
  toFun x := old x.1 + (x.2.1 : ℝ) * la + (x.2.2.1 : ℝ) * lb + (x.2.2.2 : ℝ)
  map_zero' := by simp
  map_add' := by
    rintro ⟨x, m, n, k⟩ ⟨y, p, q, r⟩
    simp [add_mul]
    ring

/-- Balanced products have the same number of copies of each wire. -/
def intervalBalanced (O : Type*) [AddCommMonoid O] : AddSubmonoid (IntervalMonomial O) where
  carrier := {x | x.2.1 = x.2.2.1}
  zero_mem' := rfl
  add_mem' := by
    rintro x y (hx : x.2.1 = x.2.2.1) (hy : y.2.1 = y.2.2.1)
    exact congrArg₂ (· + ·) hx hy

universe v

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Shorten
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moving the two crossing centers at smooth unit vectors

The shifted crossing supplies a lower bound on the larger of the two placement costs.
Testing it on small displacements gives the manuscript's squared dual norm inequality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open Filter Topology
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement. -/
def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_Sector
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine segments in a sector

For two constant-speed paths with exactly linear separation from one another,
interpolate between their equal-radius points as in the sector construction in
`curvature.tex`. Busemann convexity forces all parameter segments of this map
to be constant-speed geodesics. The radius domain may be a bounded interval
or the whole nonnegative half-line.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

variable {X : Type*} [MetricSpace X]

/-- Metric characterization of the point at parameter `t` on a segment. -/
def SectorFraction (a b z : X) (t : ℝ) : Prop :=
  dist a z = t * dist a b ∧ dist z b = (1-t) * dist a b

/-- Busemann convexity in its metric-fraction form. -/
def SectorBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b a' b' z w : X, ∀ t ∈ Icc (0 : ℝ) 1,
    SectorFraction a b z t → SectorFraction a' b' w t →
    dist z w ≤ (1-t) * dist a a' + t * dist b b'

/-- Parameter domain of the sector with allowable radii `D`. -/
def sectorDomain (D : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ D}

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_ShiftedCrossing_ShortenFinite
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite two-center estimate for shifted crossing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace ShiftedCrossing

open SiteTensor

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]

def ends (v : E) : Fin 2 → E := ![v,-v]

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SiteTensor_Nodes
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Placed tensors in the two-endpoint coupling proof

A wire split keeps the first mark free and appends an exterior column and row
at fixed sites. Keeping the other free index among the background legs allows
one tensor to be evaluated at all four choices of the two endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

/-- A nonzero node of the binary-wire splitting argument. Both marks can
be moved independently. The offset is the cost of exterior wires added by
earlier splits. -/
structure WireNode (K : Type*) [Field K] (J : Type) (Q : ℕ) where
  I : Type
  [finiteI : Fintype I]
  A : I → Type
  [finiteA : ∀ i, Fintype (A i)]
  other : I
  site : I → J
  T : (∀ i, A i) → Fin Q → K
  nonzero : (marked A (Fin Q) T).coeff ≠ 0
  offset : ℝ

attribute [instance] WireNode.finiteI WireNode.finiteA

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_RecordReplacementSmall
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The one-role patch coefficient and its circuit

The coefficient of the unique role is the entire old patch evaluated at the
named boundary tuple. The common word width can exceed the old stub width.
Out-of-range tuples read a zero entry from the same batch circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.ReplacementTemplate

open PlanarPatch Arithmetic

variable {B : Type} (direction : B → Bool) {q D : ℕ} {R : Type*}

/-- A boundary tuple in the common wire alphabet selects an old entry exactly
when all its coordinates lie in the old alphabet. -/
def padStubs [Zero R] (U : (B → Fin q) → R) (x : B → Fin D) : R :=
  if h : ∀ b, (x b).val < q then U (fun b => ⟨(x b).val,h b⟩) else 0

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_UniformDecorations_UniformDecorations
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform local tables on numbered port graphs

A wire carries its tensor index and a header for each endpoint. Headers have
a fixed size independent of the graph. The local table sees only its root
flag and its ordered list of incident directions. The same collection of
tables therefore implements the decoration sum on every numbered map.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace UniformDecorations

open PortGraph

def own {α : Type*} (b : Bool) (t : α × α) := if b then t.2 else t.1

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_RecordReplacementTerm
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct and trivalent terms in a patch record's tree list

The nonroot input labels and the distinguished output are read from the
record's actual spanning-tree contour. The coefficients use the shared old
table variables at the original width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.PatchShape

open PlanarPatch UniformDecorations

variable {K : ℕ}

def entryExponent (K : ℕ) := max (5*K+5) (20*(2*(5*K)+1)+7)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_ReplacementExtraction
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The original map recovered from its extracted records

The names of the two stubs of a cut wire are recovered from its two numbered
darts. Thus reassembly preserves both the original incidence and the original
port number, also for parallel edges and internal loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord
variable {V E A J : Type} [Fintype V] [Fintype E] [DecidableEq V] {K : ℕ}

/-- Nonempty bounded blocks indexed by an occurrence of each vertex. -/
structure Partition (V J : Type) [Fintype V] (K : ℕ) where
  part : V → J
  block : J → Finset V
  mem_block : ∀ j v, v ∈ block j ↔ part v = j
  nonempty : ∀ j, (block j).Nonempty
  bounded : ∀ j, (block j).card ≤ K

namespace Partition
variable (P : Partition V J K)
  (z : V → A)
  (name : V ↪ ℕ)
include P

abbrev vertexAt (j : J) := slots (P.block j) name

omit [DecidableEq V] in
theorem owns (j : J) (i : Fin (P.block j).card) : P.part (P.vertexAt name j i) = j :=
  (P.mem_block j _).mp ((slotOrder (P.block j) name i).property)

omit [DecidableEq V] in
theorem slot_range (j : J) (v : V) : (∃ i, P.vertexAt name j i = v) ↔ P.part v = j :=
  (mem_slots_iff (P.block j) name v).trans (P.mem_block j v)

end Partition
end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_ReplacementSmallIso
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the smaller decorated map up to rooted isomorphism

Changing the names of the occurrences preserves every tag, including the
chosen list index. The isomorphism uses the actual internal and exterior
wire bijections of the tree decoder.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementTemplate

variable {J I O : Type}
  {V E : Type}
  [Fintype V]
  [Fintype E]
  [DecidableEq V]
  {patchId : J → I}

/-- Transport an object in any template family along equality of its tag. -/
def atTag (F : J → Type) {j k : J} (eq : j = k) : F j ≃ F k := Equiv.cast (congrArg F eq)

theorem pack_atTag (F : J → Type) {j k : J} (eq : j = k) (v : F j) :
    (⟨k,atTag F eq v⟩ : Σ j,F j) = ⟨j,v⟩ := by subst k; rfl

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PortGraph_ReplacementForwardTransport
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport of a forward tree replacement under change of occurrence names

Matching the record and list index at each occurrence identifies every
internal role, wire and boundary stub. An isomorphism of the original
cut wires then transports the resulting numbered, role-labelled maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementTemplate.Forward

variable {O O' J : Type}
  {tag : O ↪ J}
  {tag' : O' ↪ J}
  (occ : O ≃ O')
  (eqTag : ∀ i, tag i = tag' (occ i))

theorem pack_cast (F : J → Type) {j k : J} (h : j = k) (x : F j) :
    (⟨k,atTag F h x⟩ : Σ a, F a) = ⟨j,x⟩ := by subst k; rfl

end PortGraph.ReplacementTemplate.Forward

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PowerRank
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Powers of asymptotic tensor rank

Flattening a rectangular array of indices identifies iterated powers with a
single Kronecker power. The rank-root limit along the multiples of a positive
integer then gives the corresponding power of asymptotic rank.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter MatrixMultiplication.Foundation
open scoped Topology

section

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

def flattenWord {A : Type*} (k n : ℕ) :
    (Fin k → Fin n → A) ≃ (Fin (k * n) → A) where
  toFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun x i j := x (finProdFinEquiv (i, j))
  left_inv x := by funext i j; simp
  right_inv x := by funext i; exact congrArg x (finProdFinEquiv.apply_symm_apply i)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_PrivateProducts
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

variable {K B C O}

namespace PrivateData

/-- The private unit, with a one-dimensional slot at each occupied site. -/
def unit (K : Type*) [Field K] (B : Type) : PrivateData K B where
  Center := Unit
  Leg := fun _ => Unit
  finiteCenter := inferInstance
  finiteLeg _ := inferInstance
  coeff := fun _ _ => 1
  coeff_ne h := one_ne_zero (congrFun (congrFun h ()) (fun _ => ()))

/-- A product of two private tensors is still a private tensor. -/
def mul (P Q : PrivateData K B) : PrivateData K B where
  Center := P.Center × Q.Center
  Leg b := P.Leg b × Q.Leg b
  finiteCenter := inferInstance
  finiteLeg _ := inferInstance
  coeff u x := P.coeff u.1 (fun b => (x b).1) * Q.coeff u.2 (fun b => (x b).2)
  coeff_ne := by
    obtain ⟨p, x, hx⟩ : ∃ p x, P.coeff p x ≠ 0 := by
      by_contra! h
      exact P.coeff_ne (funext fun u => funext (h u))
    obtain ⟨q, y, hy⟩ : ∃ q y, Q.coeff q y ≠ 0 := by
      by_contra! h
      exact Q.coeff_ne (funext fun u => funext (h u))
    intro hz
    exact (mul_ne_zero hx hy) (congrFun (congrFun hz (p,q)) (fun b => (x b, y b)))

end PrivateData

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_ProfileSelectorCost
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rounding the binary selector width in a network shortening

A strict saving with fractional selector cost persists after taking a sufficiently large
tensor power and rounding up to an integral number of bits.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Fixed-length binary tags for the summands in a power of a sum of networks. -/
noncomputable def profileSelectorTag {A t b : ℕ} (h : A ^ t ≤ 2 ^ b) :
    Fin (A ^ t) ↪ (Fin b → Bool) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_ProjectionGrowth
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transfer of a border-size exponent through polynomial padding

These are the numerical estimates in the projection to the universal polynomial
at the end of the characteristic-wise alternative. With padding `N ≥ A * n ^ b`,
a quadratic homogeneous-specialization overhead preserves every positive
exponent below `ε / b`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

/-- The source size chosen by inverting the real polynomial padding bound and rounding down. -/
noncomputable def paddingIndex {A b : ℝ} (N : ℕ) : ℕ := ⌊((N : ℝ) / A) ^ (1 / b)⌋₊

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_RationalDerivative
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Formal partial derivatives at the generic input

The dual-number substitution sending a polynomial to its value and one formal
partial derivative extends to the rational function field. Every nonzero
polynomial has invertible constant component there. This lets us extract the two
cross products of a quotient gate simultaneously for all input coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open MvPolynomial
open scoped nonZeroDivisors BigOperators

variable {F I A B : Type*} [Field F]

abbrev K (F I : Type*) [Field F] := FractionRing (MvPolynomial I F)

def polynomialPerturb (i : I) :
    MvPolynomial I F →+* TrivSqZeroExt (K F I) (K F I) where
  toFun p := (algebraMap _ _ p, algebraMap _ _ (pderiv i p))
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_add' p q := by
    apply Prod.ext (map_add _ _ _)
    change algebraMap _ _ (pderiv i (p + q)) = algebraMap _ _ (pderiv i p) + algebraMap _ _ (pderiv i q)
    simp
  map_mul' p q := by
    apply Prod.ext (map_mul _ _ _)
    change algebraMap _ _ (pderiv i (p * q)) =
      algebraMap _ _ p * algebraMap _ _ (pderiv i q) +
        algebraMap _ _ (pderiv i p) * algebraMap _ _ q
    simp only [pderiv_mul, map_add, map_mul]
    ring

theorem polynomialPerturb_isUnit (i : I) (p : (MvPolynomial I F)⁰) :
    IsUnit (polynomialPerturb i p : TrivSqZeroExt (K F I) (K F I)) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  change IsUnit (algebraMap _ (K F I) (p : MvPolynomial I F))
  exact IsLocalization.map_units (K F I) p

def rationalPerturb (i : I) : K F I →+* TrivSqZeroExt (K F I) (K F I) :=
  IsLocalization.lift (polynomialPerturb_isUnit i)

/-- Formal partial differentiation on the rational function field in the input entries. -/
def ratPartial (i : I) (p : FractionRing (MvPolynomial I F)) : FractionRing (MvPolynomial I F) :=
  (rationalPerturb i p).snd

@[simp] theorem ratPartial_zero (i : I) : ratPartial i (0 : K F I) = 0 := by
  simp [ratPartial]

@[simp] theorem ratPartial_one (i : I) : ratPartial i (1 : K F I) = 0 := by
  simp [ratPartial]

@[simp] theorem ratPartial_add (i : I) (p q : K F I) :
    ratPartial i (p + q) = ratPartial i p + ratPartial i q := by simp [ratPartial]

@[simp] theorem ratPartial_sub (i : I) (p q : K F I) :
    ratPartial i (p - q) = ratPartial i p - ratPartial i q := by simp [ratPartial]

/-- The formal mixed derivative with respect to one left and one right entry. -/
def ratMixed (p : FractionRing (MvPolynomial (A ⊕ B) F)) (x : A) (y : B) :=
  ratPartial (.inr y) (ratPartial (.inl x) p)

@[simp] theorem ratMixed_add (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p + q) x y = ratMixed p x y + ratMixed q x y := by simp [ratMixed]

@[simp] theorem ratMixed_sub (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p - q) x y = ratMixed p x y - ratMixed q x y := by simp [ratMixed]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_QuotientCircuit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor rank from straight-line circuits with division

Formal mixed partial derivatives of all registers lie in one shared span of products
of first derivatives. For a quotient register `h = p / q`, we differentiate `h * q = p`.
Since the divisor is nonzero as a rational function, we can solve for the mixed partial
of `h` over the fraction field, adding two products.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation MvPolynomial
open scoped BigOperators

noncomputable section

variable {K A B : Type*} [Field K]

/-- All coefficients of a mixed derivative are obtained by recombining a common
family of products indexed by the nonlinear gates seen so far. -/
def HasExpansion {n : ℕ} (u : Fin n → A → K) (v : Fin n → B → K)
    (H : A → B → K) : Prop :=
  ∃ c : Fin n → K, ∀ x y, H x y = ∑ t, u t x * v t y * c t

variable {F : Type*} [Field F]

abbrev RatInputs (F A B : Type*) [Field F] := FractionRing (MvPolynomial (A ⊕ B) F)

def leftDerivative (p : RatInputs F A B) (x : A) := ratPartial (.inl x) p

def rightDerivative (p : RatInputs F A B) (y : B) := ratPartial (.inr y) p

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_ScalarExtensionSpectrum
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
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
-- module Solutions.OAIQ682EF.SpectralBooks_SiteTensor_GridPrivateFormat
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recognizing the private tensors in a doubled-grid selection

When a nonzero coefficient tensor has subsingleton legs outside a private
page, those legs are one-dimensional. Reading its coefficients on the
remaining sites recovers a private tensor with exactly the same class.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.BookFactors

variable {B C O : Type} [Fintype B] [Fintype C] [Fintype O] {K : Type*} [Field K]

def equivSingletonLeg {A D : Type} [Unique A] (d : D) (h : Subsingleton D) : A ≃ D :=
  ⟨fun _ ↦ d, fun _ ↦ default, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ h.elim _ _⟩

end SiteTensor.BookFactors

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_SliceRestriction
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction from the two private slice tensors

Let `U`, `B`, and `C` index coordinates of the common site and the two groups
of private sites. A basis vector of either slice space can have arbitrary
coefficients across all sites of that group. The restriction below acts only
on the common site, so it respects each private site individually.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {K U B C I J : Type*} [Field K]

/-- The span of the coordinate slices, hence of all contractions on the other sites. -/
def sliceSpace {A D : Type*} (rows : A → D → K) : Submodule K (D → K) :=
  Submodule.span K (Set.range rows)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_StretchCollapse
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonals and private vectors at a collapsed placement

At a grouped site a single linear map can multiply by the indicator of
agreement with its central label. Any nonzero private vector at that site
is mutually obtainable with the scalar unit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical
section

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

def weightedRead {I J : Type} (read : J → I) (weight : J → K) :
    (I → K) →ₗ[K] (J → K) where
  toFun f := fun j => weight j * f (read j)
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TriangleAPFormat
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

theorem triangleWireTerm_injective (q : ℕ) : Function.Injective (triangleWireTerm q) := by
  intro a b h
  have h₀ : (a.1, a.2.1) = (b.1, b.2.1) := congrFun h 0
  have h₁ : a.2 = b.2 := congrFun h 1
  exact Prod.ext (congrArg (Prod.fst : Fin q × Fin q → Fin q) h₀) h₁

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TriangleAPDegeneration
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

theorem triangleAPWeight_sum {q : ℕ} (s : Fin q × Fin q × Fin q) :
    ∑ i, triangleAPWeight q i (triangleWireTerm q s i) =
      ((s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val) ^ 2 := by
  rw [Fin.sum_univ_three]
  change ((s.1.val : ℤ) - 2 * s.2.1.val) ^ 2 +
    ((s.2.2.val : ℤ) ^ 2 - 4 * s.2.1.val * s.2.2.val) +
    2 * (s.2.2.val : ℤ) * s.1.val = _
  ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TriangleAPDiagonal
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

theorem progression_weight {r : ℕ} (a : Fin r × Fin r) :
    let s := progression a
    (s.1.val : ℤ) - 2 * (s.2.1.val : ℤ) + (s.2.2.val : ℤ) = 0 := by
  simp [progression, twiceLabel, sumLabel]
  ring

theorem coherent_of_progression {r : ℕ} (x : Fin 3 → Fin r × Fin r)
    (s : Fin (2*r) × Fin (2*r) × Fin (2*r))
    (hread : (fun i ↦ readPair i (x i)) = triangleWireTerm (2*r) s)
    (hAP : (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0) : ∀ i, x i = x 0 := by
  have h₀ : (twiceLabel (x 0).1, sumLabel (x 0).1 (x 0).2) = (s.1, s.2.1) := congrFun hread 0
  have h₁ : (sumLabel (x 1).1 (x 1).2, twiceLabel (x 1).2) = (s.2.1, s.2.2) := congrFun hread 1
  have h₂ : (twiceLabel (x 2).2, twiceLabel (x 2).1) = (s.2.2, s.1) := congrFun hread 2
  have first {a b c d : Fin (2*r)} (h : (a,b) = (c,d)) : a.val = c.val := congrArg (fun p ↦ p.1.val) h
  have second {a b c d : Fin (2*r)} (h : (a,b) = (c,d)) : b.val = d.val := congrArg (fun p ↦ p.2.val) h
  have h0a := first h₀
  have h0b := second h₀
  have h1a := first h₁
  have h1b := second h₁
  have h2a := first h₂
  have h2b := second h₂
  simp only [twiceLabel, sumLabel] at h0a h0b h1a h1b h2a h2b
  intro i
  fin_cases i
  · rfl
  · change x 1 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega
  · change x 2 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega

theorem triangleAPTensor_eq_indicator (K : Type*) [Field K] (q : ℕ)
    (x : Fin 3 → Fin q × Fin q) :
    triangleAPTensor K q x = if ∃ s : Fin q × Fin q × Fin q, x = triangleWireTerm q s ∧
      (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0 then 1 else 0 := by
  classical
  unfold triangleAPTensor
  split_ifs with h
  · obtain ⟨s, hs, hp⟩ := h
    rw [Finset.sum_eq_single s]
    · simp [hs,hp]
    · intro t _ hts
      exact ite_eq_right fun hc ↦ hts (triangleWireTerm_injective q (hc.1.symm.trans hs))
    · simp
  · apply Finset.sum_eq_zero
    intro s _
    exact ite_eq_right fun hp ↦ h ⟨s,hp⟩

/-- Projecting to the incident pairs of the indicated progressions supplies
one common independent pair `(s,t)` at the three sites. -/
theorem diagonal_restricts_triangleAPTensor (K : Type*) [Field K] (r : ℕ) :
    Crossing.IsRestriction (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff (triangleAPTensor K (2*r)) := by
  classical
  let Y : Raw.{0} (Fin 3) K := ⟨fun _ ↦ Fin (2*r) × Fin (2*r), fun _ ↦ inferInstance, triangleAPTensor K (2*r)⟩
  apply Raw.restrict_by_read (X := Raw.diagonal (Fin 3) K (Fin r × Fin r)) (Y := Y) readPair
  intro x
  change (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff x = triangleAPTensor K _ (fun i ↦ readPair i (x i))
  rw [Raw.diagonal_coeff_at (0 : Fin 3) x, triangleAPTensor_eq_indicator]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨progression (x 0), funext (fun i ↦ congrArg (readPair i) (h i)), progression_weight _⟩
  · rintro ⟨s, hs, hp⟩
    exact coherent_of_progression x s hs hp

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TriangleWirePrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The price of a three-wire tensor

The cyclic basis presentation of the three wires is matrix multiplication in
the same three pairs of coordinates. Its spectral value factors into the
values on its three edges. A quadratic lower bound on its subrank therefore
bounds the price of the full diagonal by half the perimeter.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor Foundation
open scoped NNReal Classical

/-- The cyclic three-wire basis tensor in the fixed pair-coordinate format is
the matrix multiplication tensor. -/
theorem triangleWire_class (K : Type*) [Field K] (q : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (triangleWireTerm q)) =
      ofRaw (ofThree (matrixTensor K q q q)) := by
  classical
  let e : ∀ i : Fin 3, (Fin q × Fin q) ≃ (ofThree (matrixTensor K q q q)).Leg i :=
    Fin.cons (Equiv.refl _) (Fin.cons (Equiv.refl _) (Fin.cons (Equiv.refl _) (fun i ↦ i.elim0)))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (show
    (if (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1
     then (1 : K) else 0) = _ from ?_)
  swap
  · unfold ofThree matrixTensor Tensor.matrixCoefficients
    congr 1
  simp only [Crossing.basisTensor]
  let s := ((x 0).1, (x 0).2, (x 1).2)
  have he (t : Fin q × Fin q × Fin q) : x = triangleWireTerm q t ↔
      (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1 ∧ t = s := by
    constructor
    · intro h
      subst x
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨h₁, h₂, h₃, rfl⟩
      funext i
      fin_cases i
      · rfl
      · exact Prod.ext h₁.symm rfl
      · exact Prod.ext h₂.symm h₃
  simp_rw [he]
  by_cases h₁ : (x 0).2 = (x 1).1 <;> by_cases h₂ : (x 1).2 = (x 2).1 <;>
    by_cases h₃ : (x 2).2 = (x 0).1 <;> simp [h₁, h₂, h₃]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_TrivalentNumberedTurn
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Vertex rotations of numbered trivalent pieces

The assembly's rotation depends only on the numbering of the local ports of
the occurrence. Substituting the output-left-right numbering yields the
positive turn of the named trivalent tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv

namespace PortGraph

universe u
variable {S : Type u}

namespace OpenPiece

theorem rotate_cast {n m : ℕ} (h : n = m) (i : Fin n) :
    (finCongr h).symm (finRotate _ (finCongr h i)) = finRotate n i := by
  subst m
  rfl

end OpenPiece

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ682EF.SpectralBooks_WidthSphere
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Surface measure in the flat diagonal law

The area measure on the unit sphere is scaled by the reciprocal of the mean
support of a unit segment, so that every segment has width equal to its length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace

section
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "S" => sphere (0 : E) 1
local notation "σ₀" => Measure.toSphere (volume : Measure E)

/-- The support integral of a unit segment against surface area. -/
def segmentMoment (e : S) := ∫ n : S, max 0 ⟪(n : E), (e : E)⟫_ℝ ∂σ₀

/-- The rotation-invariant surface measure in the sphere formula for mean width. -/
def widthSphereMeasure (e : S) : Measure S := ENNReal.ofReal (segmentMoment e)⁻¹ • σ₀

instance instIsFiniteMeasureElemSphereOfNatRealWidthSphereMeasure (e : S) : IsFiniteMeasure (widthSphereMeasure e) :=
  Measure.smul_finite σ₀ ENNReal.ofReal_ne_top

end
end

end SpectralBooks
end LinearAlgebra
end OAI
end


