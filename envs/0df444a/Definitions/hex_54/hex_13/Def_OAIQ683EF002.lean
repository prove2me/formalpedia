-- Prove2me | Definitions.hex_54.hex_13.Def_OAIQ683EF002
-- name    : OAIQ683EF002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T21:10:13.067199+00:00
-- url     : https://prove2.me/theorems/5413956a-4b32-5cbe-8d78-c8396862ac4f
-- title:
--   Definitions bundle OAIQ683EF002 of the split of OpenAI, Finite Fourier transform complexity (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane`, carved from OpenAI's openai/math development (OpenAI, *Finite Fourier transform complexity (result family 379)*, OpenAI Math Release, November 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1314 declarations of OpenAI's Lean: 687 definitions, 32 inductive types or structures, 16 instances and 579 theorems. The definitions and types are `OAI.Computability.BorderVNP.Crossing.Profile.weight`, `OAI.Computability.BorderVNP.SignedCNF.Slots`, `OAI.Computability.BorderVNP.SignedCNF.clauses`, `OAI.Computability.BorderVNP.SignedCNF.constSlot`, `OAI.Computability.BorderVNP.SignedCNF.fill`, `OAI.Computability.BorderVNP.SignedCNF.guessSlot`, `OAI.Computability.BorderVNP.SignedCNF.inputs`, `OAI.Computability.BorderVNP.SignedCNF.link`, `OAI.Computability.BorderVNP.SignedCNF.minusAddr`, `OAI.Computability.BorderVNP.SignedCNF.minusSlot`, `OAI.Computability.BorderVNP.SignedCNF.negatedSlot`, `OAI.Computability.BorderVNP.SignedCNF.pathEquiv`, `OAI.Computability.BorderVNP.SignedCNF.pins`, `OAI.Computability.BorderVNP.SignedCNF.plusAddr`, `OAI.Computability.BorderVNP.SignedCNF.plusSlot`, `OAI.Computability.BorderVNP.SignedCNF.slots`, `OAI.Computability.BorderVNP.SignedCNF.tag`, `OAI.Computability.BorderVNP.SignedCNF.weight`, `OAI.Computability.BorderVNP.SignedCNF.width`, `OAI.Computability.BorderVNP.SignedCNF.wordSlot`, `OAI.Computability.VPVNP.PermanentReduction.compatible`, `OAI.Computability.VPVNP.PermanentReduction.compatibleChoices`, `OAI.LinearAlgebra.SpectralBooks.Book.horizontalLinearIsometry`, `OAI.LinearAlgebra.SpectralBooks.CompanionBridge.external`, `OAI.LinearAlgebra.SpectralBooks.CompanionBridge.net`, `OAI.LinearAlgebra.SpectralBooks.CompanionBridge.portValue`, `OAI.LinearAlgebra.SpectralBooks.CompanionBridge.tables`, `OAI.LinearAlgebra.SpectralBooks.Crossing.Wire.endpointFiberEquiv`, `OAI.LinearAlgebra.SpectralBooks.Crossing.Wire.widthLegEquiv`, `OAI.LinearAlgebra.SpectralBooks.Crossing.diameterLegEquiv`, `OAI.LinearAlgebra.SpectralBooks.Fermion.approxPoly`, `OAI.LinearAlgebra.SpectralBooks.Fermion.contractions`, `OAI.LinearAlgebra.SpectralBooks.Fermion.pascalMatrix`, `OAI.LinearAlgebra.SpectralBooks.Fermion.split`, `OAI.LinearAlgebra.SpectralBooks.Fermion.tag`, `OAI.LinearAlgebra.SpectralBooks.GridPin.boundary`, `OAI.LinearAlgebra.SpectralBooks.GridPin.face`, `OAI.LinearAlgebra.SpectralBooks.GridPin.outside`, `OAI.LinearAlgebra.SpectralBooks.GridPin.rep`, `OAI.LinearAlgebra.SpectralBooks.IndependentSetCubic.color` and 679 more.
--
--   **Sources.** They come from these modules of lean/OAI/LinearAlgebra, in whole or in part: `BorderVNP_CrossingProfileValue`, `BorderVNP_TransferIntegerCNF`, `MatrixMultiplication_Arithmetic_NaiveAlgorithm`, `MatrixMultiplication_Arithmetic_Padding`, `MatrixMultiplication_Arithmetic_ProgramComposition`, `MatrixMultiplication_Arithmetic_Programs`, `MatrixMultiplication_Arithmetic_RecursiveBlockPrograms`, `MatrixMultiplication_Polynomial_ExpressionFamily`, `MatrixMultiplication_Tensor_ComplexTensor`, `SpectralBooks_ArithmeticExponent`, `SpectralBooks_Asymptotic`, `SpectralBooks_BalancedWords`, `SpectralBooks_Book`, `SpectralBooks_BookCollapseLeft`, `SpectralBooks_BookCollapseRight`, `SpectralBooks_BookDilation`, `SpectralBooks_BookDilationPrices`, `SpectralBooks_BookPlacement`, `SpectralBooks_BookRank`, `SpectralBooks_BookRaw`, `SpectralBooks_Book_BookPriceFlat`, `SpectralBooks_BorderCircuitProjection`, `SpectralBooks_BorderCircuitShapes`, `SpectralBooks_BorderRank`, `SpectralBooks_BoundedPatchReplacementMaps`, `SpectralBooks_Circuit`, `SpectralBooks_CompanionPaidFromProfile`, `SpectralBooks_ConeTranslate`, `SpectralBooks_ContractionPrice`, `SpectralBooks_CrossingWireClass`, `SpectralBooks_DiagonalContraction`, `SpectralBooks_DiagonalMonotonicity`, `SpectralBooks_DivisionExponent`, `SpectralBooks_DivisionModel`, `SpectralBooks_DoublingSelection`, `SpectralBooks_EnergyStates`, `SpectralBooks_FacetCube`, `SpectralBooks_Fermion_FermionFactor`, `SpectralBooks_Fermion_PascalInverse`, `SpectralBooks_Fermion_WickApproximation`, `SpectralBooks_Fermion_WickFields`, `SpectralBooks_FiniteMetricModel`, `SpectralBooks_FinitePlacementDiameter`, `SpectralBooks_FinitePlacementNormalization`, `SpectralBooks_FinitePriceSpace`, `SpectralBooks_FlatHullEmbedding`, `SpectralBooks_FormalBlockFamily`, `SpectralBooks_FormalSubstitute`, `SpectralBooks_GeodesicExtensionTower`, `SpectralBooks_GeometricRestriction`, `SpectralBooks_GridDiagonalFormat`, `SpectralBooks_GridLabelSets`, `SpectralBooks_GridPin_GridPinFaces`, `SpectralBooks_GridPriceSelection`, `SpectralBooks_GridRecurrence`, `SpectralBooks_GridSpectralLimit`, `SpectralBooks_GridTensorDoubling`, `SpectralBooks_GroupedProduct`, `SpectralBooks_HomogeneousCircuit`, `SpectralBooks_IncrementFieldTransfer`, `SpectralBooks_IndependentSetCubic_IndependentSetCubicShape`, `SpectralBooks_IndependentSetGraph_RootedHamiltonian`, `SpectralBooks_IndependentSetGrid_IndependentSetGrid`, `SpectralBooks_IndependentSetHardness`, `SpectralBooks_IndependentSetPadding`, `SpectralBooks_IntersectingSubmodularity`, `SpectralBooks_IntervalWireBounds`, `SpectralBooks_MarkedRelocation`, `SpectralBooks_MaskDiagonalPrice`, `SpectralBooks_MidpointTower_GeodesicExtensionUnion`, `SpectralBooks_MovingNode`, `SpectralBooks_NatSpectralExponent`, `SpectralBooks_PartialDiagonal`, `SpectralBooks_PermutationStretch`, `SpectralBooks_PermutationStretch_StretchDiagonals`, `SpectralBooks_PlacedDiagonal`, `SpectralBooks_PlacedSpectralWires`, `SpectralBooks_PlacementDiagonal`, `SpectralBooks_PlanarBookConstruction`, `SpectralBooks_PlanarPatch_PlanarCertificateCounts`, `SpectralBooks_PlanarPatch_PlanarFaceTotals`, `SpectralBooks_PlanarPatch_PlanarNamingCertificates`, `SpectralBooks_PlanarPatch_PlanarPatchEntries`, `SpectralBooks_PlanarPatch_PlanarPatchPartition`, `SpectralBooks_PlanarPatch_PlanarPatchPrune`, `SpectralBooks_PlanarPatch_PlanarPatchPruneAlgebra`, `SpectralBooks_PlanarPatch_PlanarPatchPruneCost`, `SpectralBooks_PlanarPatch_PlanarPatchPruneMap`, `SpectralBooks_PlanarPatch_PlanarPatchRootCost`, `SpectralBooks_PlanarPatch_PlanarPatchRounds`, `SpectralBooks_PlanarPatch_PlanarPatchTree`, `SpectralBooks_PlanarPatch_PlanarPatchTreeRoot`, `SpectralBooks_PlanarPatch_PlanarPatchTreeTables`, `SpectralBooks_PlanarPatch_PlanarPortParents`, `SpectralBooks_PlanarPatch_PlanarTreeNames`, `SpectralBooks_PlanarPatch_TrivalentContour`, `SpectralBooks_PlanarPatch_TrivalentNamedContour`, `SpectralBooks_PlanarPatch_TrivalentNamedForest`, `SpectralBooks_PlanarPatch_TrivalentNamedNetwork`, `SpectralBooks_PlanarPatch_TrivalentOpenContraction`, `SpectralBooks_PlanarPatch_TrivalentOpenNetwork`, `SpectralBooks_PlanarPatch_TrivalentOpenShape`, `SpectralBooks_PlanarPatch_TrivalentPortTree`, `SpectralBooks_PlanarPatch_TrivalentRoleCoefficients`, `SpectralBooks_PlanarPatch_TrivalentStubNames`, `SpectralBooks_PlanarPatch_TrivalentVertexCycles`, `SpectralBooks_PlanarSurgery_PlanarFirstReturn`, `SpectralBooks_PlanarSurgery_PlanarForestEuler`, `SpectralBooks_PlanarSurgery_PlanarReturnWord`, `SpectralBooks_PortGraph_BoundedPatchReplacementClosure`, `SpectralBooks_PortGraph_BoundedPatchReplacementOpen`, `SpectralBooks_PortGraph_CheckedRoleHeader`, `SpectralBooks_PortGraph_CompleteMapLabels`, `SpectralBooks_PortGraph_CompleteMapLabelsCore`, `SpectralBooks_PortGraph_CompleteMapLabelsDecode`, `SpectralBooks_PortGraph_CompleteMapLabelsEncoding`, `SpectralBooks_PortGraph_CompleteMapLabelsFace`, `SpectralBooks_PortGraph_CompleteMapLabelsPatch`, `SpectralBooks_PortGraph_CompleteMapLabelsPatchCandidates`, `SpectralBooks_PortGraph_CompleteMapLabelsStar`, `SpectralBooks_PortGraph_CompleteMapLabelsTree`, `SpectralBooks_PortGraph_CompleteMapLabelsTreeChildren`, `SpectralBooks_PortGraph_CompleteMapLabelsTreeDistance`, `SpectralBooks_PortGraph_CompleteMapLabelsViews`, `SpectralBooks_PortGraph_MapLabelTestsIso`, `SpectralBooks_PortGraph_OldAssemblyForest`, `SpectralBooks_PortGraph_PlanarAssemblyForest`, `SpectralBooks_PortGraph_PlanarAssemblyIncidence`, `SpectralBooks_PortGraph_PlanarAssemblyReturn`, `SpectralBooks_PortGraph_PlanarAssemblySpherical`, `SpectralBooks_PortGraph_PlanarPatchRecord`, `SpectralBooks_PortGraph_PlanarPatchRecordChecks`, `SpectralBooks_PortGraph_PlanarPatchRecordExtract`, `SpectralBooks_PortGraph_PlanarPatchRecordIso`, `SpectralBooks_PortGraph_PlanarPatchWiring`, `SpectralBooks_PortGraph_PlanarPortEuler`, `SpectralBooks_PortGraph_PlanarPortRotation`, `SpectralBooks_PortGraph_PlanarPortViews`, `SpectralBooks_PortGraph_PlanarSingleOccurrence`, `SpectralBooks_PortGraph_PortChordWidths`, `SpectralBooks_PortGraph_PortPatchContraction`, `SpectralBooks_PortGraph_PortPatchSubstitution`, `SpectralBooks_PortGraph_PortTreeCover`, `SpectralBooks_PortGraph_PortWiringClass`, `SpectralBooks_PortGraph_RecordContourReturn`, `SpectralBooks_PortGraph_RecordContourReturnForest`, `SpectralBooks_PortGraph_RecordContourSmallReturn`, `SpectralBooks_PortGraph_RecordReplacementCatalogue`, `SpectralBooks_PortGraph_RecordReplacementCatalogueSlots`, `SpectralBooks_PortGraph_RecordReplacementCoefficient`, `SpectralBooks_PortGraph_RecordReplacementContour`, `SpectralBooks_PortGraph_RecordReplacementContourForest`, `SpectralBooks_PortGraph_RecordReplacementContourWord`, `SpectralBooks_PortGraph_RecordReplacementDisk`, `SpectralBooks_PortGraph_RecordReplacementLeft`, `SpectralBooks_PortGraph_RecordReplacementOrder`, `SpectralBooks_PortGraph_RecordReplacementReverse`, `SpectralBooks_PortGraph_RecordReplacementRight`, `SpectralBooks_PortGraph_RecordReplacementRightIso`, `SpectralBooks_PortGraph_RecordReplacementSmall`, `SpectralBooks_PortGraph_RecordReplacementSmallShape`, `SpectralBooks_PortGraph_RecordReplacementSpherical`, `SpectralBooks_PortGraph_RecordReplacementTemplate`, `SpectralBooks_PortGraph_RecordReplacementTerm`, `SpectralBooks_PortGraph_RecordReplacementWeight`, `SpectralBooks_PortGraph_ReplacementAcceptedRep`, `SpectralBooks_PortGraph_ReplacementAssembly`, `SpectralBooks_PortGraph_ReplacementAssemblyIso`, `SpectralBooks_PortGraph_ReplacementCatalogueCircuit`, `SpectralBooks_PortGraph_ReplacementChoiceFamily`, `SpectralBooks_PortGraph_ReplacementChoicePairingIso`, `SpectralBooks_PortGraph_ReplacementChoicePartition`, `SpectralBooks_PortGraph_ReplacementChoiceTag`, `SpectralBooks_PortGraph_ReplacementChoices`, `SpectralBooks_PortGraph_ReplacementChosenPairing`, `SpectralBooks_PortGraph_ReplacementCircuit`, `SpectralBooks_PortGraph_ReplacementDecodedChoices`, `SpectralBooks_PortGraph_ReplacementDecoder`, `SpectralBooks_PortGraph_ReplacementDecoderIso`, `SpectralBooks_PortGraph_ReplacementEncoder`, `SpectralBooks_PortGraph_ReplacementExtraction`, `SpectralBooks_PortGraph_ReplacementForwardMap`, `SpectralBooks_PortGraph_ReplacementForwardTransport`, `SpectralBooks_PortGraph_ReplacementLeftRoundTrip`, `SpectralBooks_PortGraph_ReplacementNewWeight`, `SpectralBooks_PortGraph_ReplacementOldIso`, `SpectralBooks_PortGraph_ReplacementOldMap`, `SpectralBooks_PortGraph_ReplacementOldRoot`, `SpectralBooks_PortGraph_ReplacementOldWeight`, `SpectralBooks_PortGraph_ReplacementPairIso`, `SpectralBooks_PortGraph_ReplacementPairRecovery`, `SpectralBooks_PortGraph_ReplacementPartition`, `SpectralBooks_PortGraph_ReplacementPatchIds`, `SpectralBooks_PortGraph_ReplacementReconstruction`, `SpectralBooks_PortGraph_ReplacementRecordRecovery`, `SpectralBooks_PortGraph_ReplacementRecoverChoices`, `SpectralBooks_PortGraph_ReplacementRecoveredIso`, `SpectralBooks_PortGraph_ReplacementRecoveredPairing`, `SpectralBooks_PortGraph_ReplacementRightRoundTrip`, `SpectralBooks_PortGraph_ReplacementRoundForward`, `SpectralBooks_PortGraph_ReplacementRoundIdentity`, `SpectralBooks_PortGraph_ReplacementRoundMap`, `SpectralBooks_PortGraph_ReplacementRoundRespects`, `SpectralBooks_PortGraph_ReplacementRoundSpherical`, `SpectralBooks_PortGraph_ReplacementRoundTransport`, `SpectralBooks_PortGraph_ReplacementSmallIso`, `SpectralBooks_PortGraph_ReplacementUniform`, `SpectralBooks_PortGraph_RootedMapRelabel`, `SpectralBooks_PriceBlowup`, `SpectralBooks_PricePlanePatch`, `SpectralBooks_PrivateProducts`, `SpectralBooks_ProfileNetworkGrouping`, `SpectralBooks_RankFromBook`, `SpectralBooks_RankProfiles`, `SpectralBooks_RawPriceTransport`, `SpectralBooks_ReplacementConnected`, `SpectralBooks_Sector`, `SpectralBooks_ShiftedCrossing_ShortenFinite`, `SpectralBooks_ShiftedCrossing_ShortenLimits`, `SpectralBooks_ShiftedCrossing_ShortenTensor`, `SpectralBooks_ShiftedCrossing_ShortenWires`, `SpectralBooks_SitePriceEval_GroupedPriceLaws`, `SpectralBooks_SiteRestrictionBridge`, `SpectralBooks_SiteTensor_ExtensionPlacement`, `SpectralBooks_SiteTensor_ExtensionStar`, `SpectralBooks_SiteTensor_MovingTensor`, `SpectralBooks_SiteTensor_MovingTensorStep`, `SpectralBooks_SiteTensor_NodeChild`, `SpectralBooks_SiteTensor_Nodes`, `SpectralBooks_SiteTensor_WireRoot`, `SpectralBooks_SliceRestriction`, `SpectralBooks_SpanValue`, `SpectralBooks_SpectralDiagonal`, `SpectralBooks_SpectralGridLimit`, `SpectralBooks_SpectralMetricLimit`, `SpectralBooks_StretchClassPrice`, `SpectralBooks_StretchOrdinary`, `SpectralBooks_StretchPrice`, `SpectralBooks_StretchPriceUpper`, `SpectralBooks_StretchProducts`, `SpectralBooks_StretchSupportedPrice`, `SpectralBooks_SubsetNormalizedPoint`, `SpectralBooks_SubsetPriceOrdinary`, `SpectralBooks_TangentApproximation`, `SpectralBooks_TangentFlat`, `SpectralBooks_Tensor`, `SpectralBooks_TriangleAPComparison`, `SpectralBooks_TriangleAPDegeneration`, `SpectralBooks_TriangleSemiperimeter`, `SpectralBooks_TriangleWirePrice`, `SpectralBooks_TrivalentNumberedTurn`, `SpectralBooks_TrivialSlotsAdd`, `SpectralBooks_UniformDecorations_GridUniversalPolynomial`, `SpectralBooks_UniformDecorations_UniformDecorations`, `SpectralBooks_WireCollapse`, `SpectralBooks_WireProduct`, `SpectralBooks_WireWidthClass`, `SpectralBooks_WordPermutations`, `VPVNP_PermanentClauseChoices`, `VPVNP_PermanentWeighted`.
--
--   **Imports.** It imports the published bundle `Def_OAIQ556S000`; the bundles `OAIQ683EF000` and `OAIQ683EF001` of this split.
--
--   **Imported by** (directly, in this split): the statements `OAI.LinearAlgebra.SpectralBooks.PortGraph.ShapeCatalogue.nonempty_of_noPlane_q683` and `OAI.LinearAlgebra.SpectralBooks.rank_and_exponent_of_nonTreeWireMetric_q683`; the proofs of `OAI.LinearAlgebra.SpectralBooks.PortGraph.ShapeCatalogue.nonempty_of_noPlane_q683`, `OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.catZero_q683`, `OAI.LinearAlgebra.SpectralBooks.exists_book_prices_of_doubled_cubes_q683`, `OAI.LinearAlgebra.SpectralBooks.exists_jointly_convex_spectral_plane_q683`, `OAI.LinearAlgebra.SpectralBooks.hasProfileShortening_of_tree_q683`, `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane` and `OAI.LinearAlgebra.SpectralBooks.rank_and_exponent_of_nonTreeWireMetric_q683`.
-- source:
--   OpenAI, Finite Fourier transform complexity (result family 379), OpenAI Math Release, November 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6; Apache License 2.0); definitions carved from lean/OAI/LinearAlgebra at commit 3344da5

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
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
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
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
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Pow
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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Hull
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
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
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
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.Basic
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
import Mathlib.Data.Nat.Choose.Bounds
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
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimeField
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.EckmannHilton
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.GroupAction.Quotient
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
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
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
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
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
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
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
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.UnitInterval
import Std
import Definitions.hex_3b.hex_58.Def_OAIQ556S000
import Definitions.hex_34.hex_92.Def_OAIQ683EF000
import Definitions.hex_61.hex_c0.Def_OAIQ683EF001

section
-- module Solutions.OAIQ683EF.BorderVNP_CrossingProfileValue
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local tables and contraction of the physical histogram network

The origin checks the common selector. A terminal reads only its own
selector, its external bundle and its zero-length feeders. Inside a term
bank each site evaluates copies of its original local table on its
incident cable blocks. No internal site reads the selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {K : Type*}

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

variable [CommSemiring K]
variable (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (x : Ports (fun u => j * bits u))

noncomputable def weight (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Ports bits) (z : ∀ a, Fin (p a) → (N a).Assignment) : K := by
  classical
  exact (if originTest first p s then 1 else 0) *
    ((∏ u, if terminalTest p (s u) (fun a i => f a i u) (x u) then 1 else 0) *
      ∏ a, ∏ i, ∏ v, (N a).read (T a) (z a i) (f a i) v)

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_TransferIntegerCNF
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.ExactOne.solutionsEquiv_apply _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses _root_.OAI.Computability.VPVNP.ExactOne.encode_data _root_.OAI.Computability.VPVNP.ExactOne.encode_filler _root_.OAI.Computability.VPVNP.ExactOne.encode_selector _root_.OAI.Computability.VPVNP.ExactOne.original_encode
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

open VPVNP VPVNP.BooleanTranscript VPVNP.HardnessCNF MvPolynomial
open TranscriptCNF
open scoped Classical

variable {n : ℕ}

abbrev Slots (n : ℕ) :=
  Bool ⊕ Fin n ⊕ Fin n ⊕ Fin (n ^ 100) ⊕ Fin (SignedVerifier.size false n) ⊕
    Fin (SignedVerifier.size true n) ⊕ Unit
noncomputable abbrev width (n : ℕ) := Fintype.card (Slots n)
noncomputable def slots (n : ℕ) := Fintype.equivFin (Slots n)

noncomputable def constSlot (n : ℕ) (b : Bool) := slots n (.inl b)
noncomputable def wordSlot (n : ℕ) (i : Fin n) := slots n (.inr (.inl i))
noncomputable def negatedSlot (n : ℕ) (i : Fin n) := slots n (.inr (.inr (.inl i)))
noncomputable def guessSlot (n : ℕ) (i : Fin (n ^ 100)) := slots n (.inr (.inr (.inr (.inl i))))
noncomputable def plusSlot (n : ℕ) (i : Fin (SignedVerifier.size false n)) :=
  slots n (.inr (.inr (.inr (.inr (.inl i)))))
noncomputable def minusSlot (n : ℕ) (i : Fin (SignedVerifier.size true n)) :=
  slots n (.inr (.inr (.inr (.inr (.inr (.inl i))))))
noncomputable def tag (n : ℕ) := slots n (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
noncomputable def inputs (n : ℕ) : Inputs n → Fin (width n) :=
  Sum.elim (wordSlot n) (guessSlot n)

noncomputable def plusAddr (n : ℕ) :=
  address (constSlot n) (inputs n) (plusSlot n) (SignedVerifier.circuit false n).output
noncomputable def minusAddr (n : ℕ) :=
  address (constSlot n) (inputs n) (minusSlot n) (SignedVerifier.circuit true n).output

noncomputable def link {k : ℕ} (a b : Fin k) (pol : Bool) :=
  matchClauses a (fun _ : Unit => b) (fun _ => pol)

theorem satisfies_link {k : ℕ} (a b : Fin k) (pol : Bool) (z : Fin k → Bool) :
    Satisfies (link a b pol) z ↔ z a = (if pol then z b else !(z b)) := by
  rw [link, satisfies_matchClauses]
  cases pol <;> cases z a <;> cases z b <;> simp

def pins {k : ℕ} (a : Bool → Fin k) : CNF k := [[(a false, false)], [(a true, true)]]

theorem satisfies_pins {k : ℕ} (a : Bool → Fin k) (z : Fin k → Bool) :
    Satisfies (pins a) z ↔ ∀ b, z (a b) = b := by
  simp only [pins, Satisfies, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil,
    false_and, exists_false, or_false, Bool.forall_bool]
  simp

noncomputable def clauses (n : ℕ) : CNF (width n) :=
  pins (constSlot n) ++
  meetCNF (fun i => link (negatedSlot n i) (wordSlot n i) false) ++
  programClauses (constSlot n) (inputs n) (SignedVerifier.circuit false n).program (plusSlot n) ++
  programClauses (constSlot n) (inputs n) (SignedVerifier.circuit true n).program (minusSlot n) ++
  link (tag n) (minusAddr n) true ++ link (plusAddr n) (minusAddr n) false

noncomputable def weight (n : ℕ) : Projection ℤ (Fin (width n)) (Fin n × Bool) :=
  fun i => match (slots n).symm i with
  | .inr (.inl j) => .inl (j,true)
  | .inr (.inr (.inl j)) => .inl (j,false)
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => .inr (-1)
  | _ => .inr 1

noncomputable def fill (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    Fin (width n) → Bool :=
  fun i => match (slots n).symm i with
  | .inl b => b
  | .inr (.inl j) => x j
  | .inr (.inr (.inl j)) => !(x j)
  | .inr (.inr (.inr (.inl j))) => w j
  | .inr (.inr (.inr (.inr (.inl j)))) => (SignedVerifier.circuit false n).program.run (Sum.elim x w) j
  | .inr (.inr (.inr (.inr (.inr (.inl j))))) =>
      (SignedVerifier.circuit true n).program.run (Sum.elim x w) j
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => (SignedVerifier.circuit true n).eval (Sum.elim x w)

theorem readInputs (z : Fin (width n) → Bool) :
    z ∘ inputs n = Sum.elim (z ∘ wordSlot n) (z ∘ guessSlot n) := by
  funext j
  cases j <;> rfl

theorem signs (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    ((SignedVerifier.circuit false n).eval (Sum.elim x w) =
       !((SignedVerifier.circuit true n).eval (Sum.elim x w))) ↔ signedWitness x w ≠ 0 := by
  rw [SignedVerifier.circuit_eval, SignedVerifier.circuit_eval]
  rcases signedWitness_values x w with h | h | h <;> simp [h]

theorem satisfies_clauses (z : Fin (width n) → Bool) :
    Satisfies (clauses n) z ↔
      z = fill (z ∘ wordSlot n) (z ∘ guessSlot n) ∧
      signedWitness (z ∘ wordSlot n) (z ∘ guessSlot n) ≠ 0 := by
  simp only [clauses, satisfies_append, satisfies_meetCNF, satisfies_pins, satisfies_link,
    Bool.false_eq_true, ite_false, if_false, ite_true, if_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨hc, hcopy⟩, hp⟩, hm⟩, htag⟩, he⟩
    have hp' := (satisfies_programClauses _ _ _ _ z hc).mp hp
    have hm' := (satisfies_programClauses _ _ _ _ z hc).mp hm
    have p : z (plusAddr n) = (SignedVerifier.circuit false n).eval (z ∘ inputs n) := by
      rw [plusAddr, address_read _ _ _ _ hc, hp']; rfl
    have m : z (minusAddr n) = (SignedVerifier.circuit true n).eval (z ∘ inputs n) := by
      rw [minusAddr, address_read _ _ _ _ hc, hm']; rfl
    rw [readInputs] at hp' hm' p m
    refine ⟨?_, (signs _ _).mp (by simpa only [← p, ← m] using he)⟩
    funext i
    obtain ⟨s, rfl⟩ := (slots n).surjective i
    rcases s with b | j | j | j | j | j | ⟨⟩ <;> simp only [fill, Equiv.symm_apply_apply]
    · exact hc b
    · rfl
    · exact hcopy j
    · rfl
    · exact congrFun hp' j
    · exact congrFun hm' j
    · exact htag.trans m
  · rintro ⟨hz, hs⟩
    let x := z ∘ wordSlot n
    let w := z ∘ guessSlot n
    have zslot (i : Slots n) := congrFun hz (slots n i)
    simp only [fill, Equiv.symm_apply_apply] at zslot
    have hc (b : Bool) : z (constSlot n b) = b := zslot (.inl b)
    have hp : z ∘ plusSlot n = (SignedVerifier.circuit false n).program.run (Sum.elim x w) :=
      funext fun j => zslot (.inr (.inr (.inr (.inr (.inl j)))))
    have hm : z ∘ minusSlot n = (SignedVerifier.circuit true n).program.run (Sum.elim x w) :=
      funext fun j => zslot (.inr (.inr (.inr (.inr (.inr (.inl j))))))
    have p : z (plusAddr n) = (SignedVerifier.circuit false n).eval (Sum.elim x w) := by
      rw [plusAddr, address_read _ _ _ _ hc, hp, readInputs]; rfl
    have m : z (minusAddr n) = (SignedVerifier.circuit true n).eval (Sum.elim x w) := by
      rw [minusAddr, address_read _ _ _ _ hc, hm, readInputs]; rfl
    refine ⟨⟨⟨⟨⟨hc, fun j => zslot (.inr (.inr (.inl j)))⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · apply (satisfies_programClauses _ _ _ _ z hc).mpr
      rwa [readInputs]
    · apply (satisfies_programClauses _ _ _ _ z hc).mpr
      rwa [readInputs]
    · rw [m]
      exact zslot (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
    · rw [p,m]
      exact (signs _ _).mpr hs

noncomputable def pathEquiv (n : ℕ) :
    {v : Path n // signedWitness v.1 v.2 ≠ 0} ≃ {z // Satisfies (clauses n) z} where
  toFun v := ⟨fill v.val.1 v.val.2, (satisfies_clauses _).mpr (by
    have hx : fill v.val.1 v.val.2 ∘ wordSlot n = v.val.1 := by
      ext i; simp [fill, wordSlot]
    have hw : fill v.val.1 v.val.2 ∘ guessSlot n = v.val.2 := by
      ext i; simp [fill, guessSlot]
    rw [hx,hw]
    exact ⟨rfl, v.property⟩)⟩
  invFun z := ⟨(z.val ∘ wordSlot n, z.val ∘ guessSlot n), ((satisfies_clauses z.val).mp z.property).2⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [Function.comp_apply, fill, wordSlot, guessSlot]
  right_inv z := Subtype.ext ((satisfies_clauses z.val).mp z.property).1.symm

end SignedCNF

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_Tensor_ComplexTensor
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

theorem RankAtMost.map {L : Type*} [CommSemiring L]
    (f : K →+* L) {T : Tensor K X Y Z} {r : ℕ} (h : RankAtMost T r) :
    RankAtMost (fun x y z => f (T x y z)) r := by
  rcases h with ⟨a, b, c, rfl⟩
  refine ⟨fun i x => f (a i x), fun i y => f (b i y), fun i z => f (c i z), ?_⟩
  funext x y z
  simp [rankOne]

theorem rankAtMost_sum_rankOne {ι : Type*} [Fintype ι]
    (a : ι → X → K) (b : ι → Y → K) (c : ι → Z → K) :
    RankAtMost (fun x y z => ∑ i, rankOne (a i) (b i) (c i) x y z)
      (Fintype.card ι) := by
  classical
  refine ⟨fun i => a ((Fintype.equivFin ι).symm i),
    fun i => b ((Fintype.equivFin ι).symm i),
    fun i => c ((Fintype.equivFin ι).symm i), ?_⟩
  funext x y z
  exact ((Fintype.equivFin ι).symm.sum_comp
    (fun i => rankOne (a i) (b i) (c i) x y z)).symm

end Algebra

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_Arithmetic_Programs
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.registerPolynomial_succ _root_.OAI.LinearAlgebra.SpectralBooks.registerPolynomial_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Division-free arithmetic programs over a field and their operation counts. -/

noncomputable section

namespace MatrixMultiplication.Arithmetic

namespace Gate

variable {F : Type*} [Field F] {Input R S : Type*}

theorem eval_mapRegister (g : Gate F Input R) (f : R → S)
    (inputs : Input → F) (registers : S → F) :
    (g.mapRegister f).eval inputs registers = g.eval inputs (fun i => registers (f i)) := by
  cases g <;> rfl

end Gate

namespace Program

variable {F : Type*} [Field F] {Input : Type*}

theorem eval_append_new {r s : ℕ} (p : Program F Input r) (q : Program F Input s)
    (inputs : Input → F) :
    ∀ i : Fin s, (p.append q).eval inputs (newIndex r s i) = q.eval inputs i := by
  induction q with
  | nil => intro i; exact Fin.elim0 i
  | @step s q g ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [append, newIndex_zero, eval_step_zero, Gate.eval_mapRegister]
      rw [funext ih]
    · simpa only [append, newIndex_succ, eval_step_succ] using ih j

theorem eval_append_old {r s : ℕ} (p : Program F Input r) (q : Program F Input s)
    (inputs : Input → F) :
    ∀ i : Fin r, (p.append q).eval inputs (oldIndex r s i) = p.eval inputs i := by
  induction q with
  | nil => intro i; simp [append]
  | @step s q g ih =>
    intro i
    simpa only [append, oldIndex_succ, eval_step_succ] using ih i

end Program

namespace Expression

variable {F : Type*} [Field F] {Input : Type*}

structure Compiled (e : Expression F Input) where
  registers : ℕ
  program : Program F Input registers
  output : Fin registers
  correct : ∀ inputs, program.eval inputs output = e.eval inputs
  cost_eq : program.cost = e.cost

def compile : (e : Expression F Input) → Compiled e
  | .constant z =>
    { registers := 1
      program := Program.nil.step (.constant z)
      output := 0
      correct := fun _ => rfl
      cost_eq := rfl }
  | .input i =>
    { registers := 1
      program := Program.nil.step (.input i)
      output := 0
      correct := fun _ => rfl
      cost_eq := rfl }
  | .add e f =>
    let p := compile e
    let q := compile f
    { registers := p.registers + q.registers + 1
      program := (p.program.append q.program).step
        (.add (Program.oldIndex _ _ p.output) (Program.newIndex _ _ q.output))
      output := 0
      correct := by
        intro inputs
        simp only [Program.eval_step_zero, Gate.eval, Program.eval_append_old,
          Program.eval_append_new, p.correct, q.correct, eval]
      cost_eq := by
        simp only [Program.cost_step, Program.cost_append, Gate.cost, p.cost_eq, q.cost_eq, cost] }
  | .sub e f =>
    let p := compile e
    let q := compile f
    { registers := p.registers + q.registers + 1
      program := (p.program.append q.program).step
        (.sub (Program.oldIndex _ _ p.output) (Program.newIndex _ _ q.output))
      output := 0
      correct := by
        intro inputs
        simp only [Program.eval_step_zero, Gate.eval, Program.eval_append_old,
          Program.eval_append_new, p.correct, q.correct, eval]
      cost_eq := by
        simp only [Program.cost_step, Program.cost_append, Gate.cost, p.cost_eq, q.cost_eq, cost] }
  | .mul e f =>
    let p := compile e
    let q := compile f
    { registers := p.registers + q.registers + 1
      program := (p.program.append q.program).step
        (.mul (Program.oldIndex _ _ p.output) (Program.newIndex _ _ q.output))
      output := 0
      correct := by
        intro inputs
        simp only [Program.eval_step_zero, Gate.eval, Program.eval_append_old,
          Program.eval_append_new, p.correct, q.correct, eval]
      cost_eq := by
        simp only [Program.cost_step, Program.cost_append, Gate.cost, p.cost_eq, q.cost_eq, cost] }

end Expression
end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_Polynomial_ExpressionFamily
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.registerPolynomial_succ _root_.OAI.LinearAlgebra.SpectralBooks.registerPolynomial_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Polynomial tensor restrictions and exact coefficient extraction. -/

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic.Expression

variable {F : Type*} [Field F]

variable {Input Output : Type*}

structure CompiledFamily [Fintype Output] (expressions : Output → Expression F Input) where
  registers : ℕ
  program : Program F Input registers
  output : Output → Fin registers
  correct : ∀ inputs i, program.eval inputs (output i) = (expressions i).eval inputs
  cost_eq : program.cost = ∑ i, (expressions i).cost

def compileFinFamily : (n : ℕ) → (expressions : Fin n → Expression F Input) →
    CompiledFamily expressions
  | 0, _ =>
    { registers := 0
      program := Program.nil
      output := Fin.elim0
      correct := by
        intro inputs i
        exact Fin.elim0 i
      cost_eq := by simp [Program.cost] }
  | n + 1, expressions =>
    let p := compile (expressions 0)
    let q := compileFinFamily n (fun i => expressions i.succ)
    { registers := p.registers + q.registers
      program := p.program.append q.program
      output := Fin.cases (Program.oldIndex _ _ p.output)
        (fun i => Program.newIndex _ _ (q.output i))
      correct := by
        intro inputs i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (Program.eval_append_old p.program q.program inputs p.output).trans
            (p.correct inputs)
        · exact (Program.eval_append_new p.program q.program inputs (q.output j)).trans
            (q.correct inputs j)
      cost_eq := by
        rw [Program.cost_append, p.cost_eq, q.cost_eq, Fin.sum_univ_succ] }

def compileFamily [Fintype Output] (expressions : Output → Expression F Input) :
    CompiledFamily expressions :=
  let e := Fintype.equivFin Output
  let p := compileFinFamily (Fintype.card Output) (fun i => expressions (e.symm i))
  { registers := p.registers
    program := p.program
    output := fun i => p.output (e i)
    correct := by
      intro inputs i
      simpa only [Equiv.symm_apply_apply] using p.correct inputs (e i)
    cost_eq := by
      rw [p.cost_eq]
      exact e.symm.sum_comp (fun i => (expressions i).cost) }

end MatrixMultiplication.Arithmetic.Expression

end

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_Arithmetic_NaiveAlgorithm
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

def naiveEntry {a b c : ℕ} (i : Fin a) (k : Fin c) : Expression F (MatrixInput a b c) :=
  Expression.sumFin fun j : Fin b =>
    .mul (.input (.inl (i, j))) (.input (.inr (j, k)))

def naiveAlgorithm (a b c : ℕ) : MatrixAlgorithm F a b c :=
  let p := Expression.compileFamily (fun ik : Fin a × Fin c => naiveEntry (b := b) ik.1 ik.2)
  { registers := p.registers
    program := p.program
    output := fun i k => p.output (i, k) }

end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_Arithmetic_ProgramComposition
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.registerPolynomial_succ _root_.OAI.LinearAlgebra.SpectralBooks.registerPolynomial_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Division-free arithmetic programs over a field and their operation counts. -/

noncomputable section

namespace MatrixMultiplication.Arithmetic

variable {F : Type*} [Field F]

namespace Gate

variable {Input Input' Register : Type*}

def mapInput (f : Input → Input') : Gate F Input Register → Gate F Input' Register
  | .constant z => .constant z
  | .input i => .input (f i)
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

@[simp] theorem eval_mapInput (f : Input → Input') (g : Gate F Input Register)
    (inputs : Input' → F) (registers : Register → F) :
    (g.mapInput f).eval inputs registers = g.eval (inputs ∘ f) registers := by
  cases g <;> rfl

omit [Field F] in
@[simp] theorem cost_mapInput (f : Input → Input') (g : Gate F Input Register) :
    (g.mapInput f).cost = g.cost := by
  cases g <;> rfl

def mapSource (f : Input → Input' ⊕ F) : Gate F Input Register → Gate F Input' Register
  | .constant z => .constant z
  | .input i => match f i with
    | .inl j => .input j
    | .inr z => .constant z
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

@[simp] theorem eval_mapSource (f : Input → Input' ⊕ F) (g : Gate F Input Register)
    (inputs : Input' → F) (registers : Register → F) :
    (g.mapSource f).eval inputs registers =
      g.eval (fun i => Sum.elim inputs id (f i)) registers := by
  cases g with
  | input i => cases h : f i <;> simp [mapSource, h, eval]
  | constant => rfl
  | add => rfl
  | sub => rfl
  | mul => rfl

omit [Field F] in
@[simp] theorem cost_mapSource (f : Input → Input' ⊕ F) (g : Gate F Input Register) :
    (g.mapSource f).cost = g.cost := by
  cases g with
  | input i => cases h : f i <;> simp [mapSource, h, cost]
  | constant => rfl
  | add => rfl
  | sub => rfl
  | mul => rfl

end Gate

namespace Program

variable {Input Input' Mid : Type*}

def mapInput (f : Input → Input') : {r : ℕ} → Program F Input r → Program F Input' r
  | 0, .nil => .nil
  | _ + 1, .step p g => (p.mapInput f).step (g.mapInput f)

@[simp] theorem eval_mapInput (f : Input → Input') {r : ℕ} (p : Program F Input r)
    (inputs : Input' → F) :
    ∀ i : Fin r, (p.mapInput f).eval inputs i = p.eval (inputs ∘ f) i := by
  induction p with
  | nil => intro i; exact Fin.elim0 i
  | @step r p g ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [mapInput, eval_step_zero, Gate.eval_mapInput]
      rw [funext ih]
    · exact ih j

omit [Field F] in
@[simp] theorem cost_mapInput (f : Input → Input') {r : ℕ} (p : Program F Input r) :
    (p.mapInput f).cost = p.cost := by
  induction p with
  | nil => rfl
  | step p g ih => simp only [mapInput, cost_step, Gate.cost_mapInput, ih]

def mapSource (f : Input → Input' ⊕ F) : {r : ℕ} → Program F Input r → Program F Input' r
  | 0, .nil => .nil
  | _ + 1, .step p g => (p.mapSource f).step (g.mapSource f)

@[simp] theorem eval_mapSource (f : Input → Input' ⊕ F) {r : ℕ}
    (p : Program F Input r) (inputs : Input' → F) :
    ∀ i : Fin r, (p.mapSource f).eval inputs i =
      p.eval (fun j => Sum.elim inputs id (f j)) i := by
  induction p with
  | nil => intro i; exact Fin.elim0 i
  | @step r p g ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [mapSource, eval_step_zero, Gate.eval_mapSource]
      rw [funext ih]
    · exact ih j

omit [Field F] in
@[simp] theorem cost_mapSource (f : Input → Input' ⊕ F) {r : ℕ}
    (p : Program F Input r) : (p.mapSource f).cost = p.cost := by
  induction p with
  | nil => rfl
  | step p g ih => simp only [mapSource, cost_step, Gate.cost_mapSource, ih]

structure Substituted {r s : ℕ} (p : Program F Input r) (q : Program F Mid s)
    (wires : Mid → Fin r) where
  registers : ℕ
  program : Program F Input registers
  oldOutput : Fin r → Fin registers
  output : Fin s → Fin registers
  correctOld : ∀ inputs i, program.eval inputs (oldOutput i) = p.eval inputs i
  correct : ∀ inputs i, program.eval inputs (output i) =
    q.eval (fun j => p.eval inputs (wires j)) i
  cost_eq : program.cost = p.cost + q.cost

namespace Substituted

def step {r s : ℕ} {p : Program F Input r} {q : Program F Mid s}
    {wires : Mid → Fin r} (a : Substituted p q wires)
    (g : Gate F Mid (Fin s)) (h : Gate F Input (Fin a.registers))
    (heval : ∀ inputs, h.eval inputs (a.program.eval inputs) =
      g.eval (fun j => p.eval inputs (wires j))
        (q.eval (fun j => p.eval inputs (wires j))))
    (hcost : h.cost = g.cost) : Substituted p (q.step g) wires where
  registers := a.registers + 1
  program := a.program.step h
  oldOutput := fun i => (a.oldOutput i).succ
  output := Fin.cases 0 (fun i => (a.output i).succ)
  correctOld := by
    intro inputs i
    exact a.correctOld inputs i
  correct := by
    intro inputs i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact heval inputs
    · exact a.correct inputs j
  cost_eq := by
    simp only [cost_step, a.cost_eq, hcost, Nat.add_assoc]

end Substituted

def substitute {r : ℕ} (p : Program F Input r) :
    {s : ℕ} → (q : Program F Mid s) → (wires : Mid → Fin r) → Substituted p q wires
  | 0, .nil, wires =>
    { registers := r
      program := p
      oldOutput := id
      output := Fin.elim0
      correctOld := fun _ _ => rfl
      correct := fun _ i => Fin.elim0 i
      cost_eq := by simp only [cost, Nat.add_zero] }
  | _ + 1, .step q g, wires =>
    let a := substitute p q wires
    match g with
    | .input j =>
      { registers := a.registers
        program := a.program
        oldOutput := a.oldOutput
        output := Fin.cases (a.oldOutput (wires j)) a.output
        correctOld := a.correctOld
        correct := by
          intro inputs i
          refine Fin.cases ?_ (fun k => ?_) i
          · exact a.correctOld inputs (wires j)
          · exact a.correct inputs k
        cost_eq := by
          simpa only [cost_step, Gate.cost, Nat.add_zero] using a.cost_eq }
    | .constant z =>
      a.step (.constant z) (.constant z) (fun _ => rfl) rfl
    | .add i j =>
      a.step (.add i j) (.add (a.output i) (a.output j))
        (by intro inputs; simp only [Gate.eval, a.correct]) rfl
    | .sub i j =>
      a.step (.sub i j) (.sub (a.output i) (a.output j))
        (by intro inputs; simp only [Gate.eval, a.correct]) rfl
    | .mul i j =>
      a.step (.mul i j) (.mul (a.output i) (a.output j))
        (by intro inputs; simp only [Gate.eval, a.correct]) rfl

end Program

end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_Arithmetic_Padding
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalMatrixAlgorithm.cost_ofDivisionFree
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

def padSource {a b c A B C : ℕ} : MatrixInput A B C → MatrixInput a b c ⊕ F
  | .inl (i, j) => if hi : i.val < a then
      if hj : j.val < b then .inl (.inl (⟨i.val, hi⟩, ⟨j.val, hj⟩)) else .inr 0
    else .inr 0
  | .inr (j, k) => if hj : j.val < b then
      if hk : k.val < c then .inl (.inr (⟨j.val, hj⟩, ⟨k.val, hk⟩)) else .inr 0
    else .inr 0

namespace MatrixAlgorithm

def pad {a b c A B C : ℕ} (ha : a ≤ A) (_hb : b ≤ B) (hc : c ≤ C)
    (P : MatrixAlgorithm F A B C) : MatrixAlgorithm F a b c where
  registers := P.registers
  program := P.program.mapSource (padSource (a := a) (b := b) (c := c))
  output := fun i k => P.output (Fin.castLE ha i) (Fin.castLE hc k)

@[simp] theorem pad_cost_eq {a b c A B C : ℕ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (P : MatrixAlgorithm F A B C) : (pad ha hb hc P).cost = P.cost :=
  Program.cost_mapSource (padSource (a := a) (b := b) (c := c)) P.program

end MatrixAlgorithm

end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_Arithmetic_RecursiveBlockPrograms
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalMatrixAlgorithm.cost_ofDivisionFree _root_.OAI.MatrixMultiplication.Arithmetic.MatrixAlgorithm.pad_cost_eq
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

structure Family (F Input Output : Type*) where
  registers : ℕ
  program : Program F Input registers
  output : Output → Fin registers

namespace Family

variable {Input Mid Output : Type*}

def cost (p : Family F Input Output) : ℕ := p.program.cost

def expressions [Fintype Output] (e : Output → Expression F Input) : Family F Input Output :=
  let p := Expression.compileFamily e
  ⟨p.registers, p.program, p.output⟩

def compose (p : Family F Input Mid) (q : Family F Mid Output) : Family F Input Output :=
  let s := p.program.substitute q.program p.output
  ⟨s.registers, s.program, fun o => s.output (q.output o)⟩

theorem cost_compose (p : Family F Input Mid) (q : Family F Mid Output) :
    (compose p q).cost = p.cost + q.cost :=
  (p.program.substitute q.program p.output).cost_eq

def mapInputs {NewInput : Type*} (f : Input → NewInput) (p : Family F Input Output) :
    Family F NewInput Output :=
  ⟨p.registers, p.program.mapInput f, p.output⟩

def parallel : (r : ℕ) → (Fin r → Family F Input Output) → Family F Input (Fin r × Output)
  | 0, _ => ⟨0, Program.nil, fun o => Fin.elim0 o.1⟩
  | r + 1, p =>
    let head := p 0
    let tail := parallel r (fun i => p i.succ)
    { registers := head.registers + tail.registers
      program := head.program.append tail.program
      output := fun o => Fin.cases
        (Program.oldIndex _ _ (head.output o.2))
        (fun i => Program.newIndex _ _ (tail.output (i, o.2))) o.1 }

def copies (r : ℕ) (p : Family F Input Output) :
    Family F (Fin r × Input) (Fin r × Output) :=
  parallel r (fun i => p.mapInputs (fun x => (i, x)))

def ofMatrix {m l q : ℕ} (p : MatrixAlgorithm F m l q) :
    Family F (MatrixInput m l q) (Fin m × Fin q) :=
  ⟨p.registers, p.program, fun o => p.output o.1 o.2⟩

omit [Field F] in
@[simp] theorem cost_ofMatrix {m l q : ℕ} (p : MatrixAlgorithm F m l q) :
    (ofMatrix p).cost = p.cost := rfl

end Family

section BlockPrograms

variable {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

def inputExpressions (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F) :
    Fin r × MatrixInput m₁ m₂ m₃ →
      Expression F (MatrixInput (n₁ * m₁) (n₂ * m₂) (n₃ * m₃))
  | (q, .inl (s, t)) => LinearExpression.linear (a q)
      (fun x => .inl (join x.1 s, join x.2 t))
  | (q, .inr (t, u)) => LinearExpression.linear (b q)
      (fun y => .inr (join y.1 t, join y.2 u))

def inputFamily (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F) :
    Family F (MatrixInput (n₁ * m₁) (n₂ * m₂) (n₃ * m₃))
      (Fin r × MatrixInput m₁ m₂ m₃) :=
  Family.expressions (inputExpressions a b)

def recursiveProducts (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F) (p : MatrixAlgorithm F m₁ m₂ m₃) :
    Family F (MatrixInput (n₁ * m₁) (n₂ * m₂) (n₃ * m₃))
      (Fin r × (Fin m₁ × Fin m₃)) :=
  (inputFamily a b).compose (Family.copies r (Family.ofMatrix p))

def outputFamily (c : Fin r → Fin n₃ × Fin n₁ → F) :
    Family F (Fin r × (Fin m₁ × Fin m₃)) (Fin (n₁ * m₁) × Fin (n₃ * m₃)) :=
  Family.expressions (outputExpressions c)

def algorithm (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F) (c : Fin r → Fin n₃ × Fin n₁ → F)
    (p : MatrixAlgorithm F m₁ m₂ m₃) :
    MatrixAlgorithm F (n₁ * m₁) (n₂ * m₂) (n₃ * m₃) :=
  let f := (recursiveProducts a b p).compose (outputFamily c)
  ⟨f.registers, f.program, fun i k => f.output (i, k)⟩

end BlockPrograms

end MatrixMultiplication.Arithmetic.RecursiveBlock

end

end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Asymptotic
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From finite height bounds to arithmetic exponents

Evaluate the finite bound at base sizes `2 ^ k`. Rounding each dimension
up only increases its logarithmic load. The logarithm of a constant in
a polynomial cost bound contributes a fixed additive term, which disappears
when the inequality holds at every dyadic scale.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

noncomputable section

/-- Logarithmic site loads at the three rounded wire dimensions of base size `N`. -/
def scaledLoads (N : ℕ) (w12 w23 w31 : ℝ) : Fin 3 → ℝ :=
  loads (Real.logb 2 (wireDimension N w12)) (Real.logb 2 (wireDimension N w23))
    (Real.logb 2 (wireDimension N w31))

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Tensor
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

section Rank

variable {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y]

/-- Expanding in the coordinate bases of the first two sites gives a finite
decomposition into simple tensors. -/
theorem exists_rankAtMost (T : Tensor F X Y Z) : ∃ r, Tensor.RankAtMost T r := by
  classical
  let a : X × Y → X → F := fun p x => if p.1 = x then 1 else 0
  let b : X × Y → Y → F := fun p y => if p.2 = y then 1 else 0
  let c : X × Y → Z → F := fun p => T p.1 p.2
  refine ⟨Fintype.card (X × Y), ?_⟩
  have h : T = fun x y z => ∑ p, Tensor.rankOne (a p) (b p) (c p) x y z := by
    funext x y z
    simp [a, b, c, Tensor.rankOne, Fintype.sum_prod_type, ite_mul, mul_ite]
  rw [h]
  exact Tensor.rankAtMost_sum_rankOne a b c

/-- The least number of simple tensors in a decomposition over the ground field. -/
def tensorRank (T : Tensor F X Y Z) : ℕ := by
  classical
  exact Nat.find (exists_rankAtMost T)

theorem rankAtMost_tensorRank (T : Tensor F X Y Z) : Tensor.RankAtMost T (tensorRank T) := by
  classical
  exact Nat.find_spec (exists_rankAtMost T)

/-- The infimum of the positive tensor-power rank roots. -/
def asymptoticRank (T : Tensor F X Y Z) : ℝ :=
  ⨅ n : ℕ, (tensorRank (Tensor.power T (n + 1)) : ℝ) ^ ((n + 1 : ℝ)⁻¹)

end Rank

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Circuit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- Number of scalar multiplication gates. Register loads, additions and
subtractions contribute zero. -/
def multiplicationCount : {r : ℕ} → Program F I r → ℕ
  | _, .nil => 0
  | _, .step p (.mul _ _) => multiplicationCount p + 1
  | _, .step p _ => multiplicationCount p

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ArithmeticExponent
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- The arithmetic exponent in base size `N` at three prescribed wire weights. -/
def formalOmega (F : Type*) [Field F] (w12 w23 w31 : ℝ) : ℝ :=
  sInf {τ : ℝ | FormalAdmissibleExponent F w12 w23 w31 τ}

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_WordPermutations
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate permutations of words of fixed content

The balanced words in the permutation stretch are the special case where every
letter has the same multiplicity. The coordinate permutation carrying one word
to another is assembled from bijections between their corresponding fibers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace WordsOfContent

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {counts : α → ℕ}

/-- A bijection of each pair of letter fibers gives a permutation of all positions. -/
instance instIsPretransitivePerm : MulAction.IsPretransitive (Equiv.Perm ι) (WordsOfContent ι α counts) where
  exists_smul_eq v w := by
    let e (a : α) : {i : ι // w.1 i = a} ≃ {i : ι // v.1 i = a} :=
      Fintype.equivOfCardEq ((w.2 a).trans (v.2 a).symm)
    exact ⟨(Equiv.ofFiberEquiv e).symm,
      Subtype.ext (funext fun i ↦ Equiv.ofFiberEquiv_map e i)⟩

end WordsOfContent

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BalancedWords
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

def firstWord {R k : ℕ} (e : Fin (R * k) ≃ Fin R × Fin k) :
    BalancedWords R k :=
  ⟨fun i => (e i).1, fun a => (Fintype.card_congr (labelFiber _ e (fun _ => rfl) a)).trans
    (Fintype.card_fin _)⟩

def firstWordFiberEquiv {R k : ℕ}
    (w : BalancedWords R k) :
    {e // firstWord e = w} ≃ ((a : Fin R) → {i // w.1 i = a} ≃ Fin k) where
  toFun e := labelFiber w.1 e.1 fun i => congrArg (fun w => w.1 i) e.2
  invFun label := ⟨joinLabels w.1 label, Subtype.ext rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Prod.ext (congrArg (fun w => w.1 i) e.2).symm rfl
  right_inv label := by
    funext a
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Book
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The metric of the three-page book

The positive coordinate axes in three-dimensional ℓ¹ realize the metric
tripod. Taking its Euclidean metric product with the spine identifies the
three copies of the spine. We compute the distances used for the three tips
and the two base points in the finite-rank argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open WithLp
open scoped NNReal

theorem tripod_dist_same (i : Fin 3) (r s : ℝ≥0) :
    dist (tripodPoint i r) (tripodPoint i s) = |(r : ℝ) - s| := by
  exact PiLp.dist_single_same 1 (fun _ : Fin 3 => ℝ) i (r : ℝ) (s : ℝ)

theorem tripod_dist_of_ne {i j : Fin 3} (hij : i ≠ j) (r s : ℝ≥0) :
    dist (tripodPoint i r) (tripodPoint j s) = (r : ℝ) + s := by
  change dist (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ) : PiLp 1 (fun _ : Fin 3 => ℝ))
    (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 j (s : ℝ)) = _
  rw [PiLp.dist_eq_of_L1]
  have h (k : Fin 3) : dist (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ) k) (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 j (s : ℝ) k) =
      (if k = i then (r : ℝ) else 0) + (if k = j then (s : ℝ) else 0) := by
    by_cases hi : k = i
    · subst k
      simp [hij]
    · by_cases hj : k = j
      · subst k
        simp [hi, Real.dist_eq]
      · simp [hi, hj]
  simp_rw [h]
  simp [Finset.sum_add_distrib]

theorem book_dist {E : Type*} [PseudoMetricSpace E] (i j : Fin 3) (r s : ℝ≥0) (p q : E) :
    dist (bookPoint i r p) (bookPoint j s q) =
      Real.sqrt ((if i = j then |(r : ℝ) - s| else (r : ℝ) + s) ^ 2 + dist p q ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  change (dist (tripodPoint i r) (tripodPoint j s) ^ (2 : ENNReal).toReal +
      dist p q ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) = _
  rw [Real.sqrt_eq_rpow]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  by_cases h : i = j
  · subst j
    simp [tripod_dist_same]
  · simp [h, tripod_dist_of_ne h]

theorem book_dist_distinct_tips {E : Type*} [PseudoMetricSpace E] {i j : Fin 3}
    (hij : i ≠ j) (r s : ℝ≥0) (p : E) :
    dist (bookPoint i r p) (bookPoint j s p) = (r : ℝ) + s := by
  rw [book_dist]
  simp only [ite_eq_right_iff.mpr (fun h => (hij h).elim), dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq (add_nonneg r.2 s.2)

theorem bookTip_dist (r : Fin 3 → ℝ≥0) {i j : Fin 3} (hij : i ≠ j) :
    dist (bookTip r i) (bookTip r j) = (r i : ℝ) + r j :=
  book_dist_distinct_tips hij _ _ _

theorem bookSpine_dist : dist (bookSpine (-1)) (bookSpine 1) = 2 := by
  norm_num [bookSpine, book_dist, Real.dist_eq]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PermutationStretch
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The independent diagonals in the permutation stretch

Write the sites as a common site `u` and two families `B`, `C`. The other sites
carry one-dimensional spaces. We keep the coordinates at *each* site of each
family. A tagged permutation acts on the power factors at all sites of `C`.
A local map at `u` reads the tag chosen for a pair of words and completes the
permutation of the private `C` tensor. This yields equation `doubling-independent`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section

variable {K B C : Type*} [CommSemiring K]

/-- An ordinary restriction, with a separate matrix at every site of `B` and `C`. -/
def SiteRestriction [Fintype B] [Fintype C]
    {U U' : Type*} {X X' : B → Type*} {Y Y' : C → Type*}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (target : Tensor K U' (∀ b, X' b) (∀ c, Y' c))
    (source : Tensor K U (∀ b, X b) (∀ c, Y c)) : Prop :=
  ∃ (A : U' → U → K) (L : ∀ b, X' b → X b → K) (R : ∀ c, Y' c → Y c → K),
    target = Tensor.restrict A (fun x' x => ∏ b, L b (x' b) (x b))
      (fun y' y => ∏ c, R c (y' c) (y c)) source

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteRestrictionBridge
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- The basis at each site, with no grouping of private sites. -/
def bookLeg {B C : Type*} (U : Type u) (X : B → Type u) (Y : C → Type u) :
    BookSite B C → Type u
  | .inl _ => U
  | .inr (.inl b) => X b
  | .inr (.inr c) => Y c

instance instFintypeBookLeg {B C : Type*} {U : Type u} {X : B → Type u} {Y : C → Type u}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] :
    ∀ i, Fintype (bookLeg U X Y i)
  | .inl _ => inferInstanceAs (Fintype U)
  | .inr (.inl b) => inferInstanceAs (Fintype (X b))
  | .inr (.inr c) => inferInstanceAs (Fintype (Y c))

variable {K B C : Type*}
variable {U : Type u} {X : B → Type u} {Y : C → Type u}
variable {U' : Type v} {X' : B → Type v} {Y' : C → Type v}

/-- Writing a site assignment as its common coordinate and its two families of
private coordinates. -/
def bookCoordinates : (∀ i, bookLeg U X Y i) ≃ U × (∀ b, X b) × (∀ c, Y c) where
  toFun x := (x (.inl ()), fun b => x (.inr (.inl b)), fun c => x (.inr (.inr c)))
  invFun x
    | .inl _ => x.1
    | .inr (.inl b) => x.2.1 b
    | .inr (.inr c) => x.2.2 c
  left_inv := by intro x; funext i; rcases i with _ | b | c <;> rfl
  right_inv := by rintro ⟨u, x, y⟩; rfl

/-- Interpret grouped coefficient arguments as a tensor on the full site set. -/
def bookTensor (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (x : ∀ i, bookLeg U X Y i) : K :=
  T (bookCoordinates x).1 (bookCoordinates x).2.1 (bookCoordinates x).2.2

variable [CommSemiring K] [Fintype B] [Fintype C]
  [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

local instance (priority := 4000) instDecidableEq_solutions_r0d512c_1 {A : Type*} : DecidableEq A := Classical.decEq A
theorem bookRestriction_sum (M : ∀ i, bookLeg U' X' Y' i → bookLeg U X Y i → K)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (x : ∀ i, bookLeg U' X' Y' i) :
    (∑ a, bookTensor T a * ∏ i, M i (x i) (a i)) = Tensor.restrict (M (.inl ()))
      (fun y' y => ∏ b, M (.inr (.inl b)) (y' b) (y b))
      (fun z' z => ∏ c, M (.inr (.inr c)) (z' c) (z c)) T
      (bookCoordinates x).1 (bookCoordinates x).2.1 (bookCoordinates x).2.2 := by
  let e := bookCoordinates (U := U) (X := X) (Y := Y)
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.prod_sum_type, Fintype.prod_unique,
    Tensor.restrict, bookTensor, e, bookCoordinates, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ac_rfl

/-- Separate site matrices are equivalent to the restriction preorder on arbitrary
site-indexed tensors, in either direction. -/
theorem siteRestriction_iff_isRestriction
    (T : Tensor K U' (∀ b, X' b) (∀ c, Y' c)) (S : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    SiteRestriction T S ↔ Crossing.IsRestriction (bookTensor T) (bookTensor S) := by
  constructor
  · rintro ⟨A, L, R, rfl⟩
    let M : ∀ i, bookLeg U' X' Y' i → bookLeg U X Y i → K
      | .inl _ => A
      | .inr (.inl b) => L b
      | .inr (.inr c) => R c
    exact ⟨M, fun x => (bookRestriction_sum M S x).symm⟩
  · rintro ⟨M, hM⟩
    refine ⟨M (.inl ()), fun b => M (.inr (.inl b)), fun c => M (.inr (.inr c)), ?_⟩
    funext u x y
    let a := bookCoordinates.symm (u, x, y)
    exact (hM a).trans (bookRestriction_sum M S a)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookRaw
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Book-site coordinates as a finite tensor format -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

universe u v

variable {K B C : Type*}
  {U : Type u} {X : B → Type u} {Y : C → Type u}
  {U' : Type u} {X' : B → Type u} {Y' : C → Type u}
  [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
  [Fintype U'] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y' c)]

/-- The finite tensor on the entire book site set, with its format recorded. -/
def bookRaw (T : Tensor K U (∀ b, X b) (∀ c, Y c)) : SiteTensor.Raw (BookSite B C) K :=
  ⟨bookLeg U X Y, inferInstance, bookTensor T⟩

/-- Passing to the raw format preserves the exact coefficient tensor's
nonvanishing. -/
theorem bookRaw_coeff_ne_zero_iff [Zero K] (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    (bookRaw T).coeff ≠ 0 ↔ T ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext u x y
    exact congrFun h (bookCoordinates.symm (u, x, y))
  · rintro rfl
    rfl

/-- Book-site restrictions are precisely restrictions in the full finite tensor format. -/
theorem bookRaw_restricts_iff [CommSemiring K] [Fintype B] [Fintype C]
    (T : Tensor K U' (∀ b, X' b) (∀ c, Y' c)) (S : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    (bookRaw T).Restricts (bookRaw S) ↔ SiteRestriction T S :=
  (siteRestriction_iff_isRestriction T S).symm

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SliceRestriction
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

/-- The private slice space on the group `B`. -/
def leftSliceSpace (T : Tensor K U B C) : Submodule K (B → K) :=
  sliceSpace (fun p : U × C => fun b => T p.1 b p.2)

/-- The private slice space on the group `C`. -/
def rightSliceSpace (T : Tensor K U B C) : Submodule K (C → K) :=
  sliceSpace (fun p : U × B => T p.1 p.2)

def leftSlice (T : Tensor K U B C) (u : U) (c : C) : leftSliceSpace T :=
  ⟨fun b => T u b c, Submodule.subset_span ⟨(u, c), rfl⟩⟩

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GroupedProduct
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Collapsing two private sets in opposite directions

Each grouped placement is regarded as a private tensor on the original set of
sites, by inserting one-dimensional legs. The original tensor is a restriction
of the literal product of these two tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

variable {K : Type*} [Field K] {B C U : Type} [Fintype B] [Fintype C] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- Group all `C` indices at the common site and leave one coordinate there
for each original coordinate on `B`. -/
def groupRight (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    Tensor K (U × (∀ c, Y c)) (∀ b, X b) (C → Unit) := fun p x _ => T p.1 x p.2

/-- Group all `B` indices at the common site and retain the `C` coordinates. -/
def groupLeft (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    Tensor K (U × (∀ b, X b)) (B → Unit) (∀ c, Y c) := fun p _ y => T p.1 p.2 y

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookCollapseLeft
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping the left private sites at the common site -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

/-- Move every site of the left branch to the common site. -/
def collapseBookLeft {B C : Type} : BookSite B C → BookSite B C
  | .inl _ => .inl ()
  | .inr (.inl _) => .inl ()
  | .inr (.inr c) => .inr (.inr c)

variable {B C U : Type} {X : B → Type} {Y : C → Type}

def leftCommonFiber :
    ((k : {k : BookSite B C // collapseBookLeft k = .inl ()}) → bookLeg U X Y k.val) ≃
      U × (∀ b, X b) where
  toFun f := (f ⟨.inl (), rfl⟩, fun b => f ⟨.inr (.inl b), rfl⟩)
  invFun p
    | ⟨.inl _, _⟩ => p.1
    | ⟨.inr (.inl b), _⟩ => p.2 b
    | ⟨.inr (.inr _), h⟩ => nomatch h
  left_inv f := by
    funext ⟨k, hk⟩
    rcases k with _ | b | c
    · rfl
    · rfl
    · cases hk
  right_inv _ := rfl

def leftCollapseLeg (j : BookSite B C) :
    ((k : {k // collapseBookLeft k = j}) → bookLeg U X Y k.val) ≃
      bookLeg (U × (∀ b, X b)) (fun _ : B => Unit) Y j := by
  rcases j with _ | b | c
  · exact leftCommonFiber
  · apply fiberEmptyEquiv
    rintro (_ | _ | _) <;> simp [collapseBookLeft]
  · apply fiberAtEquiv collapseBookLeft _ (.inr (.inr c))
    rintro (_ | _ | _) <;> simp [collapseBookLeft]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookCollapseRight
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The placement grouping the right-hand family at the common site -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation SiteTensor
open scoped Classical

variable {B C : Type}

/-- Move every index of the right-hand family to the common site. -/
def collapseBookRight : BookSite B C → BookSite B C
  | .inl _ => .inl ()
  | .inr (.inl b) => .inr (.inl b)
  | .inr (.inr _) => .inl ()

/-- The coordinates grouped at the center are the old center coordinate
and one coordinate from every right-hand site. -/
def centerRightEquiv {U : Type} (X : B → Type) (Y : C → Type) :
    ((i : {i : BookSite B C // collapseBookRight i = .inl ()}) → bookLeg U X Y i.val) ≃
      (U × (∀ c, Y c)) where
  toFun x := (x ⟨.inl (), rfl⟩, fun c => x ⟨.inr (.inr c), rfl⟩)
  invFun p
    | ⟨.inl _, _⟩ => p.1
    | ⟨.inr (.inr c), _⟩ => p.2 c
  left_inv _ := by
    funext ⟨i, hi⟩
    obtain _ | (b | c) := i
    · rfl
    · contradiction
    · rfl
  right_inv _ := rfl

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookDilation
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

/-- Multiply all heights and horizontal coordinates by the same factor. -/
def bookDilate (c : ℝ≥0) (x : Book E) : Book E :=
  toLp 2 (⟨(c : ℝ) • x.fst.val, by
    obtain ⟨i, r, hr⟩ := x.fst.property
    refine ⟨i, c * r, ?_⟩
    rw [hr]
    apply PiLp.ext
    intro j
    by_cases hj : j = i <;> simp [hj]⟩, (c : ℝ) • x.snd)

theorem bookDilate_dist (c : ℝ≥0) (x y : Book E) :
    dist (bookDilate c x) (bookDilate c y) = (c : ℝ) * dist x y := by
  have formula (a b : Book E) : dist a b =
      Real.sqrt (dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2) := by
    rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal), Real.sqrt_eq_rpow]
    norm_num
  rw [formula, formula x y]
  change Real.sqrt (dist ((c : ℝ) • x.fst.val) ((c : ℝ) • y.fst.val) ^ 2 +
    dist ((c : ℝ) • x.snd) ((c : ℝ) • y.snd) ^ 2) = _
  rw [dist_smul₀, dist_smul₀, Real.norm_eq_abs, NNReal.abs_eq, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, NNReal.abs_eq]
  rfl

/-- The unit-depth slabs over the central closed unit ball in the spine. -/
def boundedBook (E : Type*) [NormedAddCommGroup E] : Set (Book E) :=
  {x | ‖x.fst.val‖ ≤ 1 ∧ ‖x.snd‖ ≤ 1}

omit [NormedSpace ℝ E] in
theorem bookPoint_mem_boundedBook (i : Fin 3) (r : ℝ≥0) (p : E) :
    bookPoint i r p ∈ boundedBook E ↔ r ≤ 1 ∧ ‖p‖ ≤ 1 := by
  change ‖PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ)‖ ≤ 1 ∧ ‖p‖ ≤ 1 ↔ _
  simp

/-- The common origin of the three bounded pages. -/
def boundedBookOrigin : boundedBook E :=
  ⟨bookPoint 0 0 0, (bookPoint_mem_boundedBook _ _ _).2 (by simp)⟩

theorem eventually_bookDilate_mem (x : Book E) :
    ∀ᶠ n in atTop, bookDilate (bookShrink n) x ∈ boundedBook E := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x.fst.val‖ ‖x.snd‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : max ‖x.fst.val‖ ‖x.snd‖ ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  change ‖(bookShrink n : ℝ) • x.fst.val‖ ≤ 1 ∧ ‖(bookShrink n : ℝ) • x.snd‖ ≤ 1
  simp only [norm_smul, Real.norm_eq_abs, NNReal.abs_eq]
  simp only [bookShrink, NNReal.coe_inv,
    NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, inv_mul_eq_div]
  constructor <;> apply (div_le_one (by positivity)).2
  · exact (le_max_left _ _).trans hle
  · exact (le_max_right _ _).trans hle

/-- At magnification `n+1`, use the point shrunk by `1/(n+1)` whenever it
belongs to the unit slabs. The fallback affects only finitely many indices. -/
def bookApprox (n : ℕ) (x : Book E) : boundedBook E := by
  classical
  exact if h : bookDilate (bookShrink n) x ∈ boundedBook E then ⟨_, h⟩ else boundedBookOrigin

theorem eventually_bookApprox_dist (x y : Book E) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * dist (bookApprox n x) (bookApprox n y) = dist x y := by
  filter_upwards [eventually_bookDilate_mem x, eventually_bookDilate_mem y] with n hx hy
  simp only [bookApprox, dite_eq_left hx, dite_eq_left hy, Subtype.dist_eq, bookDilate_dist, ← mul_assoc,
    bookShrink_cancel, one_mul]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TangentApproximation
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous realization of tangent-cone distances by rescaled configurations

Each finite configuration in the completed tangent cone can be approximated
at every sufficiently small scale from the sequence `1 / (n + 1)`. Directing
these configurations by finite sets of marked points and increasing precision
gives a single pointed blowup which realizes all the tangent distances.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology UniformSpace HyperbolicObstruction

variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

/-- Every sufficiently fine rescaling approximately realizes the distances of a
given finite family in the completed tangent cone, and preserves its basepoint. -/
theorem tangentCone_finite_approx (s : Finset (TangentCone h o)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ f : TangentCone h o → X, f (TangentCone.vertex h o) = o ∧
      ∀ p ∈ s, ∀ q ∈ s,
        dist (dist (f p) (f q) / TangentCone.shrink n) (dist p q) < ε := by
  classical
  let v := TangentCone.vertex h o
  choose a ha using fun p : TangentCone h o =>
    Completion.denseRange_coe.exists_dist_lt p (show 0 < ε / 4 by positivity)
  let r (p : TangentCone h o) : TangentRay h o := if p = v then TangentRay.vertex h o else a p
  have hclose (p : TangentCone h o) : dist p (r p : TangentCone h o) < ε / 4 := by
    by_cases hp : p = v
    · subst p
      simpa [r, v, TangentCone.vertex] using (show (0 : ℝ) < ε / 4 by positivity)
    · simpa [r, hp] using ha p
  have hev (p q : TangentCone h o) : ∀ᶠ n : ℕ in atTop,
      dist (TangentCone.approxDist h o (r p) (r q) n) (dist (r p) (r q)) < ε / 2 :=
    (Metric.tendsto_nhds.mp (TangentCone.approxDist_tendsto h o (r p) (r q)))
      (ε / 2) (by positivity)
  filter_upwards [(s.eventually_all).2 (fun p _ => (s.eventually_all).2 (fun q _ => hev p q))]
    with n hn
  refine ⟨fun p => TangentCone.atScale h o (TangentCone.shrink n) (r p), ?_, ?_⟩
  · dsimp only [TangentCone.atScale, r, v]
    simp [TangentRay.vertex, (CATZero.segment_spec h o o).1]
  · intro p hp q hq
    have hnear := dist_dist_dist_le p q (r p : TangentCone h o) (r q : TangentCone h o)
    rw [Completion.dist_eq, dist_comm (dist p q)] at hnear
    change dist (TangentCone.approxDist h o (r p) (r q) n) (dist p q) < ε
    exact (dist_triangle _ (dist (r p) (r q)) _).trans_lt
      (by linarith [hn p hp q hq, hclose p, hclose q])

/-- A single net of positive rescalings realizes every tangent distance. The
maps fix the vertex, so taking one point there gives the corresponding
convergence of the rescaled distances to the basepoint. -/
theorem tangentCone_pointed_approx :
    ∃ (scale : Finset (TangentCone h o) × ℕ → ℝ)
      (point : Finset (TangentCone h o) × ℕ → TangentCone h o → X),
      (∀ i, 0 < scale i) ∧ Tendsto scale atTop (𝓝[>] 0) ∧
      (∀ i, point i (TangentCone.vertex h o) = o) ∧
      ∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i) atTop
        (𝓝 (dist p q)) := by
  classical
  let I := Finset (TangentCone h o) × ℕ
  have hx (i : I) : ∃ k : ℕ, i.2 ≤ k ∧ ∃ f : TangentCone h o → X,
      f (TangentCone.vertex h o) = o ∧ ∀ p ∈ i.1, ∀ q ∈ i.1,
        dist (dist (f p) (f q) / TangentCone.shrink k) (dist p q) < TangentCone.shrink i.2 :=
    ((eventually_ge_atTop i.2).and
      (tangentCone_finite_approx h o i.1 (TangentCone.shrink_pos i.2))).exists
  choose k hk f hf hdist using hx
  have hsnd : Tendsto (fun i : I => i.2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop ((∅, n) : I)).mono fun _ hi => hi.2
  refine ⟨fun i => TangentCone.shrink (k i), f, fun i => TangentCone.shrink_pos _,
    TangentCone.shrink_tendsto.comp (tendsto_atTop_mono hk hsnd), hf, ?_⟩
  intro p q
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hsmall := ((tendsto_nhds_of_tendsto_nhdsWithin TangentCone.shrink_tendsto).comp
    hsnd).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop (({p, q}, 0) : I), hsmall] with i hi he
  exact (hdist i p (hi.1 (by simp)) q (hi.1 (by simp))).trans he

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PriceBlowup
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- The completed metric tangent cone carries spectral prices over the original
field. Representatives are chosen jointly for all its points and independently
of the local tensor formats. -/
def tangentCone {Z : Type*} [MetricSpace Z] (H : SpectralPlacementPrices K Z)
    (h : CATZero Z) (o : Z) : SpectralPlacementPrices K (TangentCone h o) := by
  classical
  apply Classical.choice
  obtain ⟨s, f, hs, _, _, hd⟩ := tangentCone_pointed_approx h o
  let u := Ultrafilter.of (atTop : Filter (Finset (TangentCone h o) × ℕ))
  exact ⟨H.blowup u s hs f (TangentCone.vertex h o)
    (fun p q => (hd p q).mono_left (Ultrafilter.of_le _))⟩

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookDilationPrices
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_empty _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_singleton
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

theorem bookApprox_tendsto (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (f : boundedBook E → X) (hf : Isometry f) (p q : Book E) :
    Tendsto (fun n => dist (f (bookApprox n p)) (f (bookApprox n q)) / bookScale n)
      (U : Filter ℕ) (𝓝 (dist p q)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_bookApprox_dist p q).filter_mono hU] with n hn
  simpa only [bookScale, hf.dist_eq, div_inv_eq_mul, mul_comm] using hn.symm

/-- Rescale the prices from the bounded slabs by the same integer factors
as their distances. This computes all limiting prices over the original field. -/
def SpectralPlacementPrices.bookOfIsometry (P : SpectralPlacementPrices K X)
    (f : boundedBook E → X) (hf : Isometry f) : SpectralPlacementPrices K (Book E) :=
  P.blowup (Ultrafilter.of atTop) bookScale (fun n => by dsimp [bookScale] <;> positivity)
    (fun n p => f (bookApprox n p)) boundedBookOrigin.val
    (bookApprox_tendsto _ (Ultrafilter.of_le _) f hf)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_StretchPrice
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Log prices on tensor coefficients at the sites of the stretch

An evaluation on restriction classes can be read on any finite set of local
coordinates. We record the monotonicity and finite ordinary-sum laws of this
coordinate evaluation for use in selecting one common summand.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

/-- The coordinate evaluation of a price on the sites `u`, `B`, `C`. The
ordinary-sum coefficient is the log price of a binary diagonal on these sites.
At the zero tensor the conventional extension of a nonnegative log price is zero. -/
structure SitePriceEval (K : Type*) [CommSemiring K] (B C : Type) [Fintype B] [Fintype C] where
  value : {U : Type} → {X : B → Type} → {Y : C → Type} → [Fintype U] →
    [∀ b, Fintype (X b)] → [∀ c, Fintype (Y c)] → Tensor K U (∀ b, X b) (∀ c, Y c) → ℝ
  mono : ∀ {U U' : Type} {X X' : B → Type} {Y Y' : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    [Fintype U'] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y' c)]
    {T : Tensor K U (∀ b, X b) (∀ c, Y c)} {T' : Tensor K U' (∀ b, X' b) (∀ c, Y' c)},
    SiteRestriction T' T → value T' ≤ value T

/-- The ordinary-sum estimate on a fixed format; only the index set and the
coordinates vary. At an all-zero sum the extension by zero gives the same estimate. -/
def SitePriceEval.OrdinarySumBound {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]
    (p : SitePriceEval K B C) (D : ℝ) : Prop :=
  ∀ {L U : Type} {X : B → Type} {Y : C → Type}
    [Fintype L] [Nonempty L] [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)), ∃ i,
      p.value (fun u x y => ∑ l, T l u x y) ≤ p.value (T i) + D * Real.logb 2 (Fintype.card L)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_StretchProducts
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pricing the independent diagonals

The common target and the restriction produced by the permutation stretch factor
into private tensors and diagonals. All changes in the order of coordinates
take place separately at each original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

namespace SitePriceEval

/-- Sitewise tensor product in the common-site/two-family coordinates. -/
def splitProduct {U V : Type} {X X' : B → Type} {Y Y' : C → Type}
    (A : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)) :
    Tensor K (U × V) (∀ b, X b × X' b) (∀ c, Y c × Y' c) :=
  fun u x y => A u.1 (fun b => (x b).1) (fun c => (y c).1) *
    S u.2 (fun b => (x b).2) (fun c => (y c).2)

/-- Additivity of log price on binary products of nonzero tensors. -/
def BinaryProductAdditive (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X X' : B → Type} {Y Y' : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    (A : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)),
    A ≠ 0 → S ≠ 0 → p.value (splitProduct A S) = p.value A + p.value S

/-- Finite product additivity in the power coordinates used for product words. -/
def WordProductAdditive (p : SitePriceEval K B C) : Prop :=
  ∀ {J L U : Type} {X : B → Type} {Y : C → Type} [Fintype J] [DecidableEq J] [Fintype U]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)), (∀ l, T l ≠ 0) → ∀ s : J → L,
    p.value (PermutationControl.wordProduct T s) = ∑ j, p.value (T (s j))

end SitePriceEval

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PrivateProducts
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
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

open PermutationStretch Foundation
open scoped Classical BigOperators

variable (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O]

attribute [instance] PrivateData.finiteCenter PrivateData.finiteLeg

variable {K B C O}

/-- Insert scalar slots at all auxiliary sites, preserving nonvanishing. -/
def bookProduct {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (O : Type) [Fintype O] (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (hT : T ≠ 0) :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  Additive.ofMul ⟨ofRaw (Raw.withTrivial O (bookRaw T)), by
    change ofRaw (Raw.withTrivial O (bookRaw T)) ≠ 0
    rw [ne_eq, ofRaw_eq_zero_iff]
    intro he
    apply (bookRaw_coeff_ne_zero_iff T).mpr hT
    funext a
    exact congrFun he ((Raw.withTrivialIndex O (bookRaw T)).symm a)⟩

/-- The class of the binary diagonal occupied by both private sides. -/
def jointDiagonal (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O] :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  bookProduct O (diagAll (K := K) B C (Fin 2)) fun h => by
    simpa [diagAll, diagonalCoeff] using congrFun (congrFun (congrFun h 0) (fun _ => 0)) (fun _ => 0)

namespace PrivateData

/-- Embed a tensor on the first private side on all sites. -/
def left (O C : Type) [Fintype O] [Fintype C] (P : PrivateData K B) :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  bookProduct O (placeB C P.coeff) fun h => P.coeff_ne
    (funext fun u => funext fun x => congrFun (congrFun (congrFun h u) x) (fun _ => ()))

/-- Embed a tensor on the second private side on all sites. -/
def right (O B : Type) [Fintype O] [Fintype B] (Q : PrivateData K C) :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  bookProduct O (placeC B Q.coeff) fun h => Q.coeff_ne
    (funext fun u => funext fun y => congrFun (congrFun (congrFun h u) (fun _ => ())) y)

@[simp] theorem left_unit :
    left O C (unit K B) = 0 := by
  apply Additive.ext <| Subtype.ext ?_
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (X := Raw.withTrivial O (bookRaw (placeB C (unit K B).coeff)))
    (Y := Raw.one (BookSite B C ⊕ O) K)
    (fun i => ?_)
  · intro a; rfl
  · rcases i with ((_ | (_ | _)) | _) <;> exact Equiv.refl _

@[simp] theorem right_unit :
    right O B (unit K C) = 0 := by
  apply Additive.ext <| Subtype.ext ?_
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (X := Raw.withTrivial O (bookRaw (placeC B (unit K C).coeff)))
    (Y := Raw.one (BookSite B C ⊕ O) K)
    (fun i => ?_)
  · intro a; rfl
  · rcases i with ((_ | (_ | _)) | _) <;> exact Equiv.refl _

@[simp] theorem left_mul (P Q : PrivateData K B) :
    left O C (P.mul Q) = left O C P + left O C Q := by
  apply Additive.ext <| Subtype.ext ?_
  let X := Raw.withTrivial O (bookRaw (placeB C (mul P Q).coeff))
  let Y := (Raw.withTrivial O (bookRaw (placeB C P.coeff))).mul
    (Raw.withTrivial O (bookRaw (placeB C Q.coeff)))
  change ofRaw X = ofRaw Y
  let e (i : BookSite B C ⊕ O) : X.Leg i ≃ Y.Leg i := by
    rcases i with ((_ | (_ | _)) | _)
    · exact Equiv.refl _
    · exact Equiv.refl _
    · exact (Equiv.prodUnique Unit Unit).symm
    · exact (Equiv.prodUnique PUnit PUnit).symm
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent e fun _ => rfl)

@[simp] theorem right_mul (P Q : PrivateData K C) :
    right O B (P.mul Q) = right O B P + right O B Q := by
  apply Additive.ext <| Subtype.ext ?_
  let X := Raw.withTrivial O (bookRaw (placeC B (mul P Q).coeff))
  let Y := (Raw.withTrivial O (bookRaw (placeC B P.coeff))).mul
    (Raw.withTrivial O (bookRaw (placeC B Q.coeff)))
  change ofRaw X = ofRaw Y
  let e (i : BookSite B C ⊕ O) : X.Leg i ≃ Y.Leg i := by
    rcases i with ((_ | (_ | _)) | _)
    · exact Equiv.refl _
    · exact (Equiv.prodUnique Unit Unit).symm
    · exact Equiv.refl _
    · exact (Equiv.prodUnique PUnit PUnit).symm
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent e fun _ => rfl)

end PrivateData

/-- The submonoid of products of any number of binary joint diagonals and
private tensors. It is used only after adjoining one more binary diagonal. -/
def targetProducts (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O] :
    AddSubmonoid (NonzeroProduct (BookSite B C ⊕ O) K) where
  carrier := {t | ∃ n : ℕ, ∃ (p : PrivateData K B) (q : PrivateData K C),
    t = n • jointDiagonal K B C O + p.left O C + q.right O B}
  zero_mem' := ⟨0, PrivateData.unit K B, PrivateData.unit K C, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n, p, q, rfl⟩ ⟨m, p', q', rfl⟩
    refine ⟨n+m, p.mul p', q.mul q', ?_⟩
    simp only [add_nsmul, PrivateData.left_mul, PrivateData.right_mul]
    abel

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DoublingSelection
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Price selection on the tensor semiring of an actual field

All tensors, including those occupying auxiliary sites, are priced on the same
restriction quotient. The only ordinary-sum estimate used in the selection is
for a positive binary diagonal power times one tensor private to each side.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open PermutationStretch
open scoped NNReal

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- The binary diagonal on a private side, retaining a basis at the common site. -/
def privateDiagonal (K : Type*) [Field K] (B : Type) : PrivateData K B where
  Center := Fin 2
  Leg _ := Fin 2
  finiteCenter := inferInstance
  finiteLeg _ := inferInstance
  coeff := diagonalCoeff
  coeff_ne h := by
    simpa [diagonalCoeff] using congrFun (congrFun h 0) (fun _ => 0)

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_NatSpectralExponent
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural diagonal evaluations

Monotonicity on positive integer diagonals and multiplicativity force their
evaluation to be a single power, determined by the binary diagonal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real
open scoped NNReal

variable {A : Type*} [Semiring A] (v : A →* ℝ≥0)
  (hmono : ∀ {a b : ℕ}, 0 < a → a ≤ b → v (a : A) ≤ v (b : A))

include hmono in
/-- The diagonal exponent is `log₂(v 2)` over every semiring carrying a
monotone multiplicative evaluation on positive integer diagonals. -/
theorem spectral_natCast_eq_rpow (n : ℕ) (hn : 0 < n) :
    v (n : A) = (n : ℝ≥0) ^ logb 2 (v (2 : A)) := by
  apply NNReal.eq
  rw [NNReal.coe_rpow, NNReal.coe_natCast]
  have hv : 0 < (v (n : A) : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le (spectral_natCast_one_le v hmono n hn)
  apply (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn
      (show 0 < (v (n : A) : ℝ) from hv) (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0 < (n : ℝ)) _)
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  exact spectral_natCast_logb v hmono n hn

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PartialDiagonal
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The value of a diagonal supported on a subset of sites

The site set is partitioned into occupied sites `S` and auxiliary sites `O`.
The spectral point and its normalizing diagonal live on the entire set.
Multiplicativity and local coordinate projections force the value on the
partial diagonal to be a fixed power of its dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped NNReal

noncomputable section

variable (S O K : Type*) [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]

/-- A common label on `S`, with one-dimensional slots on `O`. -/
def Raw.supportDiagonal (α : Type) [Fintype α] : Raw.{0} (S ⊕ O) K :=
  Raw.withTrivial O (Raw.diagonal S K α)

/-- The partial diagonals form a multiplicative family of tensor classes. -/
def supportDiagonalHom : ℕ →* TensorClass.{0} (S ⊕ O) K where
  toFun n := ofRaw (Raw.supportDiagonal S O K (Fin n))
  map_one' := by
    have he := (Raw.diagonal_equiv S K (Equiv.ofUnique (Fin 1) PUnit))
    have hu := Raw.diagonal_unit_equivalent.{0} S K
    have h (X Y : Raw.{0} S K) (hXY : X.Equivalent Y) :
        ofRaw (Raw.withTrivial O X) = ofRaw (Raw.withTrivial O Y) :=
      ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts O hXY.1, Raw.withTrivial_restricts O hXY.2⟩
    exact (h _ _ he).trans ((h _ _ hu).trans
      (ofRaw_eq_iff.mpr (Raw.withTrivial_one_equivalent O)))
  map_mul' n m := by
    have he := Raw.diagonal_equiv S K (finProdFinEquiv (m := n) (n := m)).symm
    have hm := (Raw.diagonal_product_equivalent (I := S) (K := K) (α := Fin n) (β := Fin m))
    have h (X Y : Raw.{0} S K) (hXY : X.Equivalent Y) :
        ofRaw (Raw.withTrivial O X) = ofRaw (Raw.withTrivial O Y) :=
      ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts O hXY.1, Raw.withTrivial_restricts O hXY.2⟩
    exact (h _ _ he).trans ((h _ _ hm).symm.trans
      (ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O _ _)))

/-- Increasing the number of labels can only increase a partial diagonal. -/
theorem supportDiagonalHom_mono : Monotone (supportDiagonalHom S O K) := by
  intro n m h
  exact Raw.withTrivial_restricts O (Raw.diagonal_restricts_of_embedding S K (Fin.castLEEmb h))

/-- For any normalized spectral point on all sites, the log value of the
`q`-diagonal on `S` equals the value of the binary diagonal times `log₂ q`.
This applies to arbitrary positive integers, including nonsquares and nonpowers of two. -/
theorem supportDiagonal_log_price
    (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) K → _ → Prop))
    {q : ℕ} (hq : 0 < q) :
    Real.logb 2 (f.val (ofRaw (Raw.supportDiagonal S O K (Fin q))) : ℝ) =
      Real.logb 2 (f.val (ofRaw (Raw.supportDiagonal S O K (Fin 2))) : ℝ) * Real.logb 2 q := by
  let v := (normalizedSpectrum.toRingHom f).toMonoidHom.comp (supportDiagonalHom S O K)
  apply spectral_natCast_logb (A := ℕ) (v := v) _ q hq
  intro a b _ hab
  exact f.property.2.2.2.2 _ _ (supportDiagonalHom_mono S O K hab)

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TrivialSlotsAdd
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct sums with one-dimensional slots

On each unoccupied site the local addition map sends both scalar blocks
to the single scalar slot. The occupied sites retain their two blocks.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

open scoped BigOperators Classical
universe v u w z

variable {S : Type u} (O : Type z) {K : Type w} [Fintype S] [Fintype O] [CommSemiring K]

/-- Extension by scalar slots takes a direct sum on the occupied sites to a
restriction of the direct sum on all sites. -/
theorem withTrivial_add_restricts (X Y : Raw.{v} S K) :
    (withTrivial O (add X Y)).Restricts (add (withTrivial O X) (withTrivial O Y)) := by
  classical
  let : DecidableEq (S ⊕ O) := Classical.decEq _
  let M (i : S ⊕ O) : (withTrivial O (add X Y)).Leg i →
      (add (withTrivial O X) (withTrivial O Y)).Leg i → K := match i with
    | .inl _ => fun x a => if a = x then 1 else 0
    | .inr _ => fun _ _ => 1
  refine ⟨M, fun x => ?_⟩
  change sumCoeff X.coeff Y.coeff (fun s => x (.inl s)) =
    ∑ a, sumCoeff (withTrivial O X).coeff (withTrivial O Y).coeff a *
      ∏ i, M i (x i) (a i)
  simp only [sumCoeff, add_mul, Finset.sum_add_distrib]
  rw [sum_pushCoeff_mul, sum_pushCoeff_mul]
  have weight {B : S → Type v} (a b : ∀ i, B i) (q : K) :
      (@ite K (a = b) (Classical.propDecidable _) q 0) = q * ∏ i, (if a i = b i then (1 : K) else 0) := by
    simp [Fintype.prod_boole, ← funext_iff, mul_ite]
  congr 1
  · unfold pushCoeff
    refine Fintype.sum_equiv (withTrivialIndex O X).symm _ _ (fun a => ?_)
    simp only [withTrivial, withTrivialIndex, Fintype.prod_sum_type, M, Finset.prod_const_one,
      mul_one]
    exact weight (B := fun s => X.Leg s ⊕ Y.Leg s) (fun s => .inl (a s)) (fun s => x (.inl s)) (X.coeff a)
  · unfold pushCoeff
    refine Fintype.sum_equiv (withTrivialIndex O Y).symm _ _ (fun a => ?_)
    simp only [withTrivial, withTrivialIndex, Fintype.prod_sum_type, M, Finset.prod_const_one,
      mul_one]
    exact weight (B := fun s => X.Leg s ⊕ Y.Leg s) (fun s => .inr (a s)) (fun s => x (.inl s)) (Y.coeff a)

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SubsetPriceOrdinary
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary sums priced by the diagonal of their support

Adjoining trivial slots preserves tensor products. A direct sum formed only
on the occupied sites restricts from the ambient direct sum. The induced
multiplicative evaluation is therefore subadditive. The polynomially many
multinomial profiles in high powers turn this subadditivity into the sharp
logarithmic cost involving the binary diagonal on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators NNReal

namespace SiteTensor

universe v
variable {S O K : Type*} [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]

theorem withTrivialHom_mono : Monotone (withTrivialHom (S := S) (K := K) O) := by
  intro X Y
  exact Quotient.inductionOn₂ X Y (fun _ _ => Raw.withTrivial_restricts O)

theorem withTrivialHom_add_le (X Y : TensorClass.{v} S K) :
    withTrivialHom O (X + Y) ≤ withTrivialHom O X + withTrivialHom O Y :=
  Quotient.inductionOn₂ X Y (Raw.withTrivial_add_restricts O)

/-- The natural number in the smaller semiring becomes the corresponding
diagonal on the occupied sites in the ambient semiring. -/
theorem withTrivialHom_natCast (n : ℕ) :
    withTrivialHom O (n : TensorClass.{0} S K) = supportDiagonalHom S O K n := by
  rw [← ofRaw_diagonal_fin_eq_natCast S K n]
  rfl

section Field
variable {F : Type*} [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) F → _ → Prop))
variable {A : S → Type} [∀ s, Fintype (A s)]

/-- A zero price for the binary support diagonal forces the price of every
tensor on the support to vanish, since each tensor is bounded by a finite
diagonal. -/
theorem subset_log_price_eq_zero_of_diagonal
    (hδ : Real.logb 2 (φ.val (ofRaw (Raw.supportDiagonal S O F (Fin 2)))) = 0)
    (X : TensorClass.{0} S F) :
    Real.logb 2 (φ.val (withTrivialHom O X)) = 0 := by
  by_cases hx : X = 0
  · simp [hx, φ.property.1]
  obtain ⟨n, hn⟩ := exists_le_natCast X
  have hn' : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    exact hx (le_antisymm (by simpa [h0] using hn) (zero_le_tensor _))
  have hlow := φ.property.2.2.2.2 _ _ (withTrivialHom_mono (O := O) (one_le_of_ne_zero hx))
  simp only [map_one, φ.property.2.1] at hlow
  have hhi := φ.property.2.2.2.2 _ _ (withTrivialHom_mono (O := O) hn)
  rw [withTrivialHom_natCast] at hhi
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast zero_lt_one.trans_le hlow) (by exact_mod_cast hhi)
  have hd := supportDiagonal_log_price S O F φ hn'
  rw [hδ, zero_mul] at hd
  exact le_antisymm (hlog.trans_eq hd) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hlow))

end Field
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_StretchSupportedPrice
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prices in the presence of auxiliary sites

The point lives on the full ambient tensor semiring. Book tensors have scalar
coordinates at the auxiliary sites. Their ordinary-sum coefficient is the
price of the binary diagonal on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal

section

open SiteTensor

namespace SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (BookSite B C ⊕ O) K → _ → _))

/-- Coordinate evaluation of an ambient price on tensors supported on the book sites. -/
def ofSupportedSpectralPoint (c : ℝ) (hc : 0 ≤ c) : SitePriceEval K B C where
  value T := rawLogPrice φ c (Raw.withTrivial O (bookRaw T))
  mono h := rawLogPrice_mono φ hc (Raw.withTrivial_restricts O ((bookRaw_restricts_iff _ _).mpr h))

end SitePriceEval
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_StretchClassPrice
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self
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

theorem classPrice_scaled_log (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))
    (c : ℝ) (x : TensorClass.{v} I K) :
    classPrice (c • logPoint φ) x = c * Real.logb 2 (φ.val x : ℝ) := by
  by_cases hx : x = 0
  · simp [classPrice, hx, φ.property.1]
  · simp only [classPrice, hx, ↓reduceDIte]
    rfl

end SiteTensor

namespace SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
variable (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
variable (hg : IsSpectralPrice unit_le_nonzeroClass g)

/-- The supported coordinate evaluation for a spectral price on the nonzero
tensor classes, including the zero price of a collapsed placement. -/
def ofSupportedClassPrice : SitePriceEval K B C where
  value T := classPrice g (ofRaw (Raw.withTrivial O (bookRaw T)))
  mono := by
    intro U V X X' Y Y' _ _ _ _ _ _ T T' h
    rcases hg with rfl | ⟨φ, c, hc, rfl⟩
    · simp
    · simp only [classPrice_scaled_log]
      exact (ofSupportedSpectralPoint φ c hc.le).mono h

end SitePriceEval
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PermutationStretch_StretchDiagonals
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal price as a function of the label count

A label is copied to every occupied site. At the two families of private sites
we allow a family of label coordinates, with one coordinate on an occupied
site and none on an unoccupied site. This treats the full diagonal and both
private diagonals with the same product and restriction argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

namespace PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

def copies (B C H J W : Type) : Tensor K W (B → H → W) (C → J → W) :=
  fun w x y => if (∀ b h, x b h = w) ∧ (∀ c j, y c j = w) then 1 else 0

end PermutationStretch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_StretchPriceUpper
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Upper price bounds for the same tagged product word

In the first collapsed placement the tag and every controlled permutation are
at a single site. In the second, one grouped linear map supplies an entire
fiber of tags, so the ordinary-sum cost is controlled by the number of words
rather than the number of permutations.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section

open PermutationControl

variable {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]

/-- Monotonicity under a linear map on the single site obtained by grouping
`u` with all the sites of `C`. The other sites keep their original coordinates. -/
def SitePriceEval.MonoGroupedC (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X : B → Type} {Y Y' : C → Type}
    [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i))
    (A : ((U × (∀ i, Y i)) → K) →ₗ[K] ((V × (∀ i, Y' i)) → K)),
    p.value (fun v x y => A (fun t => T t.1 x t.2) (v, y)) ≤ p.value T

/-- Monotonicity under a linear map on the single site obtained by grouping
`u` with all the sites of `B`. -/
def SitePriceEval.MonoGroupedB (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X X' : B → Type} {Y : C → Type}
    [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i))
    (A : ((U × (∀ i, X i)) → K) →ₗ[K] ((V × (∀ i, X' i)) → K)),
    p.value (fun v x y => A (fun t => T t.1 t.2 y) (v, x)) ≤ p.value T

/-- Product additivity and the price of the diagonal on `u,C` give this bound
for a product with a finite common label. -/
def SitePriceEval.DiagonalControlBound (p : SitePriceEval K B C) (E : ℝ) : Prop :=
  ∀ {Tag U : Type} {X : B → Type} {Y : C → Type}
    [Fintype Tag] [Nonempty Tag] [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i)),
    p.value (diagonalControl (Tag := Tag) T) ≤ p.value T + E * Real.logb 2 (Fintype.card Tag)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_StretchOrdinary
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordinary-sum estimate for a diagonal times two private tensors

This combines the independent-diagonal restriction with the ordinary-sum expansion
and the two bounds on the same tagged word. Balanced-word covers yield the base-two
loss `((λ + 1)D + E) log₂ L` after division by the tensor-power length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section
open PermutationStretch PermutationControl

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

/-- Agreement on all nonzero tensors private to the common site and `B`. -/
def SitePriceEval.AgreesB (p q : SitePriceEval K B C) : Prop :=
  ∀ {U : Type} {X : B → Type} [Fintype U] [∀ b, Fintype (X b)] (T : U → (∀ b, X b) → K),
    T ≠ 0 → p.value (placeB C T) = q.value (placeB C T)

/-- Agreement on all nonzero tensors private to the common site and `C`. -/
def SitePriceEval.AgreesC (p q : SitePriceEval K B C) : Prop :=
  ∀ {U : Type} {Y : C → Type} [Fintype U] [∀ c, Fintype (Y c)] (T : U → (∀ c, Y c) → K),
    T ≠ 0 → p.value (placeC B T) = q.value (placeC B T)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_RawPriceTransport
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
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

/-- The transport inequality from the preliminaries, derived from local linear maps. -/
theorem rawLogPrice_transport (hc : 0 ≤ c) (T : Raw.{0} I K) (x y : I → J) :
    |rawLogPrice φ c (T.group x) - rawLogPrice φ c (T.group y)| ≤
      ∑ i, rawWireDistance φ c (x i) (y i) * Real.logb 2 (Fintype.card (T.Leg i)) := by
  by_cases hT : T.coeff = 0
  · have h (a : I → J) : (T.group a).coeff = 0 := funext fun y => congrFun hT _
    rw [rawLogPrice_zero φ c _ (h x), rawLogPrice_zero φ c _ (h y), sub_self, abs_zero]
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (rawLogPrice_nonneg φ hc _)
    rcases (Fintype.card (T.Leg i)).eq_zero_or_pos with hi | hi
    · simp [hi]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hi)
  · exact abs_price_sub_le_transport _ _ _ (rawWireDistance_symm φ c)
      (rawLogPrice_move_le φ c hc T hT) x y

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SitePriceEval_GroupedPriceLaws
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Price invariance under grouping and monotonicity of grouped operations

A linear map on grouped coordinates is an ordinary matrix at the common site
after grouping. This identifies the grouping-invariance statement of the
transport estimate with the grouped monotonicity used in permutation stretch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical

namespace SitePriceEval

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  (p : SitePriceEval K B C)

/-- The price is invariant under relocating every `C` coordinate to the common site. -/
def GroupingInvariantC : Prop :=
  ∀ {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)), p.value (groupRight T) = p.value T

/-- The corresponding invariance under relocation of the `B` coordinates. -/
def GroupingInvariantB : Prop :=
  ∀ {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)), p.value (groupLeft T) = p.value T

end SitePriceEval

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_WireCollapse
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Zero wire distances imply the two collapsed placement laws

The ambient site set contains the book and an arbitrary finite set of auxiliary
sites. The binary wires and all logarithmic prices are evaluated at that full
site set. Moving private legs uses the tensor transport inequalities and leaves
a scalar slot at every auxiliary site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Foundation SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- Every wire from the common site to a site of the right-hand family has zero price. -/
def WireCollapseC (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ) : Prop :=
  ∀ c : C, classPrice g (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group
    ![.inl (.inl ()), .inl (.inr (.inr c))])) = 0

/-- Every wire from the common site to a site of the left-hand family has zero price. -/
def WireCollapseB (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ) : Prop :=
  ∀ b : B, classPrice g (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group
    ![.inl (.inl ()), .inl (.inr (.inl b))])) = 0

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookPlacement
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Doubling three lists of placements in a spectral space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open PermutationStretch

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- The raw private tensor with all ambient sites present. -/
abbrev PrivateData.leftRaw (O C : Type) [Fintype O] [Fintype C] (p : PrivateData K B) :=
  Raw.withTrivial O (bookRaw (placeB C p.coeff))

/-- The raw private tensor with all ambient sites present, for the second side. -/
abbrev PrivateData.rightRaw (O B : Type) [Fintype O] [Fintype B] (q : PrivateData K C) :=
  Raw.withTrivial O (bookRaw (placeC B q.coeff))

/-- A binary diagonal on the joint grid with scalar slots at `O`. -/
abbrev jointRaw (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O] :=
  Raw.withTrivial O (bookRaw (diagAll (K := K) B C (Fin 2)))

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BorderRank
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometric border rank

We use equations of the affine Zariski closure in a fixed tensor format. Both
the polynomials and the rank decompositions tested by their equations are
taken over the algebraic closure of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

noncomputable section

variable {F X Y Z : Type*} [Field F]

theorem geometricBorderRankAtMost_of_rankAtMost {T : Tensor F X Y Z} {r : ℕ}
    (h : T.RankAtMost r) : GeometricBorderRankAtMost T r := by
  exact fun p hp => hp _ (h.map (algebraMap F (AlgebraicClosure F)))

variable [Fintype X] [Fintype Y]

theorem exists_geometricBorderRankAtMost (T : Tensor F X Y Z) :
    ∃ r, GeometricBorderRankAtMost T r :=
  ⟨_, geometricBorderRankAtMost_of_rankAtMost (rankAtMost_tensorRank T)⟩

/-- The least rank whose locus has the scalar-extended tensor in its Zariski closure. -/
def geometricBorderRank (T : Tensor F X Y Z) : ℕ := by
  classical
  exact Nat.find (exists_geometricBorderRankAtMost T)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_RankProfiles
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- The tensor counting all rank-summand words with the given three site histograms. -/
def rankProfileTensor (a : RankProfile r n X) (b : RankProfile r n Y) (c : RankProfile r n Z) :
    Tensor F (Fin n → X) (Fin n → Y) (Fin n → Z) :=
  fun x y z => ∑ s : Fin n → Fin r, Tensor.rankOne
    (rankProfileIndicator s a) (rankProfileIndicator s b) (rankProfileIndicator s c) x y z

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_WireProduct
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

/-- Matrix multiplication is the product of its three two-site diagonals,
up to local bijections of the coordinate bases. -/
theorem matrixTensor_eq_wireProduct (F : Type*) [Field F] (n12 n23 n31 : ℕ) :
    matrixTensor F n12 n23 n31 =
      Tensor.pullback (wireSite1Equiv n12 n31) (wireSite2Equiv n12 n23) (wireSite3Equiv n23 n31)
        (Tensor.product (Tensor.product (wire12 F n12) (wire23 F n23)) (wire31 F n31)) := by
  funext x y z
  simp only [matrixTensor, Tensor.matrixCoefficients, Tensor.pullback, Tensor.product,
    wire12, wire23, wire31, wireSite1Equiv, wireSite2Equiv, wireSite3Equiv,
    Equiv.coe_fn_mk]
  by_cases h12 : x.2 = y.1 <;> by_cases h23 : y.2 = z.1 <;>
    by_cases h31 : z.2 = x.1 <;> simp [h12, h23, h31]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookRank
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite rank theorem from a spectral book

The input to the reduction is price data on the *metric* book. It consists
of a monotone, intersecting-submodular diagonal price, the half-perimeter upper bound for each page triangle, and normalized tensor
evaluations pricing the three wires by their lengths. Constructing these
data over a field is the geometric part of the manuscript.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped NNReal

section

variable {F : Type*} [Field F]

/-- The conclusion of the paper's rectangular rank theorem over a fixed field. -/
def RectangularRankBound (F : Type*) [Field F] : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
    let T := matrixTensor F x y z
    let m := loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z)
    RadicalTest m (Real.logb 2 (asymptoticRank T)) ∧
      RadicalTest m (Real.logb 2 (geometricBorderRank T)) ∧
      RadicalTest m (Real.logb 2 (tensorRank T))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Book_BookPriceFlat
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The increment on the old page

Independence removes the opposite-page point from the difference of prices.
The flat law on the original chart and invariance of mean width under
translation and isometric embedding then give the required lifted increment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Book

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def horizontalLinearIsometry : E →ₗᵢ[ℝ] Lift E where
  toFun := horizontal
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    change (u + v, (0 : ℝ)) = (u + v, 0 + 0)
    simp
  map_smul' r u := by
    apply WithLp.ofLp_injective 2
    change (r • u, (0 : ℝ)) = (r • u, r • 0)
    simp
  norm_map' v := by simp [horizontal]

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FormalSubstitute
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.cost_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.valid_ofDivisionFree _root_.OAI.LinearAlgebra.SpectralBooks.RationalProgram.value_ofDivisionFree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Formal polynomial semantics of program substitution -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

variable {F I J : Type*} [Field F]

theorem registerPolynomial_substitute_all {r s : ℕ} (p : Program F I r)
    (q : Program F J s) (inputs : J → Fin r) :
    (∀ i, registerPolynomial (p.substitute q inputs).program
      ((p.substitute q inputs).oldOutput i) = registerPolynomial p i) ∧
    (∀ i, registerPolynomial (p.substitute q inputs).program
      ((p.substitute q inputs).output i) =
      bind₁ (fun j => registerPolynomial p (inputs j)) (registerPolynomial q i)) := by
  induction q with
  | nil => exact ⟨fun _ => rfl, fun i => i.elim0⟩
  | step q g ih =>
    obtain ⟨hold, hnew⟩ := ih
    constructor
    · intro i
      cases g <;> exact hold i
    · intro i
      cases g <;> refine Fin.cases ?_ (fun j => hnew j) i <;> simp [gatePolynomial]
      case constant => rfl
      case input j => exact hold (inputs j)
      case add j k => exact congrArg₂ (· + ·) (hnew j) (hnew k)
      case sub j k => exact congrArg₂ (· - ·) (hnew j) (hnew k)
      case mul j k => exact congrArg₂ (· * ·) (hnew j) (hnew k)

/-- Substitution into a program acts on its register polynomials by polynomial substitution. -/
theorem registerPolynomial_substitute {r s : ℕ} (p : Program F I r)
    (q : Program F J s) (inputs : J → Fin r) (j : Fin s) :
    registerPolynomial (p.substitute q inputs).program ((p.substitute q inputs).output j) =
      bind₁ (fun i => registerPolynomial p (inputs i)) (registerPolynomial q j) :=
  (registerPolynomial_substitute_all p q inputs).2 j

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FormalBlockFamily
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial output of recursive block program families -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
noncomputable section

variable {F I J O : Type*} [Field F]

/-- The formal polynomial at a designated output of a circuit family. -/
def familyPolynomial (p : Family F I O) (o : O) : MvPolynomial I F :=
  registerPolynomial p.program (p.output o)

/-- Composition of circuit families substitutes the inner output polynomials. -/
theorem familyPolynomial_compose (p : Family F I J) (q : Family F J O) (o : O) :
    familyPolynomial (p.compose q) o =
      bind₁ (familyPolynomial p) (familyPolynomial q o) :=
  registerPolynomial_substitute p.program q.program p.output (q.output o)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_HomogeneousCircuit
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

def componentGate {r D : ℕ} (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    Expression F (ComponentState σ r D) :=
  match g with
  | .constant c => .constant (if k.val = 0 then c else 0)
  | .input i => if k.val = 1 then .input (.inl i) else .constant 0
  | .add i j => .add (.input (.inr (i,k))) (.input (.inr (j,k)))
  | .sub i j => .sub (.input (.inr (i,k))) (.input (.inr (j,k)))
  | .mul i j => LinearExpression.sumFin (k.val+1) fun t =>
      .mul (.input (.inr (i, ⟨t.val, by omega⟩)))
        (.input (.inr (j, ⟨k.val-t.val, by omega⟩)))

def componentStep {r D : ℕ} (g : Gate F σ (Fin r)) :
    ComponentState σ (r+1) D → Expression F (ComponentState σ r D)
  | .inl i => .input (.inl i)
  | .inr (i,k) => Fin.cases (componentGate g k) (fun j => .input (.inr (j,k))) i

def statePolynomial {r D : ℕ} (p : Program F σ r) :
    ComponentState σ r D → MvPolynomial σ F
  | .inl i => X i
  | .inr (i,k) => homogeneousComponent k.val (registerPolynomial p i)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BorderCircuitProjection
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial projections in the degree-component border model

Taking a degree component before substituting variables and constants induces
a linear map on coefficient vectors. Homogenizing each exact circuit first
makes this map compatible with the quadratic gate bound, which then passes to
the Zariski closure over the algebraic closure of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {F σ τ : Type*} [Field F]

def projectionCoordinates (D d : ℕ) [Fintype (DegreeMonomial σ D)]
    (z : σ → MvPolynomial τ F) (t : DegreeMonomial τ d) : MvPolynomial (DegreeMonomial σ D) F :=
  ∑ m : DegreeMonomial σ D, X m * C ((aeval z (monomial m.val (1 : F))).coeff t.val)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BorderCircuitShapes
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar parameters of a circuit shape

Erase the scalar labels of a division-free program. Restoring arbitrary labels gives a polynomial
map from a finite affine space to the space of degree-`d` coefficient vectors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {σ A B : Type*}

/-- Assign a scalar to an unlabelled gate when it is a scalar input. -/
def labelGate (a : A) {ρ : Type*} : Gate Unit σ ρ → Gate A σ ρ
  | .constant _ => .constant a
  | .input i => .input i
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

/-- The scalar label of a register is used precisely when the register is a scalar input. -/
def labelProgram : {r : ℕ} → Program Unit σ r → (Fin r → A) → Program A σ r
  | 0, .nil, _ => .nil
  | _ + 1, .step p g, a => (labelProgram p (fun i ↦ a i.succ)).step (labelGate (a 0) g)

/-- Polynomial map on the scalar labels of the registers of this shape. Coordinates corresponding
to variable inputs and arithmetic gates do not affect the map. -/
def circuitShapeCoordinates (K : Type*) [Field K] {s : ℕ} (d : ℕ) (q : CircuitShape σ s)
    (i : DegreeMonomial σ d) : MvPolynomial (Fin q.registers) K :=
  degreeCoefficientVector d (registerPolynomial (labelProgram q.program X) q.output) i

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FinitePlacementDiameter
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- The binary diagonal of an entire placement dominates the wire between
any two of its sites. -/
theorem rawWireDistance_le_group_diagonal [Field K] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    {c : ℝ} (hc : 0 ≤ c) (x : I → J) (i j : I) :
    rawWireDistance φ c (x i) (x j) ≤ rawLogPrice φ c ((Raw.diagonal I K (Fin 2)).group x) := by
  have hf : x ∘ ![i, j] = ![x i, x j] := by funext k; fin_cases k <;> rfl
  simpa only [rawWireDistance, hf] using
    rawLogPrice_mono φ hc (Raw.group_diagonal_restricts_of_comp x ![i, j] (Fin 2))

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_MarkedRelocation
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- Separating the marked leg preserves nonvanishing. -/
theorem marked_ne_zero [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I) (hT : T.coeff ≠ 0) :
    (marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).coeff ≠ 0 := by
  let : Nonempty I := ⟨i⟩
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let q := placeMark (Subtype.val : {j // j ≠ i} → I) i
  apply (U.group_ne_zero_iff q).mp
  intro hz
  exact hT ((ofRaw_eq_zero_iff T).mp ((ofRaw_eq_iff.mpr (marked_group_equivalent T i)).symm.trans
    ((ofRaw_eq_zero_iff _).mpr hz)))

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_MovingTensor
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed movable indices in an exterior splitting tree

Each mark occupies one tensor index. Every other index has a fixed placement.
Splitting one marked index creates a new copy of that mark and two fixed
exterior indices. The other marks keep their original coordinate dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

namespace MovingTensor

variable {r : ℕ} {q : Fin r → ℕ} {J : Type} {K : Type*}

variable (s : MovingTensor J K q)

/-- Make a new state from either exterior factorization. The first new index is
the replacement mark and the column and row remain at fixed sites `a` and `b`. -/
def child (i : Fin r) (H : Type) [Fintype H] (a b : J)
    (S : (∀ k, s.backgroundLeg i k) → Fin (q i) → H → H → K) : MovingTensor J K q where
  I := {k // k ≠ s.mark i} ⊕ Fin 3
  finiteI := inferInstance
  T := split (s.backgroundLeg i) (Fin (q i)) H S
  mark := s.childMark i
  slot := s.childSlot i a b
  slot_mark j := by
    by_cases h : j = i
    · subst j
      simp [childMark, childSlot]
    · simp [childMark, childSlot, h, s.slot_mark]
  eq_mark k j hk := by
    rcases k with k | k
    · change s.slot k.val = .inl j at hk
      have heq := s.eq_mark k.val j hk
      have hji : j ≠ i := fun h ↦ k.property (heq.trans (congrArg s.mark h))
      simp only [childMark, dite_eq_right hji, Sum.inl.injEq]
      exact Subtype.ext heq
    · fin_cases k <;> simp [childSlot] at hk
      subst j
      simp [childMark]
  markEquiv j := by
    by_cases h : j = i
    · subst j
      simp only [childMark]
      exact Equiv.refl _
    · simp only [childMark, dite_eq_right h]
      exact s.markEquiv j

end MovingTensor
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_MovingNode
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The normalized log price at an exterior splitting node

The node carries the accumulated price of the exterior wires. This common
amount is subtracted at the interior and at every endpoint of the cube.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {r : ℕ} {J : Type} {K : Type*} {q : Fin r → ℕ}

/-- Corrected value of an actual moving tensor at a placement. -/
def movingNodePrice [Fintype J] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (scale : ℝ)
    (x : MovingNode J K q) (p : Fin r → J) : ℝ :=
  rawLogPrice φ scale (x.1.val.grouped p) - x.2

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_MovingTensorStep
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One actual tensor step of the many-index relocation tree

At a chosen interior placement, one of the two exterior children retains the
parent price up to the ordinary sum loss. At every endpoint placement the same
child obeys both its unchanged-endpoint bound and its opposite-endpoint bound.
Subtracting the middle exterior wire cost implements the clipping of the table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical
open Function Real

namespace SiteTensor.Relocation

open Exterior

variable {r : ℕ} {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

abbrev value {q : Fin r → ℕ} (scale : ℝ) (s : MovingTensor J K q) (p : Fin r → J) :=
  rawLogPrice φ scale (s.grouped p)

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SubsetNormalizedPoint
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The spectral point on a noncollapsed subset of sites

For an ambient spectral point, extending tensors on the occupied sites by
scalar slots gives a multiplicative evaluation. The reciprocal power of its
binary diagonal exponent is a normalized spectral point on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open Real
open scoped NNReal
noncomputable section

variable {S O K : Type*} [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) K → _ → Prop))

/-- The binary diagonal price on the occupied sites in units of the ambient price. -/
def subsetDiagonalExponent : ℝ := logb 2 (φ.val (ofRaw (Raw.supportDiagonal S O K (Fin 2))))

/-- Normalizing an ambient point on the sites `S` gives a spectral point
on the tensor semiring of `S`. -/
def normalizedSubsetPoint (hp : 0 < subsetDiagonalExponent φ) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S K → _ → Prop) := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (withTrivialHom (S := S) O)
  have hm : Monotone v := fun _ _ h => φ.2.2.2.2.2 _ _ (withTrivialHom_mono h)
  have hn {a b : ℕ} (_ : 0 < a) (h : a ≤ b) : v (a : TensorClass.{0} S K) ≤ v b := by
    apply hm
    rw [← ofRaw_diagonal_fin_eq_natCast S K a, ← ofRaw_diagonal_fin_eq_natCast S K b]
    exact Raw.diagonal_restricts_of_embedding S K (Fin.castLEEmb h)
  have hdiag : logb 2 (v 2) = subsetDiagonalExponent φ := congrArg (fun z => logb 2 (φ.val z))
    (withTrivialHom_natCast (S := S) (O := O) (K := K) 2)
  let F : TensorClass.{0} S K →+* ℝ≥0 := normalizeSpectralHom v hp (fun n hn' => by
    rw [← hdiag]; exact spectral_natCast_eq_rpow v hn n hn')
    ((congrArg φ.val withTrivialHom_zero).trans φ.2.1)
    (fun x y => (φ.2.2.2.2.2 _ _ (withTrivialHom_add_le x y)).trans_eq (φ.2.2.2.1 _ _))
    (fun x y => hm (by simpa only [add_zero] using add_mono (le_refl x) (zero_le_tensor y)))
  exact ⟨F, map_zero F, map_one F, map_add F, map_mul F, fun _ _ h =>
    NNReal.rpow_le_rpow (hm h) (inv_nonneg.mpr hp.le)⟩

theorem normalizedSubsetPoint_apply (hp : 0 < subsetDiagonalExponent φ) (X : TensorClass.{0} S K) :
    (normalizedSubsetPoint φ hp).val X =
      φ.val (withTrivialHom O X) ^ (subsetDiagonalExponent φ)⁻¹ := rfl

/-- The ambient price pulled back to `S` is the price of the binary diagonal
on `S` times the logarithm of the normalized subset point. -/
theorem normalizedSubsetPoint_price (hp : 0 < subsetDiagonalExponent φ)
    (X : TensorClass.{0} S K) (c : ℝ) :
    c * logb 2 (φ.val (withTrivialHom O X)) =
      (c * subsetDiagonalExponent φ) * logb 2 ((normalizedSubsetPoint φ hp).val X) := by
  rw [normalizedSubsetPoint_apply, NNReal.coe_rpow]
  by_cases hz : φ.val (withTrivialHom O X) = 0
  · simp [hz, Real.zero_rpow (inv_ne_zero hp.ne')]
  have hpos : 0 < (φ.val (withTrivialHom O X) : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr hz)
  rw [Real.logb_rpow_eq_mul_logb_of_pos hpos]
  field_simp

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FinitePlacementNormalization
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Normalization of prices along finite placements

Append a scalar leg at each ambient site. The resulting placement is surjective,
so grouping pulls the ambient spectral point back to the enlarged set of sites.
Normalizing on the original sites expresses every placed price in terms of the
price of the placed binary diagonal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section

variable {I J : Type} {F : Type*} [Fintype I] [Fintype J] [Field F]

/-- Scalar legs appended before grouping contribute one basis choice at each site. -/
theorem Raw.group_withTrivial_equivalent (σ : I → J) (T : Raw.{0} I F) :
    ((T.withTrivial J).group (Sum.elim σ id)).Equivalent (T.group σ) := by
  let e (j : J) : (((T.withTrivial J).group (Sum.elim σ id)).Leg j) ≃ (T.group σ).Leg j :=
    { toFun := fun x i => x ⟨.inl i.val, i.property⟩
      invFun := fun y i => match i with
        | ⟨.inl k, h⟩ => y ⟨k, h⟩
        | ⟨.inr _, _⟩ => PUnit.unit
      left_inv := by
        intro x
        funext i
        rcases i with ⟨k | k, h⟩ <;> rfl
      right_inv := fun _ => rfl }
  exact Raw.reindex_equivalent e (fun _ => rfl)

variable [Nontrivial I] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J F → _ → Prop))

/-- Restricting the price to a finite placement gives a single normalized point
on the original sites, scaled by the price of the placed binary diagonal. -/
theorem rawLogPrice_group_placement (σ : I → J) (c : ℝ) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop),
      ∀ T : Raw.{0} I F, rawLogPrice φ c (T.group σ) =
        rawLogPrice φ c ((Raw.diagonal I F (Fin 2)).group σ) *
          Real.logb 2 (ψ.val (ofRaw T) : ℝ) := by
  let f : I ⊕ J → J := Sum.elim σ id
  have hf : Function.Surjective f := fun j => ⟨Sum.inr j, rfl⟩
  let χ := groupSpectralPoint f hf φ
  have eval (T : Raw.{0} I F) :
      χ.val (withTrivialHom J (ofRaw T)) = φ.val (ofRaw (T.group σ)) :=
    congrArg φ.val (ofRaw_eq_iff.mpr (Raw.group_withTrivial_equivalent σ T))
  have hd : c * subsetDiagonalExponent χ =
      rawLogPrice φ c ((Raw.diagonal I F (Fin 2)).group σ) :=
    congrArg (fun z : NNReal => c * Real.logb 2 (z : ℝ)) (eval (Raw.diagonal I F (Fin 2)))
  have hp : 0 ≤ subsetDiagonalExponent χ := by
    simpa only [rawLogPrice, one_mul, subsetDiagonalExponent] using
      rawLogPrice_nonneg χ (c := 1) (by norm_num) (Raw.supportDiagonal I J F (Fin 2))
  rcases hp.eq_or_lt with hz | hpos
  · obtain ⟨ψ, hψ⟩ := spectrum_nonempty I F
    refine ⟨⟨ψ, hψ⟩, fun T => ?_⟩
    rw [← hd, ← hz, mul_zero, zero_mul, rawLogPrice, ← eval]
    rw [subset_log_price_eq_zero_of_diagonal χ hz.symm, mul_zero]
  · refine ⟨normalizedSubsetPoint χ hpos, fun T => ?_⟩
    rw [← hd, rawLogPrice, ← eval]
    exact normalizedSubsetPoint_price χ hpos (ofRaw T) c

/-- The normalization formula for an embedded finite set of sites. -/
theorem rawLogPrice_group_embedding (e : I ↪ J) (c : ℝ) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop),
      ∀ T : Raw.{0} I F, rawLogPrice φ c (T.group e) =
        rawLogPrice φ c ((Raw.diagonal I F (Fin 2)).group e) *
          Real.logb 2 (ψ.val (ofRaw T) : ℝ) :=
  rawLogPrice_group_placement φ e c

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FinitePriceSpace
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A finite spectral price as a metric spectral space

The distance of two sites is the price of their binary wire. After quotienting
by distance zero, the metric space still realizes every original tensor price,
including placements with repeated sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section

open scoped NNReal
variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
  (c : ℝ) (hc : 0 ≤ c)

/-- On the finite set of sites the price of each placement is the price of
the tensor obtained by grouping its indices. -/
def finitePlacementPrices : letI := wirePseudoMetric φ c hc; SpectralPlacementPrices K J := by
  letI := wirePseudoMetric φ c hc
  refine {
    price := fun T x => rawLogPrice φ c (T.group x)
    zero_tensor := fun T h x => rawLogPrice_zero φ c _ (by
      exact funext fun y => congrFun h _)
    collapsed := fun T s => rawLogPrice_const φ c hc T s
    group := fun T σ x => ?_
    wire := fun x => ?_
    transport := fun T x y => ?_
    dist_le_diagonal := fun x i j => rawWireDistance_le_group_diagonal φ hc x i j
    normalized := fun e => ?_
  }
  · unfold rawLogPrice
    rw [ofRaw_eq_iff.mpr (Raw.group_group_equivalent T σ x)]
  · show rawLogPrice φ c ((Raw.diagonal (Fin 2) K (Fin 2)).group x) =
      rawLogPrice φ c ((Raw.diagonal (Fin 2) K (Fin 2)).group ![x 0, x 1])
    have h : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    rw [h]
  · rw [Real.dist_eq]
    exact rawLogPrice_transport φ c hc T x y
  · obtain ⟨ψ, hψ⟩ := rawLogPrice_group_embedding φ e c
    exact ⟨ψ, fun T _ => hψ T⟩

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GeodesicExtensionTower
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

namespace PriceEmbedding

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
  {R : SpectralPlacementPrices K Z}

/-- Identity price embedding. -/
def refl (P : SpectralPlacementPrices K X) : PriceEmbedding P P :=
  ⟨id, isometry_id, fun _ _ ↦ rfl⟩

/-- Successive price-preserving embeddings. -/
def trans (f : PriceEmbedding P Q) (g : PriceEmbedding Q R) : PriceEmbedding P R :=
  ⟨g.map ∘ f.map, g.isometry.comp f.isometry, fun T p ↦
    (g.price T (f.map ∘ p)).trans (f.price T p)⟩

end PriceEmbedding

attribute [instance] FinitePriceSpace.metric FinitePriceSpace.finite

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ContractionPrice
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Old tensor prices after contracting a new party

A covector on the extra party contracts an enlarged tensor to the old sites.
Taking the supremum of the old prices over all covectors gives a monotone
cost on restriction classes, including for covectors on grouped wire copies.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical
noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

namespace Raw

omit [Nonempty I] in
/-- A restriction on the enlarged site set pulls the new covector back by the
transpose of the new site's local map. The old sites keep their local maps. -/
theorem contractNew_restricts {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y)
    (ξ : X.Leg none → K) : ∃ η : Y.Leg none → K, (X.contractNew ξ).Restricts (Y.contractNew η) := by
  classical
  let : DecidableEq (Option I) := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨M, hm⟩ := h
  let η (b : Y.Leg none) := ∑ c, ξ c * M none c b
  refine ⟨η, fun i ↦ M (some i), ?_⟩
  intro (x : ∀ i, X.Leg (some i))
  change (∑ c, ξ c * X.coeff (Equiv.piOptionEquivProd.symm (c,x))) =
    ∑ a, (∑ b, η b * Y.coeff (Equiv.piOptionEquivProd.symm (b,a))) * _
  have he (c : X.Leg none) (x : ∀ i, X.Leg (some i)) :
      X.coeff (Equiv.piOptionEquivProd.symm (c,x)) =
        ∑ b, ∑ a, Y.coeff (Equiv.piOptionEquivProd.symm (b,a)) *
          (M none c b * ∏ i, M (some i) (x i) (a i)) := by
    rw [hm, ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β := Y.Leg))
    intro y
    rw [Equiv.symm_apply_apply, Fintype.prod_option]
    rfl
  simp_rw [he]
  simp only [η, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  dsimp [Equiv.piOptionEquivProd]
  ring

end Raw

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- The old log price of the most expensive contraction, as a supremum. -/
def contractionPrice (T : Raw.{v} (Option I) K) : ℝ :=
  ⨆ ξ : T.Leg none → K, rawLogPrice φ 1 (T.contractNew ξ)

theorem contraction_bdd (T : Raw.{v} (Option I) K) :
    BddAbove (Set.range fun ξ : T.Leg none → K ↦ rawLogPrice φ 1 (T.contractNew ξ)) := by
  classical
  let d := Fintype.card (∀ i, T.Leg (some i))
  refine ⟨rawLogPrice φ 1 (Raw.diagonal I K (ULift.{v} (Fin d))), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact rawLogPrice_mono φ zero_le_one ((T.contractNew ξ).restricts_diagonal I)

theorem le_contractionPrice (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) :
    rawLogPrice φ 1 (T.contractNew ξ) ≤ contractionPrice φ T := le_ciSup (contraction_bdd φ T) ξ

theorem contractionPrice_mono {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y) :
    contractionPrice φ X ≤ contractionPrice φ Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := Raw.contractNew_restricts h ξ
  exact (rawLogPrice_mono φ zero_le_one hη).trans (le_contractionPrice φ Y η)

/-- The contraction estimate is independent of the tensor representative. -/
def classContractionPrice (X : TensorClass.{v} (Option I) K) : ℝ :=
  Quotient.liftOn X (contractionPrice φ) fun _ _ h ↦
    le_antisymm (contractionPrice_mono φ h.1) (contractionPrice_mono φ h.2)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_ExtensionStar
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A pair of wires meeting at one new party

A covector at the new party has one entry for each pair of endpoint labels.
Contracting the two wires reads that entry at the two old endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace SiteTensor.Raw

variable {I : Type*} (K : Type*) [Field K]

/-- The new party holds both labels, and each old endpoint holds its own label. -/
def newStar (a b : I) (A B : Type) [Fintype A] [Fintype B] : Raw.{0} (Option I) K where
  Leg := Option.rec (A × B) (fun i ↦ (i = a → A) × (i = b → B))
  finiteLeg := Option.rec (inferInstanceAs (Fintype (A × B))) (fun i ↦
    Fintype.ofFinite ((i = a → A) × (i = b → B)))
  coeff x := (if (x none).1 = (x (some a)).1 rfl then 1 else 0) *
    (if (x none).2 = (x (some b)).2 rfl then 1 else 0)

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_ExtensionPlacement
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Old placements after adjoining a site

Grouping along the inclusion of the old sites contributes an empty product of
coordinate bases at the new site. This scalar factor realizes the old tensor
embedding, including when several slots occupy the same old site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
variable {A I : Type} {K : Type*} [Fintype A] [Fintype I] [CommSemiring K]

def groupSomeLegEquiv (T : Raw.{v} I K) (j : Option I) :
    (T.group some).Leg j ≃ T.embedOld.Leg j := by
  cases j with
  | none =>
    exact ⟨fun _ => PUnit.unit, fun _ t => (nomatch t.property),
      fun _ => funext fun t => (nomatch t.property), fun _ => rfl⟩
  | some i =>
    exact ⟨fun x => x ⟨i, rfl⟩,
      fun x t => (Option.some.inj t.property).symm ▸ x,
      fun x => by
        funext ⟨k, hk⟩
        cases Option.some.inj hk
        rfl,
      fun _ => rfl⟩

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DiagonalContraction
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contraction prices of repeated tensors

In a block direct sum, a covector is a pair of independent covectors on its
summands. Thus the supremum of the ordinary spectral values is additive.
Taking logarithms gives the exact price increase for a positive number of
copies of a nonzero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

def contractedValue (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) : ℝ :=
  φ.val (ofRaw (T.contractNew ξ))

def rawContractionValue (T : Raw.{v} (Option I) K) : ℝ :=
  ⨆ ξ, contractedValue φ T ξ

theorem rawContractionValue_bdd (T : Raw.{v} (Option I) K) :
    BddAbove (Set.range (contractedValue φ T)) := by
  let d := Fintype.card (∀ i, T.Leg (some i))
  refine ⟨(φ.val (ofRaw (Raw.diagonal I K (ULift.{v} (Fin d)))) : ℝ), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact_mod_cast φ.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr ((T.contractNew ξ).restricts_diagonal I))

theorem le_rawContractionValue (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) :
    contractedValue φ T ξ ≤ rawContractionValue φ T :=
  le_ciSup (rawContractionValue_bdd φ T) ξ

theorem rawContractionValue_mono {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y) :
    rawContractionValue φ X ≤ rawContractionValue φ Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := Raw.contractNew_restricts h ξ
  apply le_trans _ (le_rawContractionValue φ Y η)
  exact_mod_cast φ.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr hη)

/-- The supremum of the ordinary values of all contractions at the extra site. -/
def classContractionValue (X : TensorClass.{v} (Option I) K) : ℝ :=
  Quotient.liftOn X (rawContractionValue φ) fun _ _ h ↦
    le_antisymm (rawContractionValue_mono φ h.1) (rawContractionValue_mono φ h.2)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IntervalWireBounds
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing old factors and full diagonals from the interpolation bound

An embedded old tensor adds its old price exactly. Each full binary diagonal
adds one to the contraction price. Thus the upper bound and sharpness need
only be proved on the two wire factors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

theorem fullBinary_nonzero : (2 : TensorClass.{v} (Option I) K) ≠ 0 := by
  obtain ⟨v, hv⟩ := spectrum_nonempty.{v} (Option I) K
  let f := normalizedSpectrum.toRingHom ⟨v, hv⟩
  intro h
  have hf := congrArg f h
  rw [map_ofNat, map_zero] at hf
  norm_num at hf

/-- In logarithmic product notation, the full binary diagonal has one unit of
price for every normalized spectral point on the enlarged site set. -/
def intervalFullBinary : NonzeroProduct.{v} (Option I) K :=
  Additive.ofMul ⟨2, fullBinary_nonzero⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SpectralMetricLimit
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_empty _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral structure on the pointed ultralimit of varying spectral spaces

Using the coordinate representatives with unit scale in the spectral blowup
construction puts spectral prices on the separated metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor

variable {K : Type*} [Field K] {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

def rep {U : Ultrafilter ℕ} (x : Space (U := U) (X := X) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

theorem point_rep {U : Ultrafilter ℕ} (x : Space (U := U) (X := X) (o := o)) :
    point (rep x) = x := (SeparationQuotient.surjective_mk x).choose_spec

/-- All tensor prices on the actual separated ultralimit of the varying
pointed spaces `(X n, o n)`. -/
def metricLimit (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n)) :
    SpectralPlacementPrices K (Space (U := U) (X := X) (o := o)) :=
  blowupFamily P U (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun n x ↦ (rep x).val n)
    (point (⟨o, 0, by simp⟩ : Bounded U X o))
    (fun x y ↦ by simpa only [div_one, point_rep] using tendsto_point_dist (rep x) (rep y))

/-- The ultralimit prices simultaneously agree with the limits on every
bounded representative of every finite placed tensor. -/
theorem metricLimit_price_tendsto (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n))
    {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → Bounded U X o) :
    Tendsto (fun n ↦ (P n).price T (fun i ↦ (p i).val n)) (U : Filter ℕ)
      (𝓝 ((metricLimit U P).price T (point ∘ p))) := by
  change Tendsto _ _ (𝓝 (limUnder (U : Filter ℕ)
    (fun n ↦ (P n).price T (fun i ↦ (rep (point (p i))).val n) / 1)))
  simp only [div_one]
  exact tendsto_metricLimitPrice _ _ (fun n ↦ (P n).collapsed T) (fun n ↦ (P n).transport T) p

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_MidpointTower_GeodesicExtensionUnion
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_empty _root_.OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.diagonal_singleton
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

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor

variable {K : Type*} [Field K] (T : MidpointTower K)

def push {n m : ℕ} (h : n ≤ m) (x : (T.stage n).carrier) : (T.stage m).carrier :=
  Nat.leRecOn (C := fun i ↦ (T.stage i).carrier) h (fun {i} ↦ (T.step i).map) x

theorem push_trans {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (x : (T.stage n).carrier) :
    T.push (h.trans h') x = T.push h' (T.push h x) :=
  Nat.leRecOn_trans (C := fun i ↦ (T.stage i).carrier) h h' x

def pushEmbedding {n m : ℕ} (h : n ≤ m) :
    PriceEmbedding (T.stage n).prices (T.stage m).prices where
  map := T.push h
  isometry := by
    induction m, h using Nat.le_induction with
    | base =>
      apply Isometry.of_dist_eq
      intro x y
      simp only [push, Nat.leRecOn_self]
    | succ m h ih =>
      apply Isometry.of_dist_eq
      intro x y
      simpa only [push, Nat.leRecOn_succ h, (T.step m).isometry.dist_eq] using ih.dist_eq x y
  price := by
    intro I _ R p
    induction m, h using Nat.le_induction with
    | base => simp [push, Function.comp_def, Nat.leRecOn_self]
    | succ m h ih =>
      rw [← ih, ← (T.step m).price R (T.push h ∘ p)]
      simp only [push, Function.comp_def, Nat.leRecOn_succ h]

variable (o : (T.stage 0).carrier)

abbrev basepoint (n : ℕ) := T.push (Nat.zero_le n) o

def sectionAt (n : ℕ) (x : (T.stage n).carrier) :
    Bounded tailU (fun i ↦ (T.stage i).carrier) (T.basepoint o) where
  val k := if h : n ≤ k then T.push h x else T.basepoint o k
  bound := by
    refine ⟨dist (T.basepoint o n) x, fun k ↦ ?_⟩
    split_ifs with h
    · change dist (T.push (Nat.zero_le k) o) _ ≤ _
      rw [T.push_trans (Nat.zero_le n) h]
      exact ((T.pushEmbedding h).isometry.dist_eq _ _).le
    · simp [dist_nonneg]

abbrev ambient := Space (U := tailU) (X := fun i ↦ (T.stage i).carrier) (o := T.basepoint o)

abbrev prices : SpectralPlacementPrices K (T.ambient o) :=
  SpectralPlacementPrices.metricLimit tailU (fun n ↦ (T.stage n).prices)

def embed (n : ℕ) : PriceEmbedding (T.stage n).prices (T.prices o) where
  map x := point (T.sectionAt o n x)
  isometry := by
    apply Isometry.of_dist_eq
    intro x y
    apply tendsto_nhds_unique (tendsto_point_dist (T.sectionAt o n x) (T.sectionAt o n y))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop n)] with k hk
    simpa only [sectionAt, dite_eq_left hk, pushEmbedding] using ((T.pushEmbedding hk).isometry.dist_eq x y).symm
  price := by
    intro I _ R p
    apply tendsto_nhds_unique (SpectralPlacementPrices.metricLimit_price_tendsto tailU
      (fun k ↦ (T.stage k).prices) R (T.sectionAt o n ∘ p))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop n)] with k hk
    exact (by simpa only [Function.comp_def, sectionAt, dite_eq_left hk, pushEmbedding] using
      ((T.pushEmbedding hk).price R p).symm)

end MidpointTower

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FacetCube
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate cubes and their upper facets

At a relative interior point of a facet, each tangent line stays in that facet
for all sufficiently small positive and negative parameters.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology InnerProductSpace

section

variable {ι : Type*} [Fintype ι]

/-- The upper facet of the unit cube perpendicular to the indicated axis. -/
def upperUnitCubeFacet (i : ι) : Set (EuclideanSpace ℝ ι) :=
  {x | x ∈ coordinateCube ι 1 ∧ x i = 1}

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FlatHullEmbedding
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Isometric realization of the hull of a flat and an apex

Every point of the convex hull of the horizontal base and an apex lies on
an apex-to-base segment. The Euclidean pairwise distance formula on these
segments determines an isometric realization of the entire hull.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]

theorem flatApexHull_base_mem (a : E) (H : ℝ) (v : E) :
    WithLp.toLp 2 (v, (0 : ℝ)) ∈ flatApexHull a H :=
  subset_convexHull _ _ (mem_insert_of_mem _ ⟨v, rfl⟩)

theorem flatApexHull_apex_mem (a : E) (H : ℝ) :
    WithLp.toLp 2 (a, H) ∈ flatApexHull a H :=
  subset_convexHull _ _ (mem_insert _ _)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SpectralDiagonal
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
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

theorem diagonal_pair (x y : X) : P.diagonal {x, y} = dist x y := by
  have h := P.price_binaryDiagonal_eq ![x, y]
  rw [P.wire] at h
  simpa [Finset.univ_fin2] using h.symm

/-- The binary diagonal pays at most one unit of price per unit displacement
of each index, including collisions at either endpoint. -/
theorem diagonal_transport {I : Type} [Fintype I] (p q : I → X) :
    dist (P.diagonal (Finset.univ.image p)) (P.diagonal (Finset.univ.image q)) ≤
      ∑ i, dist (p i) (q i) := by
  cases isEmpty_or_nonempty I with
  | inl => simp
  | inr =>
    rw [← P.price_binaryDiagonal_eq, ← P.price_binaryDiagonal_eq]
    have h := P.transport (Raw.diagonal I K (Fin 2)) p q
    simpa [Raw.diagonal, Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))] using h

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PricePlanePatch
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A spectral plane from a nonhorizontal tangent direction

The convex hull of a line and a positive-height apex contains the entire
open strip strictly between them. Blowing up at half the height gives
spectral prices on the whole Euclidean plane over the same field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology Set WithLp

/-- The hull of a horizontal flat and a positive-height apex contains
the entire strip of intermediate heights. -/
theorem mem_flatApexHull_of_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) {H : ℝ} (hH : 0 < H) (z : Book.Lift E) (hz : z.snd ∈ Ioo 0 H) :
    z ∈ flatApexHull a H := by
  let t := z.snd / H
  have ht₀ : 0 ≤ t := div_nonneg hz.1.le hH.le
  have ht₁ : t < 1 := (div_lt_one hH).2 hz.2
  let v := (1-t)⁻¹ • (z.fst - t • a)
  have hm := (convex_convexHull ℝ _)
    (flatApexHull_base_mem a H v) (flatApexHull_apex_mem a H)
    (sub_nonneg.mpr ht₁.le) ht₀ (sub_add_cancel 1 t)
  have he : (1-t) • toLp 2 (v, (0 : ℝ)) + t • toLp 2 (a, H) = z := by
    apply ofLp_injective
    apply Prod.ext
    · change (1-t) • ((1-t)⁻¹ • (z.fst - t • a)) + t • a = z.fst
      rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr ht₁).ne', one_smul, sub_add_cancel]
    · change (1-t) * 0 + (z.snd / H) * H = z.snd
      simp [hH.ne']
  rwa [he] at hm

/-- Prices on a neighborhood of a point of a Euclidean space induce prices
on the entire space by integer magnification about that point. -/
def SpectralPlacementPrices.ofNeighborhood {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field K] {U : Set E} {o : E} (hU : U ∈ 𝓝 o) (P : SpectralPlacementPrices K U) :
    SpectralPlacementPrices K E := by
  classical
  let φ (x : E) : U := if h : x ∈ U then ⟨x,h⟩ else ⟨o, mem_of_mem_nhds hU⟩
  have hφ : ∀ x ∈ U, ∀ y ∈ U, dist (φ x) (φ y) = dist x y := by
    intro x hx y hy
    simp only [φ, dite_eq_left hx, dite_eq_left hy, Subtype.dist_eq]
  let ω := Ultrafilter.of (atTop : Filter ℕ)
  let s (n : ℕ) : ℝ := 1 / (n+1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s] <;> positivity
  exact (Book.blowupSpectralPrices ω hs (φ o) P).pullback (Book.tangentFlat ω hs hφ hU)
    (Book.isometry_tangentFlat ω hs hφ hU (Ultrafilter.of_le _)
      tendsto_one_div_add_atTop_nhds_zero_nat)

/-- A nonhorizontal apex over a spectral line yields the same field's
spectral prices on the full two-dimensional Euclidean space. -/
def SpectralPlacementPrices.planeOfFlatApexHull {K : Type*} [Field K] {a H : ℝ} (hH : 0 < H)
    (P : SpectralPlacementPrices K (flatApexHull a H)) :
    SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)) := by
  let c : Book.Lift ℝ := toLp 2 (a, H/2)
  have hc : c.snd ∈ Ioo (0 : ℝ) H := ⟨by change 0 < H/2; linarith, by change H/2 < H; linarith⟩
  have hn : flatApexHull a H ∈ 𝓝 c :=
    mem_of_superset ((show Continuous (fun x : Book.Lift ℝ ↦ x.snd) from WithLp.continuous_snd ..).continuousAt (Ioo_mem_nhds hc.1 hc.2))
      (fun z hz ↦ mem_flatApexHull_of_height a hH z hz)
  let f (x : EuclideanSpace ℝ (Fin 2)) : Book.Lift ℝ := toLp 2 (x 0, x 1)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [WithLp.prod_dist_eq_of_L2, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    rfl
  exact (P.ofNeighborhood hn).pullback f hf

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_FermionFactor
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)

def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_EnergyStates
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- All the states of energy at most the real threshold `H`. -/
def fermionStates (H : ℝ) : Finset (Finset ℕ) := Fermion.states ⌊2 * H⌋

/-- The cumulative state count `D(H)` of the crossing construction. -/
def fermionCount (H : ℝ) : ℕ := (fermionStates H).card

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ShiftedCrossing_ShortenTensor
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four-terminal tensor and its two opposite cuts -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace ShiftedCrossing

open SiteTensor

variable {K : Type*} [Field K] {dX dY r : ℕ}

local instance (priority := 4000) instDecidableEq_solutions_r0d512c_2 {α : Type*} : DecidableEq α := Classical.decEq α
def cut (b : Bool) : Site → Fin 2 := Sum.elim id (partner b)

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_PascalInverse
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. Equal-energy blocks of the Pascal matrix are identity matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Matrix Finset

noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ShiftedCrossing_ShortenLimits
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing to normalized rates in the shifted crossing

The two cuts can use different channels. Only upper bounds on their normalized
logarithms are needed. The additive price of the ordinary sum disappears after
division by the size parameter.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ShiftedCrossing

open Filter Real
open scoped Topology

/-- The two wire dimensions converge at their prescribed logarithmic rates, while
the channel dimensions obey the shifted square-root bounds. -/
def AsymptoticFactorizations (K : Type*) [Field K] : Prop :=
  ∀ t u δ : ℝ, 0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    ∃ (dx dy rp rm : ℕ → ℕ) (bp bm : ℕ → ℝ),
      (∀ᶠ n in atTop, 0 < dx n ∧ 0 < dy n ∧ Nonempty (Factorization K (dx n) (dy n) (rp n) (rm n))) ∧
      Tendsto (fun n => logb 2 (dx n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n => logb 2 (dy n) / n) atTop (𝓝 u) ∧
      (∀ᶠ n in atTop, logb 2 (rp n) / n ≤ bp n ∧ logb 2 (rm n) / n ≤ bm n) ∧
      Tendsto bp atTop (𝓝 (√(t ^ 2 + u ^ 2 + δ))) ∧
      Tendsto bm atTop (𝓝 (√(t ^ 2 + u ^ 2 - δ)))

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FiniteMetricModel
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite metric configurations for spectral norm rigidity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The finite-configuration form of the manuscript's norm rigidity criterion.
Translations into the sector let us use scale one here. -/
def SectorNormRigidity (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    FiniteMetricModel X E → Nonempty (InnerProductSpace ℝ E)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Sector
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

/-- Choose a metric segment in the geodesic space. -/
noncomputable def sectorSegment (g : IsGeodesic X) (a b : X) : ℝ → X := (g a b).choose

/-- The manuscript's sector map. At the origin the parameter `0/0` is zero. -/
noncomputable def sectorMap (g : IsGeodesic X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  sectorSegment g (a (p.1+p.2)) (b (p.1+p.2)) (p.2/(p.1+p.2))

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ShiftedCrossing_ShortenWires
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The price of the two original opposite wires -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace ShiftedCrossing

open SiteTensor

variable {K E : Type*} [Field K] [MetricSpace E]

abbrev wireX (K : Type*) [Field K] (q : ℕ) : Raw Site K :=
  (Raw.diagonal (Fin 2) K (Fin q)).group Sum.inl

abbrev wireY (K : Type*) [Field K] (q : ℕ) : Raw Site K :=
  (Raw.diagonal (Fin 2) K (Fin q)).group Sum.inr

def pairLegEquiv (dX dY : ℕ) : ∀ i : Site,
    Leg dX dY i ≃ ((wireX K dX).mul (wireY K dY)).Leg i
  | .inl j =>
    { toFun := fun x => (fun _ => x, fun h => nomatch h.property)
      invFun := fun w => w.1 ⟨j,rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · funext ⟨i,hi⟩
          cases Sum.inl.inj hi
          rfl
        · funext h
          exact nomatch h.property }
  | .inr j =>
    { toFun := fun x => ((fun h => nomatch h.property), fun _ => x)
      invFun := fun w => w.2 ⟨j,rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · funext h
          exact nomatch h.property
        · funext ⟨i,hi⟩
          cases Sum.inr.inj hi
          rfl }

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ShiftedCrossing_ShortenFinite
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

def terminals (x y : E) : Site → E := Sum.elim (ends x) (ends y)

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_Nodes
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

namespace WireNode

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J] {Q : ℕ}

def cost (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (N : WireNode K J Q) (p v : J) : ℝ :=
  rawLogPrice φ c ((marked N.A (Fin Q) N.T).group
    (placeMark (Function.update N.site N.other v) p)) - N.offset

end WireNode
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_NodeChild
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reindexing an exterior child as a new two-mark node -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation
namespace WireNode

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J] {Q : ℕ}

/-- Treat the exterior row and column of a split array as new background
coordinates, fixing their sites. The fresh mark replaces the old one. -/
def child {H : Type} [Fintype H] (N : WireNode K J Q)
    (S : (∀ i, N.A i) → Fin Q → H → H → K)
    (hS : (split N.A (Fin Q) H S).coeff ≠ 0) (a b : J) (loss : ℝ) :
    WireNode K J Q := by
  let W := split N.A (Fin Q) H S
  let m : N.I ⊕ Fin 3 := .inr 0
  let σ := placeSplit N.site a a b
  let A' := fun i : {i : N.I ⊕ Fin 3 // i ≠ m} => W.Leg i.1
  let S' := markCoeff W m
  refine { I := {i : N.I ⊕ Fin 3 // i ≠ m}, A := A', other := ⟨.inl N.other, by simp [m]⟩,
           site := σ ∘ Subtype.val, T := S', nonzero := ?_, offset := N.offset + loss }
  exact marked_ne_zero W m hS

end WireNode
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_WireRoot
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The identity wire at the root of the relocation tree

Mark one end of a binary wire of width `n`, leaving the other end as the
only background index. Its value at arbitrary placements of the two ends
is exactly `n` times their wire distance.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation.WireNode

variable {K : Type*} [Field K] {J : Type}

/-- Initial node of width `n`, before any exterior splitting. -/
def root (base : J) (n : ℕ) : WireNode K J (2^n) := by
  let W := Raw.diagonal (Fin 2) K (Fin (2^n))
  let i : Fin 2 := 0
  refine ⟨{j : Fin 2 // j ≠ i}, fun j => W.Leg j.1,
    ⟨1, by decide⟩, fun _ => base, markCoeff W i, ?_, 0⟩
  intro hz
  have hW : ofRaw W = 0 := (ofRaw_eq_iff.mpr (marked_group_equivalent W i)).symm.trans
    ((ofRaw_eq_zero_iff _).mpr (funext fun x => congrFun hz (fun k => x ((placeMark Subtype.val i) k) ⟨k, rfl⟩)))
  let label : Fin (2^n) := ⟨0, pow_pos (by decide) _⟩
  have h := congrFun ((ofRaw_eq_zero_iff W).mp hW) (fun _ => label)
  change (Raw.diagonal (Fin 2) K (Fin (2^n))).coeff (fun _ => label) = 0 at h
  simp [Raw.diagonal_coeff_at i] at h

end SiteTensor.Relocation.WireNode

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickFields
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Normal-ordered fields and single contractions

The creator and annihilator parts of each field take values in an associative
algebra. Commuting an annihilator through a normal product produces one term
for each removed field, with a sign determined by its position.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open scoped BigOperators

variable {α k E : Type*} [CommRing k] [Ring E] [Algebra k E]

def contractions (C A : α → E) (κ : α → α → k) (x : α) (r : List α) : E :=
  ∑ j : Fin r.length, ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickApproximation
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators

def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPruneAlgebra
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

variable {K : Type*} [CommSemiring K] {q i j k l p : ℕ}

def linEval (M : LinTable K q i) (v : Fin i → K) (o : Fin q) : K :=
  ∑ a, M o a * v a

def triEval (B : TriTable K q i j) (v : Fin i → K) (w : Fin j → K) (o : Fin q) : K :=
  ∑ a, ∑ b, B o a b * v a * w b

def linComp (M : LinTable K q i) (N : LinTable K i j) : LinTable K q j :=
  fun o a ↦ ∑ c, M o c * N c a

def linId (q : ℕ) : LinTable K q q :=
  fun o a ↦ if a = o then 1 else 0

def triLeftScalar (B : TriTable K q i j) (v : Fin i → K) : LinTable K q j :=
  fun o b ↦ ∑ a, B o a b * v a

def triRightScalar (B : TriTable K q i j) (w : Fin j → K) : LinTable K q i :=
  fun o a ↦ ∑ b, B o a b * w b

def triPrecomp (B : TriTable K q i j) (M : LinTable K i k) (N : LinTable K j l) :
    TriTable K q k l :=
  fun o a b ↦ ∑ c, ∑ d, B o c d * M c a * N d b

def triPostcomp (M : LinTable K p q) (B : TriTable K q i j) : TriTable K p i j :=
  fun o a b ↦ ∑ t, M o t * B t a b

@[simp] theorem linEval_id (v : Fin q → K) : linEval (linId q) v = v := by
  funext o
  simp [linEval, linId, ite_mul]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPrune
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

namespace OrderedTensorTree

def eval (x : ∀ v, Fin (d v)) : {q : ℕ} → OrderedTensorTree K d q → Fin q → K
  | _, .scalar v => v
  | _, .stub v M => linEval M (boundaryValue x v)
  | _, .unary M t => linEval M (t.eval x)
  | _, .branch B t u => triEval B (t.eval x) (u.eval x)

/-- A common dimension cap on all edge and stub indices. -/
def Bounded (m : ℕ) : {q : ℕ} → OrderedTensorTree K d q → Prop
  | q, .scalar _ => q ≤ m
  | q, .stub v _ => q ≤ m ∧ d v ≤ m
  | q, .unary _ t => q ≤ m ∧ t.Bounded m
  | q, .branch _ t u => q ≤ m ∧ t.Bounded m ∧ u.Bounded m

end OrderedTensorTree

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

/-- Intermediate normalization with one unapplied matrix at the root. -/
inductive Pruned (K : Type*) {V : Type*} (d : V → ℕ) (q : ℕ) : Type _
  | scalar (v : Fin q → K) : Pruned K d q
  | tree {i} (M : LinTable K q i) (t : TrivalentTree K d i) : Pruned K d q

namespace Pruned

def labels {q : ℕ} : Pruned K d q → List V
  | .scalar _ => []
  | .tree _ t => t.labels

def eval {q : ℕ} (x : ∀ v, Fin (d v)) : Pruned K d q → Fin q → K
  | .scalar v => v
  | .tree M t => linEval M (t.eval x)

def Bounded {q : ℕ} (m : ℕ) : Pruned K d q → Prop
  | .scalar _ => True
  | .tree _ t => t.Bounded m

def post {q i : ℕ} (M : LinTable K q i) : Pruned K d i → Pruned K d q
  | .scalar v => .scalar (linEval M v)
  | .tree A t => .tree (linComp M A) t

def fuse {q i j : ℕ} (B : TriTable K q i j) : Pruned K d i → Pruned K d j → Pruned K d q
  | .scalar v, .scalar w => .scalar (triEval B v w)
  | .scalar v, .tree A u => .tree (linComp (triLeftScalar B v) A) u
  | .tree A t, .scalar w => .tree (linComp (triRightScalar B w) A) t
  | .tree A t, .tree D u => .tree (linId q) (.branch (triPrecomp B A D) t u)

end Pruned

namespace OrderedTensorTree

def prune : {q : ℕ} → OrderedTensorTree K d q → Pruned K d q
  | _, .scalar v => .scalar v
  | _, .stub v M => .tree M (.port v)
  | _, .unary M t => Pruned.post M (prune t)
  | _, .branch B t u => Pruned.fuse B (prune t) (prune u)

end OrderedTensorTree
end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchEntries
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

namespace OrderedTensorTree

/-- The number of contraction levels bounds the number of successive
coefficient-table operations on any path in the pruning algorithm. -/
def height : {q : ℕ} → OrderedTensorTree K d q → ℕ
  | _, .scalar _ | _, .stub _ _ => 0
  | _, .unary _ t => t.height + 1
  | _, .branch _ t u => max t.height u.height + 1

end OrderedTensorTree

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPruneCost
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- A common formula-weight bound on every local coefficient of an unpruned tree. -/
def OrderedTensorTree.FormulaBound (C : ℕ) :
    {q : ℕ} → OrderedTensorTree (MvPolynomial I F) d q → Prop
  | _, .scalar v => ∀ o, HasFormula C (v o)
  | _, .stub _ M => ∀ o a, HasFormula C (M o a)
  | _, .unary M t => (∀ o a, HasFormula C (M o a)) ∧ t.FormulaBound C
  | _, .branch B t u => (∀ o a b, HasFormula C (B o a b)) ∧ t.FormulaBound C ∧ u.FormulaBound C

/-- A common formula-weight bound on the coefficient tables of the output tree. -/
def TrivalentTree.FormulaBound {q : ℕ} (C : ℕ) (t : TrivalentTree (MvPolynomial I F) d q) :=
  ∀ e : t.Entry, HasFormula C (t.entry e)

def Pruned.FormulaBound {q : ℕ} (C : ℕ) : Pruned (MvPolynomial I F) d q → Prop
  | .scalar v => ∀ o, HasFormula C (v o)
  | .tree M t => (∀ o a, HasFormula C (M o a)) ∧ t.FormulaBound C

end
end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchTreeTables
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchTree
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

namespace CornerTable

def value {A : Type*} (U : CornerTable K d A) (x : ∀ v, Fin (d v)) : A → K :=
  match U with
  | .scalar f => f
  | .stub v f => fun a ↦ f a (x v)

@[simp] theorem sideTree_eval {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) (x : ∀ v, Fin (d v)) (k) :
    (U.sideTree e).eval x k = e (statePair A B k).1 (statePair A B k).2 *
      U.value x (statePair A B k).1 := by
  cases U with
  | scalar => rfl
  | stub v f => simp [sideTree, OrderedTensorTree.eval, value, linEval, boundaryValue, mul_ite]

end CornerTable

namespace Triangulation

variable {l h : ℕ}

/-- The ordered tensor tree computes the triangulation's two-endpoint message. -/
def orderedTree {l h : ℕ} (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) :
    OrderedTensorTree K d (Fintype.card (S l × S h)) :=
  match T with
  | .side i => (U i).sideTree (E i (i+1))
  | .split (lo := i) (mid := m) (hi := j) _ _ L R =>
    .branch (pairingTable (S m) (E i j)) (L.orderedTree S U E) (R.orderedTree S U E)

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchTreeRoot
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closing and pruning a planar patch at its distinguished boundary stub

The root sums both endpoint states of the triangulation. Its boundary tensor
acts on the final state and exposes the distinguished stub as the free output.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch.Triangulation

open scoped BigOperators

variable {K V : Type*} [CommSemiring K] {d : V → ℕ} {lo hi q : ℕ}
    (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S hi → K)

/-- Contract the endpoints of the root edge with the distinguished output. -/
def rootedTree : OrderedTensorTree K d q :=
  .unary (fun c k ↦ A c (statePair (S lo) (S hi) k).2) (T.orderedTree S U E)

end PlanarPatch.Triangulation

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchRootCost
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arithmetic input cost and height of a rooted triangulation

A boundary side multiplies one scalar edge check by one corner entry. A triangle
uses that scalar check whenever its three endpoint pairs agree, and zero otherwise.
The number of polygon sides bounds the height after adding the closing root.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PlanarPatch

variable {F I V : Type*} [Field F] {d : V → ℕ}

namespace CornerTable

/-- Each corner entry is given by an arithmetic formula of weight at most `C`. -/
def FormulaBound {A : Type*} (C : ℕ) : CornerTable (MvPolynomial I F) d A → Prop
  | .scalar f => ∀ a, HasFormula C (f a)
  | .stub _ f => ∀ a c, HasFormula C (f a c)

end CornerTable

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BoundedPatchReplacementMaps
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform straightening maps for a bounded patch

The field matrices in a straightening identity are chosen before the entries of the
patch are supplied. Transposing a matrix into a corner table preserves its physical
label. The entries after transposition are linear formulas in the original entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

section

open SiteTensor

namespace PlanarPatch

open MvPolynomial

namespace CornerTable

/-- Apply the transpose of a local restriction while retaining a corner's free leg. -/
def transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) : CornerTable R d B :=
  match U with
  | .scalar u => .scalar (fun b => ∑ a, M a b * u a)
  | .stub v u => .stub v (fun b r => ∑ a, M a b * u a r)

@[simp] theorem label_transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) : (U.transpose M).label = U.label := by
  cases U <;> rfl

@[simp] theorem value_transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) (x : ∀ v, Fin (d v)) (b : B) :
    (U.transpose M).value x b = ∑ a, M a b * U.value x a := by
  cases U <;> rfl

end CornerTable
end PlanarPatch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ProfileNetworkGrouping
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping contraction assignments by a fixed profile

The copies of each summand occupy one block. Within that block they appear in the order of
their positions in the word. This gives the same assignment type for all words of a fixed
profile while retaining the original position for each local table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace WordsOfContent

variable {A : Type*} [DecidableEq A] {j : ℕ} {π : A → ℕ}

/-- Reorder assignments within a word into a block for each summand. -/
def assignmentEquiv (w : WordsOfContent (Fin j) A π) (S : A → Type*) :
    ((i : Fin j) → S (w.1 i)) ≃ ((a : A) → Fin (π a) → S a) :=
  Equiv.piCongrFiberwise (f := w.1) fun a ↦
    (Equiv.piCongrRight fun i : {i : Fin j // w.1 i = a} ↦ Equiv.cast (congrArg S i.2)).trans
      (Equiv.arrowCongr (w.occurrence a).toEquiv.symm (Equiv.refl _))

end WordsOfContent

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CompanionPaidFromProfile
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Convert the original crossing's explicit selectors and shared wire strings to
the companion's paid identity at the original block width. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CompanionBridge

open scoped BigOperators Classical
open Crossing
noncomputable section
variable {D m A b : ℕ} {K : Type*} [Field K] {budget : ℝ}

def external (x : OAI.Computability.BorderVNP.Crossing.Ports (fun _ : Fin D × Bool => m)) :
    (v : AxisSite D) → AxisLeg m v
  | none => ()
  | some p => x p

def portValue (v : AxisSite D) :
    ((p : {p : Fin D × Bool // some p = v}) → BitString m) → AxisLeg m v :=
  match v with
  | none => fun _ => ()
  | some p => fun x => x ⟨p,rfl⟩

def net {n : ℕ} (w : Fin n → Wire (AxisSite D)) :
    OAI.Computability.BorderVNP.Crossing.Network D (Fin D × Bool) (fun _ => m) where
  Site := AxisSite D
  Edge := Fin n
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := (w e).left
  dst e := (w e).right
  width e := (w e).width
  attach := some
  position v := -axisPoint v
  in_ball v := by
    simpa only [norm_neg, Metric.mem_closedBall, dist_zero_right] using axisPoint_in_ball v

def tables {n : ℕ} (w : Fin n → Wire (AxisSite D)) (T : LocalTables (B:=AxisLeg m) w K) :
    (net (m:=m) w).Tables K :=
  fun v internal ports => T v (portValue v ports) (fun e t =>
    internal ⟨e,t.property.imp Eq.symm Eq.symm⟩ t.val)

end
end CompanionBridge

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ConeTranslate
attribute [-instance] _root_.OAI.HyperbolicObstruction.TangentRay.instPseudoMetricSpace _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Signed translations along an axis in a CAT(0) cone. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

variable {X : Type*} [MetricSpace X] (T : ConeData X) (h : CATZero X)

/-- Translate by a signed amount along the axis whose ends are `c` and `d`. -/
noncomputable def signedTranslate (c d : X) (t : ℝ) (x : X) : X :=
  if 0 ≤ t then T.translate h c t x else T.translate h d (-t) x

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_WireWidthClass
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factorization of a wire by its width

The coefficient is the indicator of equality of the two endpoint strings.
Separating the bits in every local coordinate realizes a width-`m` wire as
the `m`th tensor power of the one-bit wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical BigOperators
noncomputable section

namespace Crossing.Wire

open SiteTensor

variable {I : Type*}

def widthLegEquiv (e : Wire I) (m : ℕ) (i : I) :
    ({e with width := m} : Wire I).Leg i ≃ (Fin m → ({e with width := 1} : Wire I).Leg i) where
  toFun x j t := x ⟨j, t.2⟩
  invFun y t := y t.1 ⟨0, t.2⟩
  left_inv _ := rfl
  right_inv y := by
    funext j t
    exact congrArg (y j) (Subtype.ext (Subsingleton.elim _ _))

theorem binaryEnds_injective (e : Wire I) :
    Function.Injective (![e.left, e.right] : Fin 2 → I) := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [e.distinct, Ne.symm e.distinct]

def endpointFiberEquiv (e : Wire I) (i : I) :
    {j : Fin 2 // ![e.left, e.right] j = i} ≃ {_t : Fin 1 // i = e.left ∨ i = e.right} := by
  let f (j : {j : Fin 2 // ![e.left, e.right] j = i}) :
      {_t : Fin 1 // i = e.left ∨ i = e.right} := ⟨0, by
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b _
    exact Subtype.ext (binaryEnds_injective e (a.property.trans b.property.symm))
  · rintro ⟨t, ht⟩
    rcases ht with rfl | rfl
    · exact ⟨⟨0, rfl⟩, Subtype.ext (Subsingleton.elim _ _)⟩
    · exact ⟨⟨1, rfl⟩, Subtype.ext (Subsingleton.elim _ _)⟩

end Crossing.Wire

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CrossingWireClass
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

namespace Crossing

open SiteTensor

variable {D : ℕ}

def diameterLegEquiv (m : ℕ) (p : AxisSite D) :
    (∀ i : Fin D, (diameterWire i m).Leg p) ≃ AxisLeg m p :=
  match p with
  | none =>
    { toFun := fun _ => ()
      invFun := fun _ _ _ => false
      left_inv := fun _ => by funext i t; rcases t.2 with h | h <;> cases h
      right_inv := fun _ => rfl }
  | some (i, b) =>
    { toFun := fun x t => x i ⟨t, by cases b <;> simp [diameterWire]⟩
      invFun := fun u _ t => u t.1
      left_inv := fun x => by
        funext j t
        rcases t with ⟨v, ht⟩
        rcases ht with h | h <;> cases h <;> rfl
      right_inv := fun _ => rfl }

end Crossing
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_MaskDiagonalPrice
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- Exact base-two price of a common label on a nonempty support. -/
theorem maskDiagonal_log_price
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (S : Finset I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin q))) : ℝ) =
      Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin 2))) : ℝ) * Real.logb 2 q := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (maskDiagonalHom K S hS)
  apply spectral_natCast_logb (A := ℕ) (v := v) _ q hq
  intro a b _ hab
  exact φ.property.2.2.2.2 _ _ (maskDiagonalHom_mono S hS hab)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlacementDiagonal
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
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

namespace SpectralPlacementPrices

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

theorem diagonal_nonneg (P : SpectralPlacementPrices K X) (S : Finset X) : 0 ≤ P.diagonal S := by
  classical
  by_cases h : S.Nonempty
  · simp only [diagonal, h, ite_true, if_true]
    let i : Fin S.card := ⟨0, Finset.card_pos.mpr h⟩
    simpa only [dist_self] using P.dist_le_diagonal
      (fun j : Fin S.card ↦ (S.equivFin.symm j).val) i i
  · simp [diagonal, h]

/-- At an injective placement one point evaluates the prices of all of its
nonempty subsets. -/
theorem exists_point_diagonal_map (P : SpectralPlacementPrices K X) {I : Type}
    [Fintype I] [Nontrivial I] (x : I ↪ X) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop),
      ∃ c : ℝ, 0 ≤ c ∧ ∀ (S : Finset I), S.Nonempty →
        P.diagonal (S.map x) =
          c * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin 2))) : ℝ) := by
  classical
  obtain ⟨φ, hφ⟩ := P.normalized x
  let c := P.price (Raw.diagonal I K (Fin 2)) x
  have hc : 0 ≤ c := by
    let i := Classical.arbitrary I
    simpa only [dist_self] using P.dist_le_diagonal x i i
  refine ⟨φ, c, hc, ?_⟩
  intro S hS
  let σ : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hs (i : I) : i ∈ S ↔ ∃ j, σ j = i := by
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.property
  have hocc : Finset.univ.image (x ∘ σ) = S.map x := by
    ext y
    simp [σ, Function.comp_def]
  let _ : Nonempty S := hS.to_subtype
  have hd : (Raw.diagonal S K (Fin 2)).coeff ≠ 0 := by
    obtain ⟨s,hs'⟩ := hS
    intro hz
    have he (a : Fin 2) : ((fun _ : S ↦ (0 : Fin 2)) = fun _ ↦ a) ↔ a = 0 :=
      ⟨fun h ↦ (congrFun h ⟨s,hs'⟩).symm, by rintro rfl; rfl⟩
    have h : (Raw.diagonal S K (Fin 2)).coeff (fun _ ↦ (0 : Fin 2)) = 0 :=
      congrFun hz _
    simp [Raw.diagonal, he] at h
  rw [← hocc, ← P.price_binaryDiagonal_eq, P.group, hφ _ ((Raw.group_ne_zero_iff _ _).mpr hd),
    Raw.ofRaw_group_diagonal_eq_mask σ S hs]

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DiagonalMonotonicity
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Monotonicity under adjoining sites

To forget some recipients of a common label, locally forget the corresponding
basis indices. The restriction inequality at a point on the larger site set then
compares the two diagonal prices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

open SiteTensor

namespace SpectralPlacementPrices

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- The price of a binary diagonal is monotone in its finite set of recipients. -/
theorem diagonal_mono : Monotone P.diagonal := by
  intro S T hST
  by_cases he : S = ∅
  · subst S
    rw [P.diagonal_empty]
    exact P.diagonal_nonneg T
  have hS := Finset.nonempty_iff_ne_empty.mpr he
  have hT := hS.mono hST
  cases subsingleton_or_nontrivial T with
  | inl hs =>
    obtain ⟨s, hsS⟩ := hS
    have hTS : T ⊆ S := fun t ht ↦ by
      have hts : t = s := congrArg Subtype.val (Subsingleton.elim (⟨t, ht⟩ : T) ⟨s,hST hsS⟩)
      exact hts.symm ▸ hsS
    rw [Finset.Subset.antisymm hST hTS]
  | inr hnt =>
    let e : T ↪ X := Function.Embedding.subtype _
    let U : Finset T := Finset.univ.filter (fun i ↦ i.val ∈ S)
    have hU : U.Nonempty := by
      obtain ⟨x,hx⟩ := hS
      exact ⟨⟨x,hST hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    have hUS : U.map e = S := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hi).2
      · exact fun hx ↦ Finset.mem_map.mpr ⟨⟨x,hST hx⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hx⟩, rfl⟩
    have hUT : (Finset.univ : Finset T).map e = T := by ext; simp [e]
    obtain ⟨φ, c, hc, hm⟩ := P.exists_point_diagonal_map e
    have hle := rawLogPrice_mono φ hc
      (Raw.maskDiagonal_restricts_of_subset (K := K) (Finset.subset_univ U) (Fin 2))
    change c * Real.logb 2 _ ≤ c * Real.logb 2 _ at hle
    rw [← hm U hU, ← hm Finset.univ Finset.univ_nonempty, hUS, hUT] at hle
    exact hle

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DivisionModel
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Straight-line programs with division

A program computes rational functions in independent matrix entries. A division gate is
valid exactly when its divisor is a nonzero rational function. Thus formal correctness
is meaningful over both finite and infinite fields.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators

namespace RationalProgram

variable {F I R : Type*} {r : ℕ}

/-- Number of multiplications and divisions. -/
def productQuotientCount : {r : ℕ} → RationalProgram F I r → ℕ
  | _, .nil => 0
  | _, .step p (.mul _ _) => p.productQuotientCount + 1
  | _, .step p _ => p.productQuotientCount
  | _, .quot p _ _ => p.productQuotientCount + 1

end RationalProgram

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DivisionExponent
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The lower bound for circuits allowing division

For quotient gates, rank is controlled after extending scalars to the
algebraic closure. The finite rank bound there can therefore be used for
circuits defined over the original ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

/-- The arithmetic exponent with division gates. -/
def divisionOmega (F : Type*) [Field F] (w12 w23 w31 : ℝ) : ℝ :=
  sInf {τ : ℝ | DivisionAdmissibleExponent F w12 w23 w31 τ}

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SpanValue
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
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

theorem coeffValue_smul_le (c : K) (T : (∀ i, A i) → K) :
    coeffValue φ (c • T) ≤ coeffValue φ T :=
  φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (scalar_mul_restricts c T))

/-- The number of generators controls the spectral cost of any point in their span. -/
theorem coeffValue_span_le {J : Type*} [Fintype J] (U : J → (∀ i, A i) → K)
    {T : (∀ i, A i) → K} (hT : T ∈ Submodule.span K (Set.range U))
    {B : ℝ≥0} (hB : ∀ j, coeffValue φ (U j) ≤ B) :
    coeffValue φ T ≤ Fintype.card J * B := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hT
  calc
    _ ≤ ∑ j, coeffValue φ (c j • U j) := ordinary_sum_value_le φ _
    _ ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ ↦ (coeffValue_smul_le φ _ _).trans (hB j)
    _ = _ := by simp

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GeometricRestriction
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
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

/-- If a tensor belongs after scalar extension to the Zariski closure of the
sitewise linear restrictions of another tensor, its value at every spectral
point of the ground field is bounded by the value of the source. -/
theorem coeffValue_le_of_geometric_restriction
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) :
    coeffValue φ T ≤ coeffValue φ S := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card (Σ i, B i × A i))
  intro n _
  have hb (p : RestrictionProfile A B n) :
      coeffValue φ (profileRestriction n S p) ≤ coeffValue φ S ^ n := by
    rw [← coeffValue_groupedPower φ n S]
    exact φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (profileRestriction_restricts n S p))
  have ht := coeffValue_span_le φ (profileRestriction n S)
    (groupedPower_mem_span_of_geometric_restriction T S hTS n) hb
  simpa [RestrictionProfile, coeffValue_groupedPower] using ht

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridLabelSets
attribute [-instance] _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The occupied labels for the private and joint doubled-grid tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Every doubled grid in positive dimension has a private noncentral site. -/
instance noncentralGrid_nonempty [Nonempty ι] : Nonempty (NoncentralGrid ι n) := by
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hz : z ∈ coordinateCubeCorners ι 1 :=
    mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inr rfl)
  refine ⟨⟨⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩, ?_⟩⟩
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ ι ↦ x (Classical.arbitrary ι)) h
  norm_num [PiLp.smul_apply, z] at this

@[simp] theorem gridPlacement_center (page : Option Bool) :
    gridPlacement (n := n) (ι := ι) page gridCenter = 0 := rfl

@[simp] theorem gridPlacement_left (page : Option Bool) (b : NoncentralGrid ι n) :
    gridPlacement page (.inl (.inr (.inl b)) : DoubledGridSite ι n) =
      if page = none ∨ page = some false then (1 / 2 : ℝ) • (b.val : EuclideanSpace ℝ ι) else 0 := rfl

@[simp] theorem gridPlacement_right (page : Option Bool) (c : NoncentralGrid ι n) :
    gridPlacement page (.inl (.inr (.inr c)) : DoubledGridSite ι n) =
      if page = none ∨ page = some true then (1 / 2 : ℝ) • (c.val : EuclideanSpace ℝ ι) else 0 := rfl

@[simp] theorem gridPlacement_aux (page : Option Bool) (z : coordinateCubeCorners ι 1) :
    gridPlacement (n := n) page (.inr z) = if page = none then z.val else 0 := rfl

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridDiagonalFormat
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The diagonal classes on the two grids used in doubling -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

open SiteTensor SiteTensor.BookFactors PermutationStretch

variable (F : Type*) [Field F]

variable (ι : Type) [Fintype ι] (n : ℕ)

def leftIndex {B C O : Type} : Unit ⊕ B → BookSite B C ⊕ O
  | .inl u => .inl (.inl u)
  | .inr b => .inl (.inr (.inl b))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchRounds
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

variable [DecidableEq V]

variable (candidates : Finset V → Finset (Finset V))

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
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPartition
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

/-- A complete removal history. The index records the resulting family of patches. -/
inductive Peeling (tail head : E → V) (K : ℕ) (ε : ℝ) :
    Finset V → Finset (Finset V) → Prop
  | empty : Peeling tail head K ε ∅ ∅
  | cons {R P blocks} : Candidate tail head K ε R P → Peeling tail head K ε (R \ P) blocks →
      Peeling tail head K ε R (insert P blocks)

/-- All candidates on an induced vertex set. -/
noncomputable def candidatesOn (tail head : E → V) (K : ℕ) (ε : ℝ) (R : Finset V) :
    Finset (Finset V) := by
  classical
  exact R.powerset.filter (Candidate tail head K ε R)

@[simp] theorem mem_candidatesOn {tail head : E → V} {K : ℕ} {ε : ℝ} {R P : Finset V} :
    P ∈ candidatesOn tail head K ε R ↔ Candidate tail head K ε R P := by
  classical
  simp only [candidatesOn, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.2.1, h⟩⟩

/-- The union of all patch families selected by the deterministic round rule. -/
noncomputable def canonicalBlocks (key : V ↪ ℕ) (tail head : E → V) (K : ℕ) (ε : ℝ)
    (R : Finset V) (n : ℕ) : Finset (Finset V) :=
  ((patchRounds key (candidatesOn tail head K ε) R n).foldr (· ∪ ·) ∅)

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPortRotation
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Balanced separators for spherical port graphs

Turning around each vertex gives a permutation of the darts. Crossing an edge
and turning once gives the face permutation. This realizes a port graph as a
finite rotation system so that the planar separator theorem applies.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

open HyperbolicObstruction.PictureSwitch
open SpectralBooks.PlanarPatch

variable {V E : Type*} (G : PortGraph V E)

namespace Rotation

variable {G} (ρ : G.Rotation)

theorem vertexCycle_injective (hp : ∀ v, Nonempty (G.Port v)) :
    Function.Injective (ρ.vertexCycle hp) := by
  intro v w h
  have h' := (ρ.picture.vertexClass_eq_iff _ _).mp h
  rw [ρ.picture_vertex, ρ.sameCycle] at h'
  exact (Classical.choice (hp v)).property.symm.trans (h'.trans (Classical.choice (hp w)).property)

/-- Parallel edges retain their darts, and loops induce no simple adjacency. -/
noncomputable def graphHom (hp : ∀ v, Nonempty (G.Port v)) :
    underlying G.tail G.head →g ρ.picture.underlyingGraph where
  toFun := ρ.vertexCycle hp
  map_rel' := by
    rintro v w ⟨hne, e, he⟩
    refine ⟨(ρ.vertexCycle_injective hp).ne hne, ?_⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(e, false), (ρ.vertexCycle_port hp (e, false)).symm,
        (ρ.vertexCycle_port hp (e, true)).symm⟩
    · exact ⟨(e, true), (ρ.vertexCycle_port hp (e, true)).symm,
        (ρ.vertexCycle_port hp (e, false)).symm⟩

theorem ports_nonempty [Nontrivial V] (hc : (underlying G.tail G.head).Preconnected) (v : V) :
    Nonempty (G.Port v) := by
  obtain ⟨w, _, e, he⟩ := hc.exists_adj_of_nontrivial v
  rcases he with ⟨hh, _⟩ | ⟨_, hh⟩
  · exact ⟨(e, false), hh⟩
  · exact ⟨(e, true), hh⟩

end Rotation
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarTreeNames
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical rooted tree certificates for planar port graphs

This is the distance-and-naming step of the proof of the map-labels lemma.
The distance tests force the graph distance. The least port leading closer
to the root determines one parent edge, even in the presence of parallel edges.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*}

/-- Local descent provides a path to the root, and successive edge bounds
bound the recorded distance by the length of every such path. -/
theorem DistanceChecks.eq_dist {G : SimpleGraph V} {r : V} {d : V → ℕ} (h : DistanceChecks G r d) :
    d = fun v => G.dist v r := by
  have path_le {v w : V} (p : G.Walk v w) : d v ≤ p.length + d w := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have := h.step e
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have descend (v : V) : ∃ p : G.Walk v r, p.length ≤ d v := by
    induction v using (measure d).wf.induction with
    | h v ih =>
      by_cases he : v = r
      · subst v; exact ⟨.nil, Nat.zero_le _⟩
      obtain ⟨w, e, hw⟩ := h.descend v he
      obtain ⟨p, hp⟩ := ih _ hw
      exact ⟨p.cons e, by simpa only [SimpleGraph.Walk.length_cons] using (by omega : p.length + 1 ≤ d v)⟩
  funext v
  obtain ⟨p,hp⟩ := descend v
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact le_antisymm (by simpa [hq, (h.zero r).mpr rfl] using path_le q) ((G.dist_le p).trans hp)

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPortViews
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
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

variable {V E : Type*} (G : PortGraph V E)

universe u

namespace PortView

variable {A : Type u}

variable {G} (num : G.FourPortNumbering) (base : V → A)

/-- The genuine records, obtained by traversing the actual paired ports. -/
noncomputable def actual : (r : ℕ) → V → PortView A r
  | 0, v => base v
  | r + 1, v => (base v, fun i => (G.portStep num v i).map (fun a => (a.2, actual r a.1)))

/-- The vertex checks its own base data and its unused slots. Each departure
port checks the arrival at its partner and compares the suffix to the partner's
record truncated by one level. All comparisons involve just one vertex or wire. -/
def LocalTests : (r : ℕ) → (V → PortView A r) → Prop
  | 0, z => ∀ v, z v = base v
  | r + 1, z => ∀ v, (z v).1 = base v ∧ ∀ i, (z v).2 i =
      (G.portStep num v i).map (fun a => (a.2, truncate r (z a.1)))

/-- The vertex predicate reads just the root entry and slots not occupied by a port. -/
def VertexTest (v : V) : (r : ℕ) → PortView A r → Prop
  | 0, z => z = base v
  | _ + 1, z => z.1 = base v ∧ ∀ i, (¬∃ p : G.Port v, num v p = i) → z.2 i = none

/-- The endpoint predicate reads the two records on one wire, checking arrival
and the suffix in the direction of the chosen departure port. -/
def PortTest {v : V} (p : G.Port v) : (r : ℕ) → PortView A r → PortView A r → Prop
  | 0, _, _ => True
  | r + 1, z, w => z.2 (num v p) = some (num _ (G.pairedPort p), truncate r w)

/-- Both endpoint tests apply to a loop as well as to an ordinary wire. -/
def EdgeTest (e : E) (r : ℕ) (z w : PortView A r) : Prop :=
  PortTest num (v := G.tail e) ⟨(e, false), rfl⟩ r z w ∧
  PortTest num (v := G.head e) ⟨(e, true), rfl⟩ r w z

end PortView
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPortParents
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parent edges and child order from numbered ports

At each nonroot the least port leading closer to the root fixes the parent
edge. The port at its other end gives the child's place in the parent's
local order. Both ends retain their wire and orientation, including on
graphs with loops and parallel wires.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open scoped Classical

variable {V E : Type*} (G : PortGraph V E)

variable (portNum : (v : V) → G.Port v → ℕ)
  (hinj : ∀ v, Function.Injective (portNum v)) {r : V} {d : V → ℕ}
  (hd : DistanceChecks (underlying G.tail G.head) r d)

theorem canonicalParentPort_spec (v : V) (hv : v ≠ r) :
    IsParentPort G portNum d v (canonicalParentPort G portNum hinj hd v hv) :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose_spec.1

theorem canonicalParent_eq_otherEnd (v : V) (hv : v ≠ r) :
    canonicalParent G portNum hinj hd v =
      otherEnd G (canonicalParentPort G portNum hinj hd v hv) := by
  simp [canonicalParent, hv]

theorem canonicalParent_depth_lt (v : V) (hv : v ≠ r) :
    d (canonicalParent G portNum hinj hd v) < d v := by
  rw [canonicalParent_eq_otherEnd G portNum hinj hd v hv]
  exact (canonicalParentPort_spec G portNum hinj hd v hv).1

/-- A child's slot is numbered at its parent. The root has no sibling order
to participate in and is assigned zero. -/
noncomputable def canonicalSiblingSlot (v : V) : ℕ :=
  if hv : v ≠ r then
    portNum _ (reversePort G (canonicalParentPort G portNum hinj hd v hv))
  else 0

theorem canonicalSiblingSlot_eq (v : V) (hv : v ≠ r) :
    canonicalSiblingSlot G portNum hinj hd v =
      portNum _ (reversePort G (canonicalParentPort G portNum hinj hd v hv)) := by
  simp [canonicalSiblingSlot, hv]

include hinj in
theorem otherEnd_eq_of_number_eq {s t : V} (p : G.Port s) (q : G.Port t)
    (hst : s = t) (hn : portNum s p = portNum t q) : otherEnd G p = otherEnd G q := by
  subst t
  exact congrArg (otherEnd G) (hinj s hn)

/-- Distinct children of one parent occupy distinct positions in its port order. -/
theorem canonicalSiblingSlot_injective {v w : V} (hv : v ≠ r) (hw : w ≠ r)
    (hp : canonicalParent G portNum hinj hd v = canonicalParent G portNum hinj hd w)
    (hs : canonicalSiblingSlot G portNum hinj hd v = canonicalSiblingSlot G portNum hinj hd w) :
    v = w := by
  rw [canonicalParent_eq_otherEnd G portNum hinj hd v hv,
    canonicalParent_eq_otherEnd G portNum hinj hd w hw] at hp
  rw [canonicalSiblingSlot_eq G portNum hinj hd v hv,
    canonicalSiblingSlot_eq G portNum hinj hd w hw] at hs
  simpa only [otherEnd_reversePort] using
    otherEnd_eq_of_number_eq G portNum hinj
      (reversePort G (canonicalParentPort G portNum hinj hd v hv))
      (reversePort G (canonicalParentPort G portNum hinj hd w hw)) hp hs

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarNamingCertificates
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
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

variable {V E : Type*} (G : PortGraph V E) (r : V)

/-- Reachability in a rooted port graph gives connectivity of its underlying
simple graph. Loop steps in a walk can be discarded. -/
theorem underlying_connected_of_connectedFrom (h : G.ConnectedFrom r) :
    (underlying G.tail G.head).Connected := by
  apply (underlying G.tail G.head).connected_iff_exists_forall_reachable.mpr
  refine ⟨r, fun v => ?_⟩
  induction h v with
  | refl => exact .rfl
  | @tail x y hxy hstep ih =>
    by_cases he : x = y
    · simpa [← he] using ih
    obtain ⟨e, b, h₁, h₂⟩ := hstep
    apply ih.trans (SimpleGraph.Adj.reachable ?_)
    refine ⟨he, e, ?_⟩
    cases b with
    | false => exact Or.inl ⟨h₁, h₂⟩
    | true => exact Or.inr ⟨h₂, h₁⟩

variable [Fintype V] [DecidableEq V]
variable (portNum : (v : V) → G.Port v → ℕ) (hinj : ∀ v, Function.Injective (portNum v))

/-- Check the distance locally, choose the least closer port, then check both
the subtree sizes and one-based preorder names by their local equations. -/
structure TreeNameChecks (rec : TreeNameRecord V) : Prop where
  distances : DistanceChecks (underlying G.tail G.head) r rec.distance
  sizes : SubtreeTotals r (canonicalParent G portNum hinj distances) (fun _ => 1) rec.size
  names : PreorderNames r (canonicalParent G portNum hinj distances)
    (canonicalSiblingSlot G portNum hinj distances) rec.size rec.name

variable {G r portNum hinj} {rec : TreeNameRecord V} (h : TreeNameChecks G r portNum hinj rec)

include h in
theorem TreeNameChecks.size_root : rec.size r = Fintype.card V := root_subtreeSize_eq_card h.sizes

include h in
theorem TreeNameChecks.slot_injOn (v : V) :
    Set.InjOn (canonicalSiblingSlot G portNum hinj h.distances)
      ↑(treeChildren r (canonicalParent G portNum hinj h.distances) v) := by
  intro a ha b hb he
  obtain ⟨ha₁, ha₂⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hb₁, hb₂⟩ := (Finset.mem_filter.mp hb).2
  exact canonicalSiblingSlot_injective _ _ _ _ ha₁ hb₁ (ha₂.trans hb₂.symm) he

include h in
/-- The verified preorder name supplies an injective key for the patch ordering. -/
theorem TreeNameChecks.name_injective : Function.Injective rec.name :=
  preorderName_injective r _ _ _ _ h.slot_injOn h.sizes h.size_root h.names.1 h.names.2

include h in
/-- Exactly the integer names one through the vertex count occur. -/
theorem TreeNameChecks.image_names :
    Finset.univ.image rec.name = Finset.Ico 1 (1 + Fintype.card V) :=
  preorderName_image_eq r _ _ _ _ h.slot_injOn h.sizes h.size_root h.names.1 h.names.2

include h in
theorem TreeNameChecks.name_le_card (v : V) : rec.name v ≤ Fintype.card V := by
  have hv := Finset.mem_image_of_mem rec.name (Finset.mem_univ v)
  rw [h.image_names] at hv
  have := (Finset.mem_Ico.mp hv).2
  omega

include h in
theorem TreeNameChecks.distance_lt_card (hconn : G.ConnectedFrom r) (v : V) :
    rec.distance v < Fintype.card V := by
  obtain ⟨p, hp, heq⟩ :=
    (underlying_connected_of_connectedFrom G r hconn).exists_path_of_dist v r
  simpa only [h.distances.eq_dist, ← heq] using hp.length_lt

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPortEuler
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler's test on the port graph

For a connected rotation system with edges, its vertex cycles are the
graph vertices, and its darts give two representatives of each edge. The
count of certified face minima therefore gives the exact graph-level Euler
test. For the isolated vertex, the convention of one exterior face is used.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

namespace Rotation

open Equiv HyperbolicObstruction.PictureSwitch PlanarPatch

variable {G} (ρ : G.Rotation)

theorem nonempty_ports_of_connected [Nonempty E] (hc : (underlying G.tail G.head).Connected)
    (v : V) : Nonempty (G.Port v) := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨(Classical.choice ‹Nonempty E›, false), Subsingleton.elim _ _⟩
  | inr h => exact ports_nonempty hc.preconnected v

variable [DecidableEq E] [Fintype E]

omit [DecidableEq E] in
/-- All the darts of a connected graph with edges belong to a single
component of the picture. -/
theorem picture_component_card [Nonempty E] (hc : (underlying G.tail G.head).Connected) :
    Nat.card (Quotient ρ.picture.components) = 1 := by
  let hp := nonempty_ports_of_connected hc
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨Quotient.mk _ (Classical.choice ‹Nonempty E›, false)⟩⟩
  intro a b
  induction a,b using Quotient.inductionOn₂ with
  | h p q =>
    apply Quotient.sound
    apply (ρ.picture.underlying_reachable_iff p q).mp
    have h := (hc (G.vertex p.1 p.2) (G.vertex q.1 q.2)).map (ρ.graphHom hp)
    change ρ.picture.underlyingGraph.Reachable (ρ.vertexCycle hp (G.vertex p.1 p.2))
      (ρ.vertexCycle hp (G.vertex q.1 q.2)) at h
    simpa only [vertexCycle_port] using h

end Rotation
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPin_GridPinFaces
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sphericity of the rectangular grid

The numbered rotation gives a distinct face for each elementary square and one
further face touching a unary endpoint. These already reach the upper bound on
Euler characteristic for a connected rotation system.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace GridPin

open PortGraph Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {m n : ℕ}

abbrev face (m n : ℕ) := (rooted m n).num.rotation.picture.face

/-- The four outgoing darts of the unit square, starting at its top left and
going down the left side. -/
def boundary (i : Fin m) (j : Fin n) : Fin 4 → Edge (m+1) (n+1) × Bool :=
  ![dart (cell i.castSucc j.castSucc) 3, dart (cell i.succ j.castSucc) 2,
    dart (cell i.succ j.succ) 1, dart (cell i.castSucc j.succ) 0]

def outside (m n : ℕ) : Edge (m+1) (n+1) × Bool := (hor 0 0, false)

def rep (m n : ℕ) : Option (Fin m × Fin n) → Edge (m+1) (n+1) × Bool
  | none => outside m n
  | some (i,j) => boundary i j 0

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridTensorDoubling
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_aux _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_left _root_.OAI.LinearAlgebra.SpectralBooks.gridPlacement_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From the tensor evaluations in the doubling theorem to the finite grids

All three comparison prices come from the same Euclidean spectral space. The
resulting tensor evaluations, after isometric extension, give the input to the
metric and diagonal ultralimit constructions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
section
open SiteTensor

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]

/-- Place the binary diagonal on the specified labels, with scalar slots at all other labels. -/
def gridSupportDiagonal (F : Type*) [Field F] {n : ℕ} (S : Finset (DoubledGridSite ι n)) :
    Raw.{0} (DoubledGridSite ι n) F := (Raw.diagonal S F (Fin 2)).group Subtype.val

theorem gridSupportDiagonal_ne_zero {n : ℕ} {S : Finset (DoubledGridSite ι n)} (hS : S.Nonempty) :
    (gridSupportDiagonal F S).coeff ≠ 0 := by
  apply (Raw.group_ne_zero_iff ..).mpr
  intro he
  obtain ⟨i, hi⟩ := hS
  have h := congrFun he (fun _ ↦ (0 : Fin 2))
  rw [Raw.diagonal_coeff_at (⟨i, hi⟩ : S)] at h
  rw [ite_eq_left (fun _ ↦ rfl)] at h
  exact one_ne_zero (α := F) h

/-- A privately supported diagonal has scalar coordinate spaces outside the private grid. -/
theorem gridSupportDiagonal_private {n : ℕ} {S : Finset (DoubledGridSite ι n)} {k : Bool}
    (hs : S ⊆ gridLabels ι n k) (i : DoubledGridSite ι n) (hi : i ∉ gridLabels ι n k) :
    Subsingleton ((gridSupportDiagonal F S).Leg i) := by
  have : IsEmpty {j : S // (j : DoubledGridSite ι n) = i} :=
    ⟨fun j ↦ hi (j.property ▸ hs j.val.property)⟩
  exact inferInstanceAs (Subsingleton ({j : S // (j : DoubledGridSite ι n) = i} → Fin 2))

/-- The candidate upper price on tensors is the sum of the three original placed prices. -/
def sumGridTensorPrices (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    {n : ℕ} (T : Raw.{0} (DoubledGridSite ι n) F) : ℝ :=
  H.price T (gridPlacement none) + H.price T (gridPlacement (some false)) +
    H.price T (gridPlacement (some true))

/-- Tensor evaluations supplied by doubling at `λ = 1` and an extension preserving them.
The global inequality applies to all nonzero tensors. Private tensors, and the full
diagonal on the two grids with the auxiliary sites excluded, attain equality. -/
structure RealizedGridDoubling (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (Q : ∀ n, SpectralPlacementPrices F (X n)) where
  place : ∀ n, DoubledGridSite ι n → X n
  upper : ∀ n (T : Raw.{0} (DoubledGridSite ι n) F), T.coeff ≠ 0 →
    (Q n).price T (place n) ≤ sumGridTensorPrices H T
  private_eq : ∀ n k (T : Raw.{0} (DoubledGridSite ι n) F), T.coeff ≠ 0 →
    (∀ i ∉ gridLabels ι n k, Subsingleton (T.Leg i)) →
    (Q n).price T (place n) = sumGridTensorPrices H T
  joint_eq : ∀ n, let T := gridSupportDiagonal F (gridLabels ι n false ∪ gridLabels ι n true)
    (Q n).price T (place n) = sumGridTensorPrices H T

/-- The grouped diagonal has the price of the occupied set, including collisions. -/
theorem gridSupport_price {n : ℕ} {Y : Type*} [MetricSpace Y] [DecidableEq Y]
    (P : SpectralPlacementPrices F Y) (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty)
    (p : DoubledGridSite ι n → Y) : P.price (gridSupportDiagonal F S) p = P.diagonal (S.image p) := by
  let : Nonempty S := hS.to_subtype
  rw [gridSupportDiagonal, ← P.group, P.price_binaryDiagonal_eq]
  congr 1
  ext t
  simp

/-- The flat law computes the target on every grid-label diagonal, including colliding placements. -/
theorem sumGridTensorPrices_gridSupport {n : ℕ} (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty) :
    sumGridTensorPrices H (gridSupportDiagonal F S) = sumPlacedDiagonal S hS := by
  have h (p : Option Bool) : H.price (gridSupportDiagonal F S) (gridPlacement p) =
      meanWidth (S.image (gridPlacement p)) (hS.image _) :=
    by
      rw [gridSupport_price H S hS]
      exact hflat (S.image (gridPlacement p)) (hS.image (gridPlacement p))
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h none) (h (some false))) (h (some true))

namespace RealizedGridDoubling

variable {H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)} {Q : ∀ n, SpectralPlacementPrices F (X n)}

/-- After applying the Euclidean flat law, the realized tensor inequalities supply
all finite grid price hypotheses with the canonical binary diagonal of each space. -/
def gridPrices (G : RealizedGridDoubling H Q)
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (hm : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → (Q n).diagonal S ≤ (Q n).diagonal T)
    (hs : ∀ n, IntersectingSubmodular (Q n).diagonal) : DoubledGridPrices ι X where
  place := G.place
  diagonal n := (Q n).diagonal
  wire n := (Q n).diagonal_pair
  mono := hm
  submod := hs
  upper n S hS := by
    simpa only [gridSupport_price _ S hS, sumGridTensorPrices_gridSupport H hflat S hS] using
      G.upper n _ (gridSupportDiagonal_ne_zero hS)
  private_eq n k S hS hpriv := by
    simpa only [gridSupport_price _ S hS, sumGridTensorPrices_gridSupport H hflat S hS] using
      G.private_eq n k _ (gridSupportDiagonal_ne_zero hS) (gridSupportDiagonal_private hpriv)
  joint_eq n := by
    let S := gridLabels ι n false ∪ gridLabels ι n true
    have hS : S.Nonempty := (gridLabels_nonempty ι n false).mono Finset.subset_union_left
    exact (gridSupport_price (Q n) S hS _).symm.trans
      ((G.joint_eq n).trans (sumGridTensorPrices_gridSupport H hflat S hS))

end RealizedGridDoubling
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPriceSelection
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying tensor doubling to the three finite grids

The mean width of the original cube is positive. Its two private sides and its
joint diagonal have the same convex hull in the shared placement. This gives
the equality and positivity hypotheses for the tensor doubling theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
section
open SiteTensor SiteTensor.BookFactors

variable {F : Type*} [Field F] {ι : Type} [Fintype ι]

/-- The tensor prices selected on one mesh, before the CAT(0) extension. -/
structure SelectedGridPrice (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)) (n : ℕ) where
  price : NonzeroProduct.{0} (DoubledGridSite ι n) F →+ ℝ
  spectral : IsSpectralPrice unit_le_nonzeroClass price
  upper : ∀ T : Raw.{0} (DoubledGridSite ι n) F, classPrice price (ofRaw T) ≤ sumGridTensorPrices H T
  private_eq : ∀ k (T : Raw.{0} (DoubledGridSite ι n) F), T.coeff ≠ 0 →
    (∀ i ∉ gridLabels ι n k, Subsingleton (T.Leg i)) → classPrice price (ofRaw T) = sumGridTensorPrices H T
  joint_eq : let T := gridSupportDiagonal F (gridLabels ι n false ∪ gridLabels ι n true)
    classPrice price (ofRaw T) = sumGridTensorPrices H T

/-- Any price-preserving realization of the selected finite spectral prices gives the finite
configuration required for the CAT(0) and price ultralimits. -/
def realizedGridDoublingOfSelected {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)} (Q : ∀ n, SpectralPlacementPrices F (X n))
    (g : ∀ n, SelectedGridPrice H n) (p : ∀ n, DoubledGridSite ι n → X n)
    (hp : ∀ n (T : Raw.{0} (DoubledGridSite ι n) F), (Q n).price T (p n) = classPrice (g n).price (ofRaw T)) :
    RealizedGridDoubling H Q where
  place := p
  upper n T _ := (hp n T).le.trans ((g n).upper _)
  private_eq n k T ht hs := (hp n T).trans ((g n).private_eq k T ht hs)
  joint_eq n := (hp n _).trans (g n).joint_eq

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetGrid_IndependentSetGrid
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The bit-wire grid for a bipartite independent-set polynomial

Each crossing propagates both line bits and, at an edge, forbids the occupied
pair. Summing the network over every wire segment gives the weighted
independent-set enumerator over any commutative semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetGrid

open scoped BigOperators Classical

variable {m n : ℕ} {R : Type*} [CommSemiring R]

def fill (b : Bits m n) : Wires m n := (fun i _ => b.1 i, fun j _ => b.2 j)

def entrance (w : Wires m n) : Bits m n := (fun i => w.1 i 0, fun j => w.2 j 0)

end IndependentSetGrid

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridRecurrence
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

/-- The actual least (division-free) straight-line program cost of a polynomial. -/
def polynomialProgramCost (f : MvPolynomial I F) : ℕ :=
  Nat.find (show ∃ s, ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
      registerPolynomial p o = f ∧ p.cost = s from by
    obtain ⟨r,p,o,h⟩ := exists_registerPolynomial f
    exact ⟨p.cost,r,p,o,h,rfl⟩)

theorem exists_program_of_cost (f : MvPolynomial I F) :
    ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
      registerPolynomial p o = f ∧ p.cost = polynomialProgramCost f := by
  unfold polynomialProgramCost
  exact Nat.find_spec (p := fun s => ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
    registerPolynomial p o = f ∧ p.cost = s) _

theorem polynomialProgramCost_le {r : ℕ} (p : Program F I r) (o : Fin r) :
    polynomialProgramCost (registerPolynomial p o) ≤ p.cost :=
  Nat.find_min' (p := fun s => ∃ (r : ℕ) (q : Program F I r) (j : Fin r),
    registerPolynomial q j = registerPolynomial p o ∧ q.cost = s) _ ⟨_, p, o, rfl, rfl⟩

/-- Compute the table entries once and feed their registers into the circuit
for the smaller universal map polynomial. -/
theorem polynomialProgramCost_bind_le (p : Family F I J) (f : MvPolynomial J F) :
    polynomialProgramCost (bind₁ (familyPolynomial p) f) ≤ p.cost + polynomialProgramCost f := by
  obtain ⟨r, q, o, hq, hc⟩ := exists_program_of_cost f
  let Q : Family F J Unit := ⟨r, q, fun _ => o⟩
  have he := familyPolynomial_compose p Q ()
  change familyPolynomial (p.compose Q) () = bind₁ (familyPolynomial p) (registerPolynomial q o) at he
  rw [hq] at he
  rw [← he]
  exact (polynomialProgramCost_le (p.compose Q).program _).trans_eq
    ((Family.cost_compose p Q).trans (congrArg (p.cost + ·) hc))

/-- Concrete polynomial programs and exact formal map identities give the
one-round cost recurrence used in the independent-set contradiction. The
integer `C` is uniform over the vertex bound and the old table width. -/
def gridTableCompressionOfCircuits
    {Addr : ℕ → Type*} (Z : (n w : ℕ) → MvPolynomial (Addr w) F)
    (a C : ℕ)
    (base : ∀ w : ℕ, 0 < w → polynomialProgramCost (Z 1 w) ≤ 2^(C*(w+1)))
    (round : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
      w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧ ∃ p : Family F (Addr w) (Addr w'),
      p.cost ≤ 2^(C*(w + Nat.clog 2 (2*n))) ∧
      Z n w = bind₁ (familyPolynomial p) (Z (max 1 (n/a)) w')) :
    GridTableCompression a where
  cost n w := polynomialProgramCost (Z n w)
  pinConstant := C * max 1 (2 / Real.log 2)
  gateConstant := C * max 1 (2 / Real.log 2)
  widthConstant := C * max 1 (2 / Real.log 2)
  pin_nonneg := by positivity
  gate_nonneg := by positivity
  width_nonneg := by positivity
  finalCost w hw := by
    have h : 1 ≤ (2 / Real.log 2) * Real.log 2 := by
      rw [div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2)))]; norm_num
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hbit := le_trans h (mul_le_mul_of_nonneg_right (le_max_right 1 _) hl)
    have hb := (Nat.cast_le (α := ℝ)).mpr (base w hw)
    rw [Nat.cast_pow, ← Real.rpow_natCast] at hb
    push_cast at hb
    apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)) hbit
  step n w hn hw := by
    obtain ⟨w', hw', hsize, p, hcost, he⟩ := round n w hn hw
    let m := max 1 (n/a)
    let L := Real.log (2*n)
    let k : ℝ := max 1 (2 / Real.log 2)
    have hL : 0 ≤ L := Real.log_nonneg (by
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn.le
      linarith)
    have hbits : (Nat.clog 2 (2*n) : ℝ) ≤ k*L :=
      (clog_two_mul_le (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)
    refine ⟨w', hw', ?_, ?_⟩
    · have h := (Nat.cast_le (α := ℝ)).mpr hsize
      push_cast at h
      apply h.trans
      rw [mul_assoc]
      gcongr
    · have hc : (p.cost : ℝ) ≤ (2:ℝ)^((C:ℝ)*k*(w+L)) := calc
        (p.cost : ℝ) ≤ ((2^(C*(w + Nat.clog 2 (2*n))) : ℕ) : ℝ) := by exact_mod_cast hcost
        _ = (2:ℝ)^((C:ℝ)*((w:ℝ)+Nat.clog 2 (2*n))) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast]; push_cast; rfl
        _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [mul_add]
          exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)) hbits
      rw [he]
      have h := (Nat.cast_le (α := ℝ)).mpr (polynomialProgramCost_bind_le p (Z m w'))
      rw [Nat.cast_add] at h
      exact h.trans (add_le_add_left hc _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IncrementFieldTransfer
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common-label comparison over arbitrary ground fields

The source and target have coefficients obtained by counting compatible labels.
Base change commutes with this presentation, so the degeneration over the
algebraic closure concerns the scalar extensions of the original two tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

/-- Over the algebraic closure the base-changed target is in the fixed-format
closure of restrictions of the base-changed source. -/
theorem commonLabel_geometricRestriction (K : Type*) [Field K] (q k m : ℕ) :
    (fun b ↦ algebraMap K (AlgebraicClosure K)
      (Crossing.basisTensor (F := K) (incrementTargetBasis q k m) b)) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K (AlgebraicClosure K)
        (Crossing.basisTensor (F := K)
          (incrementSourceBasis q k m (2 * (k + 1) * (q - 1) + 1)) a))} := by
  simpa only [Crossing.map_basisTensor] using commonLabel_borderRestriction (AlgebraicClosure K) q k m

/-- Comparison at every spectral point of the original field, including all finite fields. -/
theorem commonLabel_value_le (K : Type*) [Field K] (q k m : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (IncrementSite k m) K → _ → Prop)) :
    SiteTensor.coeffValue φ (Crossing.basisTensor (F := K) (incrementTargetBasis q k m)) ≤
      SiteTensor.coeffValue φ (Crossing.basisTensor (F := K)
        (incrementSourceBasis q k m (2 * (k+1) * (q-1) + 1))) :=
  SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K) φ _ _
    (commonLabel_geometricRestriction K q k m)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IntersectingSubmodularity
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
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

/-- In every characteristic, the diagonal prices in a spectral space are
intersecting submodular (Lemma `lem:submod`). -/
theorem SpectralPlacementPrices.intersectingSubmodular
    (P : SpectralPlacementPrices K X) [DecidableEq X] :
    IntersectingSubmodular P.diagonal := by
  classical
  apply intersectingSubmodular_iff_diminishingIncrements.mpr
  intro I A z hI hIA hz
  let k := I.card - 1
  let m := (A \ I).card
  obtain ⟨e, hj, ho, ha, hu⟩ := exists_incrementSite_embedding hI hIA hz
  have hcard := Finset.card_pos.mpr hI
  have hk : k + 1 = I.card := by dsimp [k]; omega
  have hjne : (incrementJointMask k m).Nonempty := ⟨.inl 0, by simp [incrementJointMask]⟩
  have hone : (incrementOldMask k m).Nonempty := ⟨.inl 0, by simp [incrementOldMask]⟩
  have hane : (incrementAuxMask k m).Nonempty := Finset.insert_nonempty _ _
  have hune : (Finset.univ : Finset (IncrementSite k m)).Nonempty := Finset.univ_nonempty
  obtain ⟨φ, c, hc, hd⟩ := P.exists_point_diagonal_map e
  apply priceIncrement_of_finite_diagonal hcard (P.diagonal_nonneg _)
  intro q hq
  let L := 2 * (k+1) * (q-1) + 1
  have hqpos : 0 < q := by omega
  have hL : 0 < L := Nat.zero_lt_succ _
  let D (S : Finset (IncrementSite k m)) (n : ℕ) :=
    (φ.val (ofRaw (Raw.maskDiagonal K S (Fin n))) : ℝ)
  have hD (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      0 < D S n := by
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have h := φ.property.2.2.2.2 _ _
      (show (1 : TensorClass.{0} (IncrementSite k m) K) ≤ ofRaw (Raw.maskDiagonal K S (Fin n)) from
        Raw.one_restricts_of_nonzero _ (Raw.maskDiagonal_ne_zero S hs (Fin n)))
    rw [φ.property.2.1] at h
    exact_mod_cast zero_lt_one.trans_le h
  have comp := commonLabel_value_le K q k m φ
  unfold coeffValue at comp
  rw [ofCoeffs_incrementTargetBasis, ofCoeffs_incrementSourceBasis,
    φ.property.2.2.2.1, φ.property.2.2.2.1] at comp
  have hr : D Finset.univ q * D (incrementJointMask k m) q ≤
      D (incrementOldMask k m) q * D (incrementAuxMask k m) L := by exact_mod_cast comp
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (hD _ hune q hqpos) (hD _ hjne q hqpos)) hr
  rw [Real.logb_mul (hD _ hune _ hqpos).ne' (hD _ hjne _ hqpos).ne',
    Real.logb_mul (hD _ hone _ hqpos).ne' (hD _ hane _ hL).ne'] at hlog
  have hp (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      c * Real.logb 2 (D S n) = P.diagonal (S.map e) * Real.logb 2 n := by
    dsimp only [D]
    rw [maskDiagonal_log_price φ S hs hn, hd S hs, mul_assoc]
  have res := mul_le_mul_of_nonneg_left hlog hc
  rw [mul_add, mul_add, hp _ hune _ hqpos, hp _ hjne _ hqpos, hp _ hone _ hqpos,
    hp _ hane _ hL, hu, hj, ho, ha, ← add_mul] at res
  simpa only [L, hk] using res

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TriangleAPDegeneration
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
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

/-- This comparison is valid for every spectral point of the original field,
including finite fields, by descent from the algebraic closure. -/
theorem triangleAPTensor_value_le_wire (K : Type*) [Field K] (q : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (Fin 3) K → _ → Prop)) :
    SiteTensor.coeffValue φ (triangleAPTensor K q) ≤ SiteTensor.coeffValue φ
      (Crossing.basisTensor (F := K) (triangleWireTerm q)) := by
  apply SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K)
  have ht : (fun b ↦ algebraMap K (AlgebraicClosure K) (triangleAPTensor K q b)) =
      triangleAPTensor (AlgebraicClosure K) q := by
    funext b
    simp [triangleAPTensor]
  have hs : (fun b ↦ algebraMap K (AlgebraicClosure K) (Crossing.basisTensor (triangleWireTerm q) b)) =
      Crossing.basisTensor (F := AlgebraicClosure K) (triangleWireTerm q) := by
    funext b
    simp [Crossing.basisTensor]
  rw [ht, hs]
  exact triangleAPTensor_mem_restrictionClosure (AlgebraicClosure K) q

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TriangleAPComparison
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The comparison between the triangle of wires and the common pair of labels -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

/-- Each ground-field spectral point values the common pair of labels at most
as highly as the three wires of twice the label dimension. -/
theorem triangleDiagonal_value_le (K : Type*) [Field K] (r : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    coeffValue φ (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
      coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm (2*r))) :=
  (φ.2.2.2.2.2 _ _ (show ofCoeffs (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
    ofCoeffs (triangleAPTensor K (2*r)) from diagonal_restricts_triangleAPTensor K r)).trans
    (triangleAPTensor_value_le_wire K (2*r) φ)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlacedSpectralWires
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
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

section
variable {F X : Type*} [Field F] [PseudoMetricSpace X]

theorem wire_scale {P : SpectralPlacementPrices F X} {e : Fin 3 ↪ X}
    {φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) F → _ → Prop)} {c : ℝ}
    (hm : ∀ S : Finset (Fin 3), S.Nonempty → P.diagonal (S.map e) =
      c * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal F S (Fin 2))) : ℝ)) :
    P.diagonal (Finset.univ.image e) = c := by
  have h := hm Finset.univ Finset.univ_nonempty
  have he := map_natCast (normalizedSpectrum.toRingHom φ) 2
  change φ.val (2 : TensorClass.{0} (Fin 3) F) = 2 at he
  rw [ofRaw_maskDiagonal_univ, ofRaw_diagonal_fin_eq_natCast] at h
  simpa [Finset.map_eq_image, he, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h

/-- The three binary wire distances in a spectral placement provide the
normalized functional for all positive matrix multiplication wire sizes. -/
def SpectralPlacementPrices.placedWires (P : SpectralPlacementPrices F X) (e : Fin 3 ↪ X) :
    PlacedWires F e (P.diagonal (Finset.univ.image e)) := by
  apply Classical.choice
  let d := P.diagonal (Finset.univ.image e)
  obtain ⟨φ, c, _, hm⟩ := P.exists_point_diagonal_map e
  have hdc : d = c := wire_scale hm
  have hpair (i j : Fin 3) : d * Real.logb 2
      (φ.val (ofRaw (Raw.maskDiagonal F {i,j} (Fin 2))) : ℝ) = dist (e i) (e j) := by
    rw [hdc, ← hm {i,j} (by simp), Finset.map_insert, Finset.map_singleton, P.diagonal_pair]
  refine ⟨PlacedWires.ofBinary (rankFunctionalOfSpectrum φ) (P.diagonal_nonneg _) ?_ ?_ ?_⟩
  · change d * Real.logb 2 (φ.val (ofRaw (ofThree (wire12 F 2))) : ℝ) = _
    rw [ofRaw_ofThree_wire12]
    exact hpair 0 1
  · change d * Real.logb 2 (φ.val (ofRaw (ofThree (wire23 F 2))) : ℝ) = _
    rw [ofRaw_ofThree_wire23]
    exact hpair 1 2
  · change d * Real.logb 2 (φ.val (ofRaw (ofThree (wire31 F 2))) : ℝ) = _
    rw [ofRaw_ofThree_wire31]
    exact hpair 2 0

end
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TriangleWirePrice
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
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

/-- Evaluating the cyclic basis tensor is multiplication of all three wire values. -/
theorem triangleWire_value (K : Type*) [Field K] (q : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm q)) =
      φ.val (ofRaw (Raw.maskDiagonal K {0,1} (Fin q))) *
        φ.val (ofRaw (Raw.maskDiagonal K {1,2} (Fin q))) *
        φ.val (ofRaw (Raw.maskDiagonal K {2,0} (Fin q))) := by
  rw [coeffValue, triangleWire_class, ← ofRaw_ofThree_wire12, ← ofRaw_ofThree_wire23,
    ← ofRaw_ofThree_wire31]
  let ψ := rankFunctionalOfSpectrum φ
  change ψ.value (matrixTensor K q q q) = ψ.value (wire12 K q) * ψ.value (wire23 K q) *
    ψ.value (wire31 K q)
  rw [matrixTensor_eq_wireProduct, ψ.pullback_equiv, ψ.product, ψ.product]

/-- If the three-wire tensor of order `2r` yields a diagonal of dimension
`r²` geometrically, its three binary edge log prices sum to at least two. -/
theorem two_le_sum_binary_wire_logs {K : Type*} [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (hbound : ∀ r : ℕ, (r : ℝ≥0) ^ 2 ≤
      coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm (2 * r)))) :
    let D (i j : Fin 3) := Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ)
    2 ≤ D 0 1 + D 1 2 + D 2 0 := by
  let D (i j : Fin 3) (q : ℕ) := (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin q))) : ℝ)
  let b := Real.logb 2 (D 0 1 2) + Real.logb 2 (D 1 2 2) + Real.logb 2 (D 2 0 2)
  change 2 ≤ b
  have hb (n : ℕ) : 2 * (n : ℝ) ≤ b * (n+1) := by
    let r := 2 ^ n
    let q := 2 * r
    have hr : 0 < r := by positivity
    have hq : 0 < q := by positivity
    have h := hbound r
    rw [triangleWire_value] at h
    have h' : (r : ℝ)^2 ≤ D 0 1 q * D 1 2 q * D 2 0 q := by exact_mod_cast h
    have hpos (i j : Fin 3) : 0 < D i j q := by
      let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
      have hne := Raw.maskDiagonal_ne_zero (K := K) {i,j} (Finset.insert_nonempty _ _) (Fin q)
      have hone := φ.property.2.2.2.2 _ _ (show (1 : TensorClass.{0} (Fin 3) K) ≤ ofRaw (Raw.maskDiagonal K {i,j} (Fin q)) from
        Raw.one_restricts_of_nonzero _ hne)
      rw [φ.property.2.1] at hone
      exact_mod_cast zero_lt_one.trans_le hone
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h'
    have logr : Real.logb 2 r = n := by simp [r, Real.logb_pow]
    have logq : Real.logb 2 q = n+1 := by
      simp [q, Nat.cast_mul, Real.logb_mul, hr.ne', logr, add_comm]
    have scale (i j : Fin 3) : Real.logb 2 (D i j q) = Real.logb 2 (D i j 2) * (n+1) := by
      rw [← logq]
      exact maskDiagonal_log_price φ {i,j} (Finset.insert_nonempty _ _) hq
    rw [Real.logb_pow, logr, Real.logb_mul (mul_pos (hpos 0 1) (hpos 1 2)).ne' (hpos 2 0).ne',
      Real.logb_mul (hpos 0 1).ne' (hpos 1 2).ne', scale, scale, scale] at hlog
    simpa only [b, add_mul, Nat.cast_ofNat] using hlog
  by_contra! hsmall
  obtain ⟨n, hn⟩ := exists_nat_gt (b / (2-b))
  have := (div_lt_iff₀ (sub_pos.mpr hsmall)).mp hn
  linarith [hb n]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TriangleSemiperimeter
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.left_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors.PrivateData.right_unit _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The triangle diagonal is bounded above by its semiperimeter

A common-label diagonal of dimension `r²` is geometrically extractable
from the three wires of dimension `2r`. Evaluating at the point of a
placement and letting the label dimension grow gives the inequality for
every field and all three points, including repeated points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical NNReal

section

open SiteTensor

/-- The three wire prices in a normalized point sum to at least two. -/
theorem two_le_sum_wire_logs (K : Type*) [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    let D (i j : Fin 3) := Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ)
    2 ≤ D 0 1 + D 1 2 + D 2 0 := by
  apply two_le_sum_binary_wire_logs φ
  intro r
  have h := triangleDiagonal_value_le K r φ
  change φ.val (ofRaw (Raw.diagonal (Fin 3) K (Fin r × Fin r))) ≤ _ at h
  rw [ofRaw_diagonal_eq_natCast] at h
  change normalizedSpectrum.toRingHom φ _ ≤ _ at h
  simpa [map_natCast, pow_two] using h

/-- The price of a triangle diagonal in any spectral space is at most half
the sum of its three wire distances. -/
theorem SpectralPlacementPrices.diagonal_triangle_le_half_perimeter {K X : Type*}
    [Field K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X) (a b c : X) :
    P.diagonal {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2 := by
  classical
  by_cases hab : a = b
  · subst b
    simp [P.diagonal_pair, dist_comm c a]
  by_cases hbc : b = c
  · subst c
    simp [P.diagonal_pair, dist_comm b a]
  by_cases hca : c = a
  · subst c
    rw [show ({a, b, a} : Finset X) = {a,b} by ext; simp; tauto, P.diagonal_pair]
    rw [dist_self, dist_comm b a]
    linarith
  let p : Fin 3 → X := ![a,b,c]
  have hp : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [p] at h; grind)
  let e : Fin 3 ↪ X := ⟨p,hp⟩
  obtain ⟨φ,d,hd,h⟩ := P.exists_point_diagonal_map e
  have hfull : P.diagonal {a,b,c} = d := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
    have he := h Finset.univ Finset.univ_nonempty
    rw [ofRaw_maskDiagonal_univ, ofRaw_diagonal_fin_eq_natCast] at he
    have hv := map_natCast (normalizedSpectrum.toRingHom φ) 2
    change φ.val (2 : TensorClass.{0} (Fin 3) K) = 2 at hv
    simpa [hu, Finset.map_insert, e, p, hv] using he
  have hedge (i j : Fin 3) :
      d * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ) =
        dist (p i) (p j) := by
    rw [← h {i,j} (by simp), Finset.map_insert, Finset.map_singleton, P.diagonal_pair]
    rfl
  have hm := mul_le_mul_of_nonneg_left (two_le_sum_wire_logs K φ) hd
  dsimp only at hm
  rw [mul_add, mul_add, hedge, hedge, hedge] at hm
  rw [hfull]
  change d * 2 ≤ dist a b + dist b c + dist c a at hm
  linarith

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SpectralGridLimit
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The spectral diagonal on the doubled-grid ultralimit

The joint ultralimit of all placed tensor prices and the finite-set
construction for the grids give the same diagonal price on every finite set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

/-- The binary diagonal of the full spectral structure on the metric ultralimit
agrees with the representative-based finite-set price of the grids. -/
theorem metricLimit_diagonal (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n))
    (S : Finset (Space (U := U) (o := o))) :
    (metricLimit U P).diagonal S = metricLimitDiagonal (fun n ↦ (P n).diagonal) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [metricLimitDiagonal]
    exact tendsto_const_nhds.limUnder_eq.symm
  let z (i : Fin S.card) := (S.equivFin.symm i).val
  have : Nonempty (Fin S.card) := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hS)
  let r (i : Fin S.card) := (SeparationQuotient.surjective_mk (z i)).choose
  have hr (i) : point (r i) = z i := (SeparationQuotient.surjective_mk (z i)).choose_spec
  have hset : Finset.univ.image (point ∘ r) = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, hr]
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).prop
    · intro hx
      exact ⟨S.equivFin ⟨x,hx⟩, by simp [z]⟩
  have hd := tendsto_metricLimitDiagonal (fun n ↦ (P n).diagonal)
    (fun n ↦ (P n).diagonal_singleton) (fun n _ p q ↦ (P n).diagonal_transport p q) r
  have hp := metricLimit_price_tendsto U P (Raw.diagonal (Fin S.card) K (Fin 2)) r
  simp only [price_binaryDiagonal_eq, hset] at hp hd
  exact tendsto_nhds_unique hp hd

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridSpectralLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two doubled cubes with their spectral prices

The placements selected on the finite grids induce two isometric cube charts
in the pointed ultralimit, with mean-width prices on each chart and price
three times the inner cube width on their combined outer corners.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter Set HyperbolicObstruction
open scoped Topology Classical

section

variable {F ι Y : Type} [Field F] [Fintype ι] [MetricSpace Y]

/-- The two cube charts used in the slab comparison, with the canonical
binary diagonal of the ambient spectral space. -/
structure SpectralCubeCharts (ι : Type) [Fintype ι] (P : SpectralPlacementPrices F Y) where
  chart : Bool → EuclideanSpace ℝ ι → Y
  dist_eq : ∀ k, ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2,
    dist (chart k x) (chart k y) = dist x y
  agree : (coordinateCube ι 1).EqOn (chart false) (chart true)
  width : ∀ k (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
    (S : Set _) ⊆ coordinateCube ι 2 → P.diagonal (S.image (chart k)) = meanWidth S hS
  corner_union : P.diagonal ((coordinateCubeCorners ι 2).image (chart false) ∪
    (coordinateCubeCorners ι 2).image (chart true)) = 3 * innerCubeWidth ι

variable {X : ℕ → Type} [∀ n, MetricSpace (X n)]

namespace RealizedGridDoubling

variable {H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)} {Q : ∀ n, SpectralPlacementPrices F (X n)}

/-- The realized finite doubling yields the two cube charts inside the
spectral ultralimit of the very same finite configurations. -/
def spectralCubeCharts (G : RealizedGridDoubling H Q)
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (hX : ∀ n, CATZero (X n)) :
    SpectralCubeCharts ι (SpectralPlacementPrices.metricLimit (o := fun n ↦ G.place n gridCenter) U Q) := by
  let P := G.gridPrices hflat (fun n _ _ _ h ↦ (Q n).diagonal_mono h) (fun n ↦ (Q n).intersectingSubmodular)
  exact {
    chart := P.family.chart U
    dist_eq := fun k _ hx _ hy ↦ P.family.chart_dist U hU k hx hy
    agree := P.family.charts_agree U hU hX
    width := fun k S hS hc ↦ (SpectralPlacementPrices.metricLimit_diagonal U Q _).trans
      (P.chart_width hU k S hS hc)
    corner_union := (SpectralPlacementPrices.metricLimit_diagonal U Q _).trans
      (P.chart_corner_union_price U) }

end RealizedGridDoubling
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetCubic_IndependentSetCubicShape
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The graph of degree at most three obtained by splitting every vertex -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic
open scoped Classical BigOperators

variable {V E : Type*} [Fintype E] (l r : E → V)

/-- Color the old edges and all middle edges alike. The two outer edges of each
link have their own colors. Incident edges have distinct colors. -/
def color : Edge l r → Fin 3 :=
  Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 1) <| Sum.elim (fun _ => 0) (fun _ => 2)

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetGraph_RootedHamiltonian
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rooted lists and full-cycle successor permutations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

variable {m : ℕ} [NeZero m]

def successorPerm (hm : 2 ≤ m) (π : RootedTour m) : HamiltonianPerm m := by
  let p := π.val * finRotate m * π.val⁻¹
  refine ⟨p, ?_⟩
  have hr : (finRotate m).IsCycleOn Set.univ := by
    have hs := (isCycle_finRotate_of_le hm).isCycleOn
    convert hs using 1
    all_goals try with_reducible_and_instances rfl
    ext a
    change True ↔ finRotate m a ≠ a
    exact iff_of_true trivial (Equiv.Perm.mem_support.mp ((support_finRotate_of_le hm).symm ▸ Finset.mem_univ a))
  simpa [p] using hr.conj (g := π.val)

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetPadding
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Padding a bipartite independent-set polynomial with isolated rows

Specializing the two variables of each new row to its empty- and occupied-state
weights, one and zero, recovers the polynomial on the original graph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
section

namespace IndependentSetGrid

open IndependentSetGraph
open scoped Classical BigOperators

variable {m n : ℕ} {R : Type*} [CommSemiring R]

def extendBits (t : ℕ) (b : Bits m n) : Bits (m+t) n :=
  (Fin.append b.1 (fun _ => false), b.2)

end IndependentSetGrid
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetHardness
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stretched-exponential hardness of subcubic bipartite independent-set grids

A polynomial-size projection at every larger order transfers a border-size
exponent to the corresponding homogeneous graph polynomials. The source order
for target order `N` is the integer part of the inverse polynomial growth law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section
open Filter
open scoped Classical

namespace IndependentSetGraph

def GridProjection.grid {R σ : Type*} [CommRing R] {N : ℕ} {f : MvPolynomial σ R}
    (G : GridProjection R σ f N) : SubcubicGrid N :=
  ⟨G.m, G.k, G.size_eq, G.edge, G.row_degree, G.col_degree⟩

def fallbackGrid (N : ℕ) : SubcubicGrid N :=
  ⟨N, 0, Nat.add_zero _, fun _ _ => False, by simp, by simp⟩

end IndependentSetGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlacedDiagonal
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instIsOrderedAddMonoidTensorClass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From normalized finite relocation to synchronized diagonal convexity

All three placements of a binary diagonal and all wires measuring the
individual motions are evaluated by one common normalized spectral point.
The finite alphabet may list the same metric site more than once.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open HyperbolicObstruction Set
open scoped Classical

section

/-- The synchronized diagonal case of finite many-index relocation. -/
def SiteTensor.RawDiagonalJointConvexity (K : Type*) [Field K] : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} J K → _ → Prop))
    (c : ℝ), 0 < c → ∀ (r : ℕ) [NeZero r] (a z b : Fin r → J) (t : ℝ),
    t ∈ Icc (0 : ℝ) 1 →
    (∀ i, SiteTensor.rawWireDistance φ c (z i) (a i) = t * SiteTensor.rawWireDistance φ c (a i) (b i)) →
    (∀ i, SiteTensor.rawWireDistance φ c (z i) (b i) = (1-t) * SiteTensor.rawWireDistance φ c (a i) (b i)) →
    SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group z) ≤
      (1-t) * SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group a) +
      t * SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group b)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarBookConstruction
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

open Book MeasureTheory Set

/-- Identifying the singleton Euclidean spine with the real line leaves all
three rays and their heights fixed. -/
def planarBookEquiv (ι : Type*) [Unique ι] [Fintype ι] [DecidableEq ι] :
    Book ℝ ≃ᵢ Book (EuclideanSpace ℝ ι) :=
  IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl Tripod)
    (singletonSpineEquiv ι)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarCertificateCounts
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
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

variable {A E : Type*} {s : Finset A} {owner : A → V}

variable [Fintype E] (G : PortGraph V E)

omit [Fintype V] in
/-- The local number of outgoing ports is exactly the number of wires with
this tail, even when the other endpoint is the same vertex. -/
theorem count_tail_ports (v : V) :
    (univ.filter (fun p : G.Port v => p.val.2 = false)).card =
      (univ.filter (fun e => G.tail e = v)).card := by
  apply card_bij (fun p _ => p.val.1)
  · intro p hp
    obtain ⟨⟨e, b⟩, hb⟩ := p
    have h : b = false := (mem_filter.mp hp).2
    subst b
    exact mem_filter.mpr ⟨mem_univ _, hb⟩
  · intro p hp q hq he
    exact Subtype.ext (Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  · intro e he
    exact ⟨⟨(e, false), (mem_filter.mp he).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

omit [Fintype V] in
/-- Restricting a dart marking to one vertex can be read on just its incident ports. -/
theorem count_marked_ports [DecidableEq E] (marked : Finset (E × Bool)) (v : V) :
    (univ.filter (fun p : G.Port v => p.val ∈ marked)).card =
      (marked.filter (fun p => G.vertex p.1 p.2 = v)).card := by
  apply card_bij (fun p _ => p.val)
  · exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).2, p.property⟩
  · exact fun _ _ _ _ => Subtype.ext
  · intro p hp
    obtain ⟨hm, hv⟩ := mem_filter.mp hp
    exact ⟨⟨p, hv⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarFaceTotals
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The root Euler test from local port counts

At a vertex each outgoing port contributes one wire, and each port reporting
itself as face minimum contributes one marked dart. The two subtree totals
aggregate these local contributions. A connected map whose root has no ports
uses the single exterior face.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : PortGraph V E) {r : V} {parent : V → V} {depth total : V → ℕ}

/-- The wire contribution counts only tail ports at this vertex. -/
def edgeWeight (v : V) : ℕ :=
  (univ.filter (fun p : G.Port v => p.val.2 = false)).card

theorem edgeTotal_root_eq (ht : SubtreeTotals r parent (edgeWeight G) total) :
    total r = Fintype.card E := by
  simp only [SubtreeTotals, edgeWeight, count_tail_ports] at ht
  exact rootTotal_eq_card_fibers (s := univ) (owner := G.tail) (parent := parent) ht

theorem edgeTotal_le_card (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (edgeWeight G) total) (v : V) : total v ≤ Fintype.card E :=
  (subtreeTotal_le_root hd ht v).trans_eq (edgeTotal_root_eq G ht)

/-- The adjustment for a root of degree zero uses only its own port count. -/
def observedFaces (root : V) (rawFaces : ℕ) : ℕ :=
  if Fintype.card (G.Port root) = 0 then 1 else rawFaces

variable [LinearOrder (E × Bool)]

/-- The face contribution counts the ports reporting themselves as the minimum. -/
def faceWeight (record : E × Bool → (E × Bool) × ℕ) (v : V) : ℕ :=
  (univ.filter (fun p : G.Port v => (record p.val).1 = p.val)).card

/-- The raw face total counts each reported minimum once at its own vertex. -/
theorem rawFaceTotal_root_eq (record : E × Bool → (E × Bool) × ℕ)
    (ht : SubtreeTotals r parent (faceWeight G record) total) :
    total r = (univ.filter (fun d => (record d).1 = d)).card := by
  let _ : DecidableEq E := Classical.decEq E
  let marked := univ.filter (fun d => (record d).1 = d)
  have hweight (v : V) : faceWeight G record v =
      (marked.filter (fun p => G.vertex p.1 p.2 = v)).card := by
    rw [← count_marked_ports G marked v]
    apply congrArg card
    ext p
    simp [marked]
  calc
    total r = marked.card := rootTotal_eq_card_fibers (s := marked)
      (owner := fun p : E × Bool => G.vertex p.1 p.2) (parent := parent)
      (by simpa only [SubtreeTotals, hweight] using ht)
    _ = _ := congrArg card (by ext d; simp [marked])

theorem rawFaceTotal_le_card (record : E × Bool → (E × Bool) × ℕ)
    (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (faceWeight G record) total) (v : V) :
    total v ≤ Fintype.card (E × Bool) :=
  (subtreeTotal_le_root hd ht v).trans ((rawFaceTotal_root_eq G record ht).le.trans (card_le_univ _))

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPruneMap
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PortTreeCover
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recognition of a replacement tree from its local port roles

Orienting each tree edge toward a root gives one parent edge for every other
vertex. A local covering lifts this edge uniquely. Following lifted parent
edges to their root assigns a root preimage to each vertex of the cover.
Both ends of an edge have the same assigned root, so the assignment is
constant on each connected component.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E W D : Type*} {G : PortGraph V E} {H : PortGraph W D} {r : W}

/-- Rooted description of an internally wired tree with arbitrary original
edge orientations. The edge at each nonroot vertex joins it to a vertex of
smaller depth, and these parent edges exhaust the internal wires exactly once. -/
structure RootedTreeData (H : PortGraph W D) (r : W) where
  edge : {w : W // w ≠ r} ≃ D
  side : {w : W // w ≠ r} → Bool
  at_child : ∀ w, H.vertex (edge w) (side w) = w.val
  depth : W → ℕ
  toward_root : ∀ w, depth (H.vertex (edge w) (!(side w))) < depth w.val

namespace RootedTreeData

/-- A parent-edge descent connects the root to every role of the tree. -/
theorem connected (T : RootedTreeData H r) : H.ConnectedFrom r := by
  intro w
  induction w using (measure T.depth).wf.induction with
  | h w ih =>
    by_cases hw : w = r
    · subst w
      exact .refl
    let s : {w : W // w ≠ r} := ⟨w, hw⟩
    refine (ih _ (T.toward_root s)).tail ⟨T.edge s, !(T.side s), rfl, ?_⟩
    simpa only [Bool.not_not] using T.at_child s

end RootedTreeData

/-- Vertices in the component containing a given internal tree vertex. -/
abbrev ComponentVertex (G : PortGraph V E) (v₀ : V) :=
  {v : V // Relation.ReflTransGen G.Adj v₀ v}

/-- A wire lies in the component exactly when its tail does. -/
abbrev ComponentEdge (G : PortGraph V E) (v₀ : V) :=
  {e : E // Relation.ReflTransGen G.Adj v₀ (G.tail e)}

theorem component_tail_iff {v₀ : V} (e : E) (b : Bool) :
    Relation.ReflTransGen G.Adj v₀ (G.tail e) ↔ Relation.ReflTransGen G.Adj v₀ (G.vertex e b) := by
  cases b
  · exact Iff.rfl
  · exact ⟨fun h => h.tail ⟨e, false, rfl, rfl⟩, fun h => h.tail ⟨e, true, rfl, rfl⟩⟩

/-- The port graph of one connected component, retaining both endpoint directions. -/
def component (G : PortGraph V E) (v₀ : V) : PortGraph (G.ComponentVertex v₀) (G.ComponentEdge v₀) where
  tail e := ⟨G.tail e.val, e.property⟩
  head e := ⟨G.head e.val, (component_tail_iff e.val true).mp e.property⟩

@[simp] theorem component_vertex_val {v₀ : V} (e : G.ComponentEdge v₀) (b : Bool) :
    ((G.component v₀).vertex e b).val = G.vertex e.val b := by cases b <;> rfl

/-- Any lifted walk from the chosen vertex stays in its internal component. -/
theorem component_connected (G : PortGraph V E) (v₀ : V) :
    (G.component v₀).ConnectedFrom ⟨v₀, .refl⟩ := by
  rintro ⟨x, hx⟩
  induction hx with
  | refl => exact .refl
  | tail h hstep ih =>
    obtain ⟨e, b, h₁, h₂⟩ := hstep
    let e' : G.ComponentEdge v₀ := ⟨e, (component_tail_iff e b).mpr (h₁.symm ▸ h)⟩
    exact ih.tail ⟨e', b, Subtype.ext ((component_vertex_val _ _).trans h₁),
      Subtype.ext ((component_vertex_val _ _).trans h₂)⟩

namespace Covering

noncomputable section
open scoped Classical

variable (f : Covering G H) (T : RootedTreeData H r)

def upEdge (v : V) (h : f.vertexName v ≠ r) : E :=
  let s := (⟨f.vertexName v, h⟩ : {w : W // w ≠ r})
  (f.lift (T.edge s) (T.side s) v (T.at_child s).symm).exists.choose

theorem upEdge_spec (v : V) (h : f.vertexName v ≠ r) :
    let s := (⟨f.vertexName v, h⟩ : {w : W // w ≠ r})
    G.vertex (f.upEdge T v h) (T.side s) = v ∧ f.edgeName (f.upEdge T v h) = T.edge s :=
  (f.lift _ _ v (T.at_child ⟨f.vertexName v, h⟩).symm).exists.choose_spec

def upVertex (v : V) (h : f.vertexName v ≠ r) : V :=
  G.vertex (f.upEdge T v h) (!(T.side ⟨f.vertexName v, h⟩))

theorem upVertex_depth (v : V) (h : f.vertexName v ≠ r) :
    T.depth (f.vertexName (f.upVertex T v h)) < T.depth (f.vertexName v) := by
  rw [upVertex, f.incidence, (f.upEdge_spec T v h).2]
  exact T.toward_root _

/-- End of the unique lift of the parent path from a vertex to the root role. -/
def rootLift (v : V) : V :=
  if h : f.vertexName v = r then v else rootLift (f.upVertex T v h)
termination_by T.depth (f.vertexName v)
decreasing_by exact f.upVertex_depth T v h

theorem rootLift_name (v : V) : f.vertexName (f.rootLift T v) = r := by
  induction v using (measure (T.depth ∘ f.vertexName)).wf.induction with
  | h v ih =>
    rw [rootLift]
    split_ifs with hv
    · exact hv
    · exact ih _ (f.upVertex_depth T v hv)

theorem rootLift_edge (e : E) :
    f.rootLift T (G.vertex e false) = f.rootLift T (G.vertex e true) := by
  let s := T.edge.symm (f.edgeName e)
  have he : T.edge s = f.edgeName e := T.edge.apply_symm_apply _
  let b := T.side s
  have hv : f.vertexName (G.vertex e b) = s.val := by rw [f.incidence, ← he]; exact T.at_child s
  have hn : f.vertexName (G.vertex e b) ≠ r := hv ▸ s.property
  have hs : (⟨f.vertexName (G.vertex e b), hn⟩ : {w : W // w ≠ r}) = s := Subtype.ext hv
  have hu : f.upEdge T (G.vertex e b) hn = e := by
    apply (f.lift (T.edge s) b (G.vertex e b) (hv.trans (T.at_child s).symm)).unique
    · simpa only [hs] using f.upEdge_spec T (G.vertex e b) hn
    · exact ⟨rfl, he.symm⟩
  have h : f.rootLift T (G.vertex e b) = f.rootLift T (G.vertex e (!b)) := by
    rw [rootLift, dite_eq_right hn, upVertex, hu, hs]
  cases hb : b
  · simpa only [hb, Bool.not_false] using h
  · simpa only [hb, Bool.not_true] using h.symm

include T

/-- On a connected component of a port cover of a tree, exactly one vertex
carries the root role. The connected source may be based at any vertex. -/
theorem unique_root_of_tree {v₀ : V} (hc : G.ConnectedFrom v₀) :
    ∃! v, f.vertexName v = r := by
  have same (v : V) : f.rootLift T v₀ = f.rootLift T v := by
    induction hc v with
    | refl => rfl
    | tail _ hadj ih =>
      obtain ⟨e, b, rfl, rfl⟩ := hadj
      apply ih.trans
      cases b
      · exact f.rootLift_edge T e
      · exact (f.rootLift_edge T e).symm
  refine ⟨f.rootLift T v₀, f.rootLift_name T _, fun v hv => ?_⟩
  simpa only [rootLift.eq_def f T v, dite_eq_left hv] using (same v).symm

/-- A locally bijective role assignment identifies a whole connected
internal component with one copy of its designated tree, on vertices and
on labelled edges. No pinned root in the component is required. -/
theorem bijective_names_of_tree {v₀ : V} (hc : G.ConnectedFrom v₀) :
    Function.Bijective f.vertexName ∧ Function.Bijective f.edgeName :=
  f.bijective_names T.connected (f.unique_root_of_tree T hc)

/-- Restrict the local role map to the connected component of one actual
vertex. Every lift of a port used here belongs to that component. -/
def onComponent (v₀ : V) : Covering (G.component v₀) H where
  vertexName x := f.vertexName x.val
  edgeName e := f.edgeName e.val
  incidence e b := by rw [component_vertex_val, f.incidence]
  lift d b x h := by
    obtain ⟨e, he, hu⟩ := f.lift d b x.val h
    let e' : G.ComponentEdge v₀ := ⟨e, (component_tail_iff e b).mpr (he.1.symm ▸ x.property)⟩
    refine ⟨e', ⟨Subtype.ext ((component_vertex_val _ _).trans he.1), he.2⟩, ?_⟩
    intro y hy
    exact Subtype.ext (hu _ ⟨(component_vertex_val y b).symm.trans (congrArg Subtype.val hy.1), hy.2⟩)

/-- Even when the internal-edge graph is disconnected, each of its components
contains precisely one vertex of every role and one copy of every internal
tree edge. -/
theorem bijective_component_names_of_tree (v₀ : V) :
    Function.Bijective (fun x : G.ComponentVertex v₀ => f.vertexName x.val) ∧
    Function.Bijective (fun e : G.ComponentEdge v₀ => f.edgeName e.val) :=
  (f.onComponent v₀).bijective_names_of_tree T (G.component_connected v₀)

end
end Covering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_TrivalentPortTree
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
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

/-- The output and the labeled input stubs are external. The remaining wires
join each table to the table reached by dropping its last left/right step. -/
def internalGraph (t : TrivalentTree K d q) : PortGraph t.Role t.InternalWire where
  tail e := e.val
  head e := ⟨e.val.val.dropLast, t.dropLast_mem_branchAddresses e.val.property⟩

/-- The role at the root exists whenever pruning retains two or more input stubs. -/
theorem root_mem_of_two_labels (t : TrivalentTree K d q) (h : 2 ≤ t.labels.length) :
    [] ∈ t.branchAddresses := by
  cases t with
  | port => simp [labels] at h
  | branch => exact nil_mem_branchAddresses ..

/-- Parent wires and address lengths give the internal graph its rooted tree structure. -/
def rootedTreeData (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) :
    PortGraph.RootedTreeData t.internalGraph (⟨[], h⟩ : t.Role) where
  edge :=
    { toFun := fun v => ⟨v.val, fun e => v.property (Subtype.ext e)⟩
      invFun := fun e => ⟨e.val, fun v => e.property (congrArg Subtype.val v)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  side _ := false
  at_child _ := rfl
  depth v := v.val.length
  toward_root v := by
    change v.val.val.dropLast.length < v.val.val.length
    have hn : v.val.val ≠ [] := fun e => v.property (Subtype.ext e)
    have hp := List.length_pos_iff.mpr hn
    rw [List.length_dropLast]
    omega

end PlanarPatch.TrivalentTree

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PortPatchContraction
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contraction across a partition into patches

An edge with both endpoints in the same patch is summed out there. A cut
edge carries one shared index into the two patch tensors. This separates
the original scalar contraction into open patch contractions and permits
their independent replacement by sums of open tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace PortGraph

variable {V E J : Type*} (G : PortGraph V E) (p : V → J)

/-- Edges whose two endpoint vertices belong to different patches. -/
abbrev CrossEdge := {e : E // p (G.tail e) ≠ p (G.head e)}

/-- The edges internal to patch `j`, including loops. -/
abbrev PatchInternal (j : J) := {e : E // p (G.tail e) = j ∧ p (G.head e) = j}

/-- The cut edges incident to patch `j`. Each contributes one stub there. -/
abbrev PatchBoundary (j : J) :=
  {e : G.CrossEdge p // p (G.tail e.val) = j ∨ p (G.head e.val) = j}

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PortPatchSubstitution
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous substitution of open tensor networks

A replacement keeps one stub for each original cut edge at each end. Its
internal wires have their own alphabets. Splicing attaches the cut edges at
the prescribed local vertices and retains every internal wire. This applies
in particular to a trivalent tree with boundary stubs.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace PortGraph

universe u v w

/-- A finite tensor network with named open stubs. A local entry reads the
internal ports and the open stubs attached at that vertex. -/
structure OpenNetwork (S : Type*) (D : S → Type u) (K : Type*) where
  Vertex : Type v
  Wire : Type w
  graph : PortGraph Vertex Wire
  Index : Wire → Type u
  attach : S → Vertex
  table : (v : Vertex) → graph.State Index v → ((s : {s : S // attach s = v}) → D s.val) → K
  [vertexFintype : Fintype Vertex]
  [wireFintype : Fintype Wire]
  [indexFintype : ∀ e, Fintype (Index e)]

attribute [instance] OpenNetwork.vertexFintype OpenNetwork.wireFintype OpenNetwork.indexFintype

/-- Sum the internal assignments, holding the stub assignment fixed. -/
def OpenNetwork.eval {S K : Type*} {D : S → Type*} [CommSemiring K]
    (T : OpenNetwork S D K) (s : (b : S) → D b) : K :=
  ∑ y : (e : T.Wire) → T.Index e, ∏ v, T.table v (T.graph.atVertex y v) (fun b => s b.val)

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementAssembly
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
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

/-- The incidence data of a finite patch, with one attachment vertex per
named stub. -/
structure OpenPiece (S : Type u) where
  Vertex : Type u
  Edge : Type u
  graph : PortGraph Vertex Edge
  attach : S → Vertex
  [vertexFintype : Fintype Vertex]
  [edgeFintype : Fintype Edge]

attribute [instance] OpenPiece.vertexFintype OpenPiece.edgeFintype

namespace StubPairing

variable {J : Type u} {S : J → Type u} (C : StubPairing S) (P : ∀ j, OpenPiece (S j))

/-- One copy of every piece vertex. -/
abbrev Vertex := Σ j, (P j).Vertex

/-- Retain the single set of exterior wires and allocate disjoint copies
of the wires internal to each occurrence. -/
abbrev Edge := C.Wire ⊕ Σ j, (P j).Edge

/-- The landing site of either end of a cut wire. -/
def outside (e : C.Wire) (b : Bool) : Vertex P :=
  ⟨(C.ends (e,b)).1, (P _).attach (C.ends (e,b)).2⟩

/-- Gluing along the pairing gives an oriented multigraph. -/
def assemble : PortGraph (Vertex P) (C.Edge P) where
  tail
    | .inl e => C.outside P e false
    | .inr ⟨j,e⟩ => ⟨j, (P j).graph.tail e⟩
  head
    | .inl e => C.outside P e true
    | .inr ⟨j,e⟩ => ⟨j, (P j).graph.head e⟩

@[simp] theorem vertex_exterior (e : C.Wire) (b : Bool) :
    (C.assemble P).vertex (.inl e) b = C.outside P e b := by cases b <;> rfl

@[simp] theorem vertex_internal (j : J) (e : (P j).Edge) (b : Bool) :
    (C.assemble P).vertex (.inr ⟨j,e⟩) b = ⟨j, (P j).graph.vertex e b⟩ := by cases b <;> rfl

/-- The cut wires of the assembled graph are exactly the original paired
wires. In particular deleting the internal wires does not identify any
parallel cut edges. -/
def exteriorEquiv : C.Wire ≃ (C.assemble P).CrossEdge Sigma.fst where
  toFun e := ⟨.inl e, C.cross e⟩
  invFun e := match e with
    | ⟨.inl e,_⟩ => e
    | ⟨.inr ⟨_,_⟩, h⟩ => False.elim (h rfl)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e,h⟩
    rcases e with e | ⟨j,e⟩
    · rfl
    · exact False.elim (h rfl)

/-- Relabel a global dart by its occurrence and its local internal dart
or stub. -/
def dartEquiv : C.Edge P × Bool ≃ Σ j, (((P j).Edge × Bool) ⊕ S j) where
  toFun
    | (.inl e,b) => ⟨(C.ends (e,b)).1,.inr (C.ends (e,b)).2⟩
    | (.inr ⟨j,e⟩,b) => ⟨j,.inl (e,b)⟩
  invFun
    | ⟨_,.inr s⟩ => let q := C.ends.symm ⟨_,s⟩; (.inl q.1,q.2)
    | ⟨j,.inl (e,b)⟩ => (.inr ⟨j,e⟩,b)
  left_inv := by
    rintro ⟨e,b⟩
    rcases e with e | ⟨j,e⟩
    · simp
    · rfl
  right_inv := by
    rintro ⟨j,(⟨e,b⟩ | s)⟩
    · rfl
    · change (fun d : Σ j, S j => (⟨d.1, Sum.inr d.2⟩ : Σ j, (((P j).Edge × Bool) ⊕ S j)))
        (C.ends (C.ends.symm ⟨j,s⟩)) = _
      rw [Equiv.apply_symm_apply]

/-- The local vertex of an internal dart or named stub. -/
def owner (j : J) : ((P j).Edge × Bool) ⊕ S j → (P j).Vertex
  | .inl (e,b) => (P j).graph.vertex e b
  | .inr s => (P j).attach s

theorem dartEquiv_owner (q : C.Edge P × Bool) :
    (C.assemble P).vertex q.1 q.2 =
      ⟨(C.dartEquiv P q).1, owner P _ (C.dartEquiv P q).2⟩ := by
  rcases q with ⟨(e | ⟨j,e⟩),b⟩ <;> cases b <;> rfl

/-- At an assembled vertex the local ports consist exactly of the internal
ports and the stubs attached at that vertex. -/
def portEquiv (j : J) (v : (P j).Vertex) :
    (C.assemble P).Port ⟨j,v⟩ ≃ (P j).graph.Port v ⊕ {s : S j // (P j).attach s = v} :=
  ((C.dartEquiv P).subtypeEquiv (fun q => by rw [C.dartEquiv_owner P q])).trans
    ((localFiber (owner P) j v).trans Equiv.subtypeSum)

end StubPairing
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementDecoder
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding a locally labelled tree replacement

The template index contains both the old patch record and its chosen list index.
A vertex of the new graph gives only its template index and its role. The port
numbers at that role determine which actual ports are internal and which are old
stubs. The two ends of each wire then check the internal pairing or the old
edge predicate. We allow the same template to occur in several components.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

/-- Combinatorial data fixed for a record and list index. The root here orients
the parent paths in the *tree*; a marked root of the whole map may be tracked
by the vertex type test. -/
structure ReplacementTemplate where
  Role : Type*
  Wire : Type*
  Stub : Type*
  graph : PortGraph Role Wire
  root : Role
  tree : RootedTreeData graph root
  attach : Stub → Role
  direction : Stub → Bool

namespace ReplacementTemplate

variable {J : Type*} (T : J → ReplacementTemplate)

/-- A named end of an internal wire or an old stub of a replacement. -/
abbrev End := ((Σ j, (T j).Wire) × Bool) ⊕ (Σ j, (T j).Stub)

/-- Each end belongs to a specified role of a specified template. -/
def owner : End T → Σ j, (T j).Role
  | .inl (⟨j, d⟩, b) => ⟨j, (T j).graph.vertex d b⟩
  | .inr ⟨j, s⟩ => ⟨j, (T j).attach s⟩

/-- Actual directions must agree with internal directions and with the saved
directions on old stubs. -/
def side : End T → Bool
  | .inl (_, b) => b
  | .inr ⟨j, s⟩ => (T j).direction s

abbrev RolePort (a : Σ j, (T j).Role) := {u : End T // owner T u = a}

/-- The fixed port order at a tree role. -/
abbrev Numbering := (a : Σ j, (T j).Role) → RolePort T a ↪ Fin 4

variable {V E : Type*} {H : PortGraph V E} (num : H.FourPortNumbering)
  (slot : Numbering T) (z : V → Σ j, (T j).Role)

/-- At each role the occupied numbered slots and their directions agree.
The mark and the other vertex tests on a record can be checked separately. -/
def VertexTest (v : V) : Prop :=
  ∀ (i : Fin 4) (b : Bool),
    (∃ p : H.Port v, num v p = i ∧ p.val.2 = b) ↔
      ∃ u : RolePort T (z v), slot _ u = i ∧ side T u.val = b

variable {T num slot z} (hv : ∀ v, VertexTest T num slot z v)

/-- The role and the actual port number recover the named end at a dart. -/
def readPort {v : V} (p : H.Port v) : RolePort T (z v) :=
  ((hv v _ _).mp ⟨p, rfl, rfl⟩).choose

theorem readPort_spec {v : V} (p : H.Port v) :
    slot _ (readPort hv p) = num v p ∧ side T (readPort hv p).val = p.val.2 :=
  ((hv v _ _).mp ⟨p, rfl, rfl⟩).choose_spec

/-- Every prescribed port occurs once at its role in the actual graph. -/
theorem readPort_bijective (v : V) :
    Function.Bijective (fun p : H.Port v => readPort hv p) := by
  constructor
  · intro p q he
    exact (num v).injective (((readPort_spec hv p).1.symm.trans
      (congrArg (slot _) he)).trans (readPort_spec hv q).1)
  · intro u
    obtain ⟨p, hp, _⟩ := (hv v _ _).mpr ⟨u, rfl, rfl⟩
    exact ⟨p, (slot _).injective ((readPort_spec hv p).1.trans hp)⟩

/-- The actual wire and side suffice to read an endpoint. -/
def readEnd (e : E) (b : Bool) : End T :=
  (readPort hv (⟨(e, b), rfl⟩ : H.Port (H.vertex e b))).val

theorem owner_readEnd (e : E) (b : Bool) :
    owner T (readEnd hv e b) = z (H.vertex e b) :=
  (readPort hv (⟨(e, b), rfl⟩ : H.Port (H.vertex e b))).property

theorem readEnd_at {v : V} (p : H.Port v) :
    readEnd hv p.val.1 p.val.2 = (readPort hv p).val := by
  obtain ⟨⟨e, b⟩, rfl⟩ := p
  rfl

/-- The external predicate reads the two old stubs in tail-to-head order.
The separate patch identifier discards the list index. -/
def PairTest {I : Type*} (patchId : J → I) (oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop)
    (u w : End T) : Prop :=
  match u, w with
  | .inl (d, b), .inl (d', b') => d = d' ∧ b = false ∧ b' = true
  | .inr s, .inr t => patchId s.1 ≠ patchId t.1 ∧ oldEdge s t
  | _, _ => False

variable {I : Type*} {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

include he in
/-- Internal labels at the two ends of a wire determine each other. -/
theorem internal_iff (e : E) (d : Σ j, (T j).Wire) (b : Bool) :
    readEnd hv e false = .inl (d, false) ↔ readEnd hv e b = .inl (d, b) := by
  cases b with
  | false => rfl
  | true =>
    have h := he e
    cases ht : readEnd hv e false with
    | inl t =>
      obtain ⟨a, c⟩ := t
      cases hh : readEnd hv e true with
      | inl q =>
        obtain ⟨a', c'⟩ := q
        simp only [ht, hh, PairTest] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
      | inr q => simp [ht, hh, PairTest] at h
    | inr t =>
      cases hh : readEnd hv e true <;> simp_all [PairTest]

/-- The vertices advertising a given record/list index, grouped by role. -/
abbrev TaggedVertex (j : J) := (w : (T j).Role) × {v : V // z v = ⟨j, w⟩}

/-- The actual internal wires advertising the prescribed index, grouped by
internal wire name. -/
abbrev TaggedWire (j : J) := (d : (T j).Wire) ×
  {e : E // readEnd hv e false = .inl (⟨j, d⟩, false)}

include he in
theorem tagged_incidence {j : J} (a : TaggedWire hv j) (b : Bool) :
    z (H.vertex a.2.val b) = ⟨j, (T j).graph.vertex a.1 b⟩ := by
  rw [← owner_readEnd hv, (internal_iff hv he _ _ b).mp a.2.property]
  rfl

/-- The graph on all vertices advertising the same record and list index,
retaining precisely wires recognized as internal. -/
def internalGraph (j : J) : PortGraph (TaggedVertex (T := T) (z := z) j) (TaggedWire hv j) where
  tail a := ⟨_, H.tail a.2.val, tagged_incidence hv he a false⟩
  head a := ⟨_, H.head a.2.val, tagged_incidence hv he a true⟩

theorem tagged_vertex {j : J} (a : TaggedWire hv j) (b : Bool) :
    (internalGraph hv he j).vertex a b =
      ⟨(T j).graph.vertex a.1 b, H.vertex a.2.val b, tagged_incidence hv he a b⟩ := by
  cases b <;> rfl

theorem taggedVertex_ext {j : J} {x y : TaggedVertex (T := T) (z := z) j}
    (h : x.2.val = y.2.val) : x = y := by
  obtain ⟨a, v, ha⟩ := x
  obtain ⟨b, w, hb⟩ := y
  obtain rfl : v = w := h
  obtain rfl : a = b := Sigma.mk.inj_iff.mp (ha.symm.trans hb) |>.2 |> eq_of_heq
  rfl

/-- The vertex slot test supplies all the lifts required by the local tree
cover. No assumption on the global components of the decorated graph enters. -/
def covering (j : J) : Covering (internalGraph hv he j) (T j).graph where
  vertexName x := x.1
  edgeName a := a.1
  incidence a b := by rw [tagged_vertex]
  lift d b x hx := by
    obtain ⟨w, v, hz⟩ := x
    change w = _ at hx
    subst w
    let target : RolePort T (z v) := ⟨.inl (⟨j,d⟩, b), hz.symm⟩
    obtain ⟨p, hp⟩ := (readPort_bijective hv v).2 target
    change readPort hv p = target at hp
    have hb : p.val.2 = b := by
      rw [← (readPort_spec hv p).2, hp]
      rfl
    have hc : readEnd hv p.val.1 b = .inl (⟨j,d⟩, b) := by
      exact (congrArg (readEnd hv p.val.1) hb.symm).trans ((readEnd_at hv p).trans
        (congrArg Subtype.val hp))
    let a : TaggedWire hv j := ⟨d, p.val.1, (internal_iff hv he _ _ b).mpr hc⟩
    refine ⟨a, ⟨taggedVertex_ext ?_, rfl⟩, ?_⟩
    · rw [tagged_vertex]
      exact hb ▸ p.property
    · rintro ⟨d', e, ht⟩ ⟨h₁, h₂⟩
      change d' = d at h₂
      subst d'
      rw [tagged_vertex] at h₁
      have hve : H.vertex e b = v := congrArg (fun x => x.2.val) h₁
      let q : H.Port v := ⟨(e,b), hve⟩
      have hq : readPort hv q = target := Subtype.ext
        ((readEnd_at hv q).symm.trans ((internal_iff hv he e _ b).mp ht))
      have eqp := (readPort_bijective hv v).1 (hq.trans hp.symm)
      have eqe : e = p.val.1 := congrArg (fun k : H.Port v => k.val.1) eqp
      subst e
      rfl

/-- Every internal component contains exactly one copy of every role and
internal wire in its selected tree. -/
theorem component_bijections {j : J} (v : TaggedVertex (T := T) (z := z) j) :
    Function.Bijective (fun x : (internalGraph hv he j).ComponentVertex v => x.val.1) ∧
    Function.Bijective (fun a : (internalGraph hv he j).ComponentEdge v => a.val.1) :=
  (covering hv he j).bijective_component_names_of_tree (T j).tree v

/-- A copy of a template is indexed by the actual vertex carrying its root
role. This distinguishes disconnected uses of the very same record and index. -/
abbrev Copies (z : V → Σ j, (T j).Role) := (j : J) × {v : V // z v = ⟨j, (T j).root⟩}

theorem walk_symm {A B : Type*} {G : PortGraph A B} {x y : A}
    (h : Relation.ReflTransGen G.Adj x y) : Relation.ReflTransGen G.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨e, b, ha, hb⟩ := hadj
    exact (Relation.ReflTransGen.single ⟨e, !b, hb, by simpa using ha⟩).trans ih

abbrev Root (j : J) := {v : V // z v = ⟨j, (T j).root⟩}

abbrev atRoot {j : J} (r : Root (z := z) j) : TaggedVertex (z := z) j :=
  ⟨(T j).root, r⟩

theorem uniqueRoot {j : J} (v : TaggedVertex (z := z) j) :
    ∃! r : Root (z := z) j, Relation.ReflTransGen (internalGraph hv he j).Adj v (atRoot r) := by
  let G := internalGraph hv he j
  have h := (component_bijections hv he v).1
  obtain ⟨⟨⟨w, x, hx⟩, hr⟩, hw⟩ := h.2 (T j).root
  change w = (T j).root at hw
  subst w
  refine ⟨⟨x,hx⟩, hr, fun r' hr' => ?_⟩
  have eqv := h.1 (a₁ := (⟨atRoot r', hr'⟩ : G.ComponentVertex v))
    (a₂ := ⟨atRoot ⟨x,hx⟩, hr⟩) rfl
  exact Subtype.ext (congrArg (fun u => u.val.2.val) eqv)

def rootOf {j : J} (x : TaggedVertex (z := z) j) : Root (z := z) j :=
  (uniqueRoot hv he x).choose

theorem rootOf_iff {j : J} (x : TaggedVertex (z := z) j) (r : Root (z := z) j) :
    rootOf hv he x = r ↔ Relation.ReflTransGen (internalGraph hv he j).Adj (atRoot r) x := by
  constructor
  · rintro rfl
    exact walk_symm (uniqueRoot hv he x).choose_spec.1
  · intro h
    exact ((uniqueRoot hv he x).choose_spec.2 r (walk_symm h)).symm

theorem rootOf_eq_of_walk {j : J} {x y : TaggedVertex (z := z) j}
    (h : Relation.ReflTransGen (internalGraph hv he j).Adj x y) : rootOf hv he y = rootOf hv he x :=
  (rootOf_iff hv he _ _).mpr (((rootOf_iff hv he x _).mp rfl).trans h)

/-- Within one tag, the root copy together with a role is a complete coordinate
for an actual vertex. -/
def tagVertexEquiv (j : J) :
    TaggedVertex (z := z) j ≃ Root (z := z) j × (T j).Role :=
  Equiv.ofBijective (fun x => (rootOf hv he x, x.1)) <| by
    constructor
    · intro x y h
      let r := rootOf hv he x
      have hx := (rootOf_iff hv he x r).mp rfl
      have hy := (rootOf_iff hv he y r).mp (congrArg Prod.fst h).symm
      have hi := (component_bijections hv he (atRoot r)).1.1
        (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (congrArg Prod.snd h)
      exact congrArg Subtype.val hi
    · rintro ⟨r,w⟩
      obtain ⟨⟨v, hr⟩, hw⟩ := (component_bijections hv he (atRoot r)).1.2 w
      exact ⟨v, Prod.ext ((rootOf_iff hv he _ _).mpr hr) hw⟩

def tagWireEquiv (j : J) :
    TaggedWire hv j ≃ Root (z := z) j × (T j).Wire :=
  let G := internalGraph hv he j
  Equiv.ofBijective (fun e => (rootOf hv he (G.tail e), e.1)) <| by
    constructor
    · intro e f h
      let r := rootOf hv he (G.tail e)
      have hx := (rootOf_iff hv he (G.tail e) r).mp rfl
      have hy := (rootOf_iff hv he (G.tail f) r).mp (congrArg Prod.fst h).symm
      have hi := (component_bijections hv he (atRoot r)).2.1
        (a₁ := ⟨e, hx⟩) (a₂ := ⟨f, hy⟩) (congrArg Prod.snd h)
      exact congrArg Subtype.val hi
    · rintro ⟨r,w⟩
      obtain ⟨⟨a, hr⟩, hw⟩ := (component_bijections hv he (atRoot r)).2.2 w
      exact ⟨a, Prod.ext ((rootOf_iff hv he _ _).mpr hr) hw⟩

def groupCopies {F : J → Type*} :
    ((j : J) × (Root (z := z) j × F j)) ≃ ((c : Copies (T := T) z) × F c.1) where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def allTaggedVertices : ((j : J) × TaggedVertex (z := z) j) ≃ V :=
  Equiv.ofBijective (fun x => x.2.2.val) <| by
    constructor
    · rintro ⟨j,w,v,hv'⟩ ⟨k,t,u,hu⟩ h
      change v = u at h
      subst u
      cases hv'.symm.trans hu
      rfl
    · intro v
      exact ⟨⟨(z v).1, (z v).2, v, rfl⟩, rfl⟩

/-- Vertex coordinates in disjoint copies of the selected replacement trees. -/
def vertexEquiv : V ≃ ((c : Copies (T := T) z) × (T c.1).Role) :=
  allTaggedVertices.symm.trans ((Equiv.sigmaCongrRight (tagVertexEquiv hv he)).trans groupCopies)

theorem vertexEquiv_tagged {j : J} (x : TaggedVertex (z := z) j) :
    vertexEquiv hv he x.2.val = ⟨⟨j, rootOf hv he x⟩, x.1⟩ := by
  change vertexEquiv hv he (allTaggedVertices (z := z) ⟨j,x⟩) = _
  simp only [vertexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The patch tag and role read from the decoded vertex are exactly the advertised ones. -/
theorem vertexEquiv_role (v : V) :
    (⟨(vertexEquiv hv he v).1.1, (vertexEquiv hv he v).2⟩ : Σ j, (T j).Role) = z v := by
  rw [vertexEquiv_tagged hv he (⟨(z v).2,v,rfl⟩ : TaggedVertex (z := z) (z v).1)]

abbrev InsideEdge := {e : E // ∃ d, readEnd hv e false = .inl (d, false)}

abbrev OutsideEdge := {e : E // ∃ s, readEnd hv e false = .inr s}

def allTaggedWires : ((j : J) × TaggedWire hv j) ≃ InsideEdge hv :=
  Equiv.ofBijective (fun x => ⟨x.2.2.val, ⟨⟨x.1,x.2.1⟩, x.2.2.property⟩⟩) <| by
    constructor
    · rintro ⟨j,d,e,ha⟩ ⟨k,f,u,hb⟩ h
      have eqe : e = u := congrArg Subtype.val h
      subst u
      have eqd := congrArg Prod.fst (Sum.inl.inj (ha.symm.trans hb))
      cases eqd
      rfl
    · rintro ⟨e, ⟨⟨j,d⟩, hd⟩⟩
      exact ⟨⟨j, d, e, hd⟩, rfl⟩

/-- Wire coordinates in the same disjoint family of copies. -/
def wireEquiv : InsideEdge hv ≃ ((c : Copies (T := T) z) × (T c.1).Wire) :=
  (allTaggedWires hv).symm.trans ((Equiv.sigmaCongrRight (tagWireEquiv hv he)).trans groupCopies)

theorem wireEquiv_tagged {j : J} (a : TaggedWire hv j) :
    wireEquiv hv he (allTaggedWires hv ⟨j,a⟩) =
      ⟨⟨j, rootOf hv he ((internalGraph hv he j).tail a)⟩,a.1⟩ := by
  simp only [wireEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Forgetting the copy of an internal wire gives the wire name and side
prescribed by the actual vertex role. -/
theorem readEnd_wire (e : InsideEdge hv) (b : Bool) :
    readEnd hv e.val b = .inl (⟨(wireEquiv hv he e).1.1, (wireEquiv hv he e).2⟩, b) := by
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedWires hv).surjective e
  rw [wireEquiv_tagged]
  exact (internal_iff hv he _ _ b).mp a.2.property

/-- Internal vertex and wire coordinates preserve both endpoint incidences. -/
theorem wire_incidence (e : InsideEdge hv) (b : Bool) :
    vertexEquiv hv he (H.vertex e.val b) =
      ⟨(wireEquiv hv he e).1, (T _).graph.vertex (wireEquiv hv he e).2 b⟩ := by
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedWires hv).surjective e
  let G := internalGraph hv he j
  have hw : rootOf hv he (G.vertex a b) = rootOf hv he (G.tail a) := by
    apply rootOf_eq_of_walk
    cases b with
    | false => exact .refl
    | true => exact .single ⟨a, false, rfl, rfl⟩
  have hv' := vertexEquiv_tagged hv he (G.vertex a b)
  rw [hw] at hv'
  rw [show G.vertex a b = _ from tagged_vertex hv he a b] at hv'
  rw [wireEquiv_tagged]
  exact hv'


/-- Every actual wire is classified exactly once by its tail role. -/
def edgePartition : OutsideEdge hv ⊕ InsideEdge hv ≃ E :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) <| by
    have disj {e : E} (ha : ∃ s, readEnd hv e false = .inr s)
        (hb : ∃ d, readEnd hv e false = .inl (d,false)) : False := by
      obtain ⟨s,hs⟩ := ha
      obtain ⟨d,hd⟩ := hb
      simp [hs] at hd
    constructor
    · rintro (⟨e,ha⟩ | ⟨e,ha⟩) (⟨u,hb⟩ | ⟨u,hb⟩) h <;>
        change e = u at h <;> subst u
      · rfl
      · exact (disj ha hb).elim
      · exact (disj hb ha).elim
      · rfl
    · intro e
      cases h : readEnd hv e false with
      | inl p =>
        obtain ⟨d,b⟩ := p
        have hd := (readPort_spec hv (⟨(e,false),rfl⟩ : H.Port (H.tail e))).2
        change side T (readEnd hv e false) = false at hd
        rw [h] at hd
        change b = false at hd
        subst b
        exact ⟨.inr ⟨e, d, h⟩, rfl⟩
      | inr s => exact ⟨.inl ⟨e, s, h⟩, rfl⟩

include he in
theorem external_iff (e : E) (b : Bool) :
    (∃ s, readEnd hv e false = .inr s) ↔ ∃ s, readEnd hv e b = .inr s := by
  cases b with
  | false => rfl
  | true =>
    have h := he e
    cases ht : readEnd hv e false <;> cases hh : readEnd hv e true <;> simp_all [PairTest]

abbrev TaggedStub (j : J) := (s : (T j).Stub) ×
  {p : E × Bool // readEnd hv p.1 p.2 = .inr ⟨j,s⟩}

def taggedStubVertex {j : J} (a : TaggedStub hv j) : TaggedVertex (z := z) j :=
  ⟨(T j).attach a.1, H.vertex a.2.val.1 a.2.val.2, by
    rw [← owner_readEnd hv, a.2.property]
    rfl⟩

theorem dart_injective_at {p q : E × Bool}
    (h : H.vertex p.1 p.2 = H.vertex q.1 q.2) (hc : readEnd hv p.1 p.2 = readEnd hv q.1 q.2) :
    p = q := by
  let u : H.Port (H.vertex q.1 q.2) := ⟨p, h⟩
  let w : H.Port (H.vertex q.1 q.2) := ⟨q, rfl⟩
  have heq : readPort hv u = readPort hv w := Subtype.ext
    (((readEnd_at hv u).symm.trans hc).trans (readEnd_at hv w))
  exact congrArg Subtype.val ((readPort_bijective hv _).1 heq)

def tagStubEquiv (j : J) :
    TaggedStub hv j ≃ Root (z := z) j × (T j).Stub :=
  Equiv.ofBijective (fun a => (rootOf hv he (taggedStubVertex hv a), a.1)) <| by
    constructor
    · rintro ⟨s,p,hp⟩ ⟨t,q,hq⟩ h
      have hst : s = t := congrArg Prod.snd h
      subst t
      let x : TaggedStub hv j := ⟨s,p,hp⟩
      let y : TaggedStub hv j := ⟨s,q,hq⟩
      have hroots : rootOf hv he (taggedStubVertex hv x) = rootOf hv he (taggedStubVertex hv y) :=
        congrArg Prod.fst h
      have hxy : taggedStubVertex hv x = taggedStubVertex hv y :=
        (tagVertexEquiv hv he j).injective (Prod.ext hroots rfl)
      have eqp := dart_injective_at hv (congrArg (fun a => a.2.val) hxy) (hp.trans hq.symm)
      subst q
      rfl
    · rintro ⟨r,s⟩
      obtain ⟨⟨w,v,hz⟩, h⟩ := (tagVertexEquiv hv he j).surjective (r,(T j).attach s)
      have hw : w = (T j).attach s := congrArg Prod.snd h
      subst w
      let u : RolePort T (z v) := ⟨.inr ⟨j,s⟩, hz.symm⟩
      obtain ⟨p, hp⟩ := (readPort_bijective hv v).2 u
      have hc := (readEnd_at hv p).trans (congrArg Subtype.val hp)
      let a : TaggedStub hv j := ⟨s,p.val,hc⟩
      have ha : taggedStubVertex hv a = ⟨(T j).attach s, v, hz⟩ := taggedVertex_ext p.property
      exact ⟨a, Prod.ext ((congrArg (rootOf hv he) ha).trans (congrArg Prod.fst h)) rfl⟩

def allTaggedStubs : ((j : J) × TaggedStub hv j) ≃ (OutsideEdge hv × Bool) :=
  Equiv.ofBijective
    (fun x => (⟨x.2.2.val.1, (external_iff hv he _ _).mpr ⟨⟨x.1,x.2.1⟩, x.2.2.property⟩⟩,
      x.2.2.val.2)) <| by
    constructor
    · rintro ⟨j,s,⟨e,b⟩,ha⟩ ⟨k,t,⟨f,c⟩,hb⟩ h
      have hef : e = f := congrArg (fun p => p.1.val) h
      have hbc : b = c := congrArg Prod.snd h
      subst f
      subst c
      cases Sum.inr.inj (ha.symm.trans hb)
      rfl
    · rintro ⟨⟨e,h⟩,b⟩
      obtain ⟨⟨j,s⟩, hs⟩ := (external_iff hv he e b).mp h
      exact ⟨⟨j,s,(e,b),hs⟩, rfl⟩

/-- The two ends of all exterior wires are exactly the old stubs, one of
each in each reconstructed copy. -/
def endsEquiv : OutsideEdge hv × Bool ≃ ((c : Copies (T := T) z) × (T c.1).Stub) :=
  (allTaggedStubs hv he).symm.trans ((Equiv.sigmaCongrRight (tagStubEquiv hv he)).trans groupCopies)

theorem endsEquiv_tagged {j : J} (a : TaggedStub hv j) :
    endsEquiv hv he (allTaggedStubs hv he ⟨j,a⟩) =
      ⟨⟨j, rootOf hv he (taggedStubVertex hv a)⟩, a.1⟩ := by
  simp only [endsEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The incidence of an actual exterior wire is the attachment of its old
stub in the decoded copy. -/
theorem stub_incidence (e : OutsideEdge hv) (b : Bool) :
    vertexEquiv hv he (H.vertex e.val b) =
      ⟨(endsEquiv hv he (e,b)).1, (T _).attach (endsEquiv hv he (e,b)).2⟩ := by
  generalize h : (e,b) = p
  change vertexEquiv hv he (H.vertex (e,b).1.val (e,b).2) = _
  rw [h]
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedStubs hv he).surjective p
  rw [endsEquiv_tagged]
  exact vertexEquiv_tagged hv he (taggedStubVertex hv a)

/-- Erasing the copy coordinate recovers the actual advertised stub. -/
theorem readEnd_stub (e : OutsideEdge hv) (b : Bool) :
    readEnd hv e.val b = .inr ⟨(endsEquiv hv he (e,b)).1.1, (endsEquiv hv he (e,b)).2⟩ := by
  generalize h : (e,b) = p
  change readEnd hv (e,b).1.val (e,b).2 = _
  rw [h]
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedStubs hv he).surjective p
  rw [endsEquiv_tagged]
  exact a.2.property

/-- Each recovered stub has the saved direction of the old port. -/
theorem stub_direction (e : OutsideEdge hv) (b : Bool) :
    (T (endsEquiv hv he (e,b)).1.1).direction (endsEquiv hv he (e,b)).2 = b := by
  have hd := (readPort_spec hv (⟨(e.val,b),rfl⟩ : H.Port (H.vertex e.val b))).2
  change side T (readEnd hv e.val b) = b at hd
  rwa [readEnd_stub hv he] at hd

/-- The actual edge tests certify distinct patch identifiers and the old
edge predicate on the paired stubs. -/
theorem stub_tests (e : OutsideEdge hv) :
    patchId (endsEquiv hv he (e,false)).1.1 ≠ patchId (endsEquiv hv he (e,true)).1.1 ∧
    oldEdge ⟨(endsEquiv hv he (e,false)).1.1,(endsEquiv hv he (e,false)).2⟩
      ⟨(endsEquiv hv he (e,true)).1.1,(endsEquiv hv he (e,true)).2⟩ := by
  have h := he e.val
  rw [readEnd_stub hv he e false, readEnd_stub hv he e true] at h
  exact h

/-- The fixed port number of a prescribed template end. -/
def endNumber (slot : Numbering T) (u : End T) : Fin 4 := slot _ ⟨u, rfl⟩

theorem number_rolePort {a : Σ j, (T j).Role} (u : RolePort T a) :
    endNumber slot u.val = slot a u := by
  obtain ⟨u,rfl⟩ := u
  rfl

theorem number_readEnd (e : E) (b : Bool) :
    endNumber slot (readEnd hv e b) =
      num (H.vertex e b) ⟨(e,b),rfl⟩ :=
  (number_rolePort (readPort hv (⟨(e,b),rfl⟩ : H.Port (H.vertex e b)))).trans
    (readPort_spec hv _).1

end ReplacementTemplate
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementEncoder
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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
variable {O J : Type u} {T : J → ReplacementTemplate.{u,u,u}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

/-- The open combinatorial piece associated to a tree template. -/
def piece (t : ReplacementTemplate.{u,u,u}) [Fintype t.Role] [Fintype t.Wire] : OpenPiece t.Stub where
  Vertex := t.Role
  Edge := t.Wire
  graph := t.graph
  attach := t.attach

namespace Forward

variable (tag : O ↪ J) (C : StubPairing (fun i => (T (tag i)).Stub))

abbrev pieces (i : O) := piece (T (tag i))

abbrev graph := C.assemble (pieces (T := T) tag)

/-- The forward decoration retains the list index inside the tag, while
erasing the separate occurrence coordinate. -/
def label (v : StubPairing.Vertex (pieces (T := T) tag)) : Σ j, (T j).Role :=
  ⟨tag v.1,v.2⟩

/-- The tree dart or old stub named by an assembled dart. -/
def namedEnd : C.Edge (pieces (T := T) tag) × Bool → End T
  | (.inl e,b) => .inr (liftTag tag _ (C.ends (e,b)))
  | (.inr q,b) => .inl (liftTag tag _ q,b)

theorem namedEnd_inj : Function.Injective (namedEnd tag C) := by
  rintro ⟨(e | d), b⟩ ⟨(f | a), c⟩ h
  · have h' := C.ends.injective ((liftTag tag _).injective (Sum.inr.inj h))
    cases h'
    rfl
  · simp [namedEnd] at h
  · simp [namedEnd] at h
  · have hd : d = a := (liftTag tag _).injective (congrArg Prod.fst (Sum.inl.inj h))
    have hb : b = c := congrArg Prod.snd (Sum.inl.inj h)
    cases hd
    cases hb
    rfl

theorem namedEnd_owner (q : C.Edge (pieces (T := T) tag) × Bool) :
    owner T (namedEnd tag C q) = label tag ((graph tag C).vertex q.1 q.2) := by
  rcases q with ⟨(e | ⟨i,d⟩), b⟩ <;> cases b <;> rfl

/-- The map to template ends from the ports at an assembled vertex. -/
def portRole (v : StubPairing.Vertex (pieces (T := T) tag)) :
    (graph tag C).Port v ↪ RolePort T (label tag v) where
  toFun p := ⟨namedEnd tag C p.val,
    (namedEnd_owner tag C p.val).trans (congrArg (label tag) p.property)⟩
  inj' _ _ h := Subtype.ext (namedEnd_inj tag C (congrArg Subtype.val h))

theorem portRole_surj (v : StubPairing.Vertex (pieces (T := T) tag)) :
    Function.Surjective (portRole tag C v) := by
  obtain ⟨i,w⟩ := v
  rintro ⟨(⟨⟨j,d⟩,b⟩ | ⟨j,s⟩), h⟩
  · change (⟨j, (T j).graph.vertex d b⟩ : Σ j, (T j).Role) = ⟨tag i,w⟩ at h
    obtain rfl : j = tag i := congrArg Sigma.fst h
    have hw : (T (tag i)).graph.vertex d b = w := (Sigma.mk.inj_iff.mp h).2.eq
    exact ⟨⟨(.inr ⟨i,d⟩,b), (C.vertex_internal (pieces (T := T) tag) i d b).trans (congrArg (Sigma.mk i) hw)⟩, rfl⟩
  · change (⟨j, (T j).attach s⟩ : Σ j, (T j).Role) = ⟨tag i,w⟩ at h
    obtain rfl : j = tag i := congrArg Sigma.fst h
    have hw : (T (tag i)).attach s = w := (Sigma.mk.inj_iff.mp h).2.eq
    let q := C.ends.symm ⟨i,s⟩
    have hq : C.ends (q.1,q.2) = ⟨i,s⟩ := C.ends.apply_symm_apply _
    have hport : (graph tag C).vertex (.inl q.1) q.2 = ⟨i,w⟩ := by
      rw [StubPairing.vertex_exterior]
      unfold StubPairing.outside
      rw [hq]
      exact congrArg (Sigma.mk i) hw
    refine ⟨⟨(.inl q.1,q.2),hport⟩, Subtype.ext ?_⟩
    change Sum.inr (liftTag tag (fun j => (T j).Stub) (C.ends (q.1,q.2))) = _
    rw [hq]
    rfl

variable (slot : Numbering T)

/-- The numbered slots on the assembled vertices read the slots of the
underlying numbered tree role. -/
def numbering : (graph tag C).FourPortNumbering :=
  fun v => (portRole tag C v).trans (slot _)

variable (orient : ∀ (e : C.Wire) (b : Bool),
  (T (tag (C.ends (e,b)).1)).direction (C.ends (e,b)).2 = b)

include orient in
theorem namedEnd_side (q : C.Edge (pieces (T := T) tag) × Bool) :
    side T (namedEnd tag C q) = q.2 := by
  rcases q with ⟨(e | ⟨i,d⟩), b⟩
  · exact orient e b
  · rfl

include orient in
/-- Every actual slot with its direction, and every prescribed slot, pass
the fixed-tree vertex test. -/
theorem vertexTests (v) : VertexTest T (numbering tag C slot) slot (label tag) v := by
  intro i b
  constructor
  · rintro ⟨p,ha,hb⟩
    exact ⟨portRole tag C v p, ha, (namedEnd_side tag C orient p.val).trans hb⟩
  · rintro ⟨s,ha,hb⟩
    obtain ⟨p,rfl⟩ := portRole_surj tag C v s
    exact ⟨p, ha, (namedEnd_side tag C orient p.val).symm.trans hb⟩

/-- Reading the forward decoration as the decoder does recovers the named
end actually used to define the wiring. -/
theorem readEnd_eq (q : C.Edge (pieces (T := T) tag) × Bool) :
    readEnd (vertexTests tag C slot orient) q.1 q.2 = namedEnd tag C q := by
  let p : (graph tag C).Port ((graph tag C).vertex q.1 q.2) := ⟨q,rfl⟩
  exact congrArg Subtype.val ((slot _).injective
    (readPort_spec (vertexTests tag C slot orient) p).1)

variable {I : Type*} (patchId : J → I) (old : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop)
  (distinct : Function.Injective (patchId ∘ tag))
  (old_pass : ∀ e : C.Wire, old (liftTag tag _ (C.ends (e,false))) (liftTag tag _ (C.ends (e,true))))

include distinct old_pass in
/-- On an internal wire both endpoints read the same record, index and wire.
On an exterior wire the saved old pair passes the boundary tests. -/
theorem edgeTests (e : C.Edge (pieces (T := T) tag)) :
    PairTest patchId old (readEnd (vertexTests tag C slot orient) e false)
      (readEnd (vertexTests tag C slot orient) e true) := by
  rw [readEnd_eq tag C slot orient (e,false), readEnd_eq tag C slot orient (e,true)]
  cases e with
  | inl e => exact ⟨fun h => C.cross e (distinct h), old_pass e⟩
  | inr a => exact ⟨rfl,rfl,rfl⟩

/-- The decoder indices recover the occurrences by taking the actual vertex
carrying the designated root role of that tree. -/
def occurrences : O ≃ Copies (label (T := T) tag) where
  toFun i := ⟨tag i, ⟨i, (T (tag i)).root⟩, rfl⟩
  invFun c := c.2.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j,⟨i,w⟩,h⟩
    change (⟨tag i,w⟩ : Σ j, (T j).Role) = ⟨j,(T j).root⟩ at h
    obtain rfl : j = tag i := (congrArg Sigma.fst h).symm
    obtain rfl : w = (T (tag i)).root := (Sigma.mk.inj_iff.mp h).2.eq
    rfl

def copyTags : Copies (label (T := T) tag) ↪ J :=
  ⟨Sigma.fst, by
    intro c d h
    obtain ⟨i,rfl⟩ := (occurrences (T := T) tag).surjective c
    obtain ⟨k,rfl⟩ := (occurrences (T := T) tag).surjective d
    exact congrArg (occurrences (T := T) tag) (tag.injective h)⟩

local notation "validV" => vertexTests tag C slot orient
local notation "validE" => edgeTests tag C slot orient patchId old distinct old_pass

/-- The classified outside wires are the very wires of the given pairing. -/
def exterior : C.Wire ≃ OutsideEdge validV :=
  Equiv.ofBijective (fun e => ⟨.inl e, _, readEnd_eq tag C slot orient (.inl e,false)⟩) <| by
    constructor
    · intro e f h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨(e | a),hs⟩
      · exact ⟨e,rfl⟩
      · obtain ⟨s,h⟩ := hs
        rw [readEnd_eq tag C slot orient (.inr a,false)] at h
        contradiction

/-- Decoding a paired endpoint preserves its original old stub, occurrence,
patch record and chosen list index. Thus the boundary pairings agree under
the explicit occurrence and exterior-wire equivalences. -/
theorem ends_roundTrip (e : C.Wire) (b : Bool) :
    endsEquiv validV validE (exterior tag C slot orient e,b) =
      ⟨occurrences tag (C.ends (e,b)).1, (C.ends (e,b)).2⟩ := by
  apply (liftTag (copyTags tag) (fun j => (T j).Stub)).injective
  apply Sum.inr.inj (α := (Σ j, (T j).Wire) × Bool)
  exact (readEnd_stub validV validE (exterior tag C slot orient e) b).symm.trans
    (readEnd_eq tag C slot orient (.inl e,b))

end Forward
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_TrivalentOpenShape
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port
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

/-- Owner of an interior or boundary dart. -/
def endOwner (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) : t.TreeEnd → t.Role
  | .inl (w,b) => t.internalGraph.vertex w b
  | .inr s => t.attach h s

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

@[simp] theorem owner_openOutputEnd (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (v : t.Role) : t.endOwner h (t.openOutputEnd v) = v := by
  unfold openOutputEnd
  split
  · apply Subtype.ext; exact ‹_ = []›.symm
  · rfl

@[simp] theorem owner_openChildEnd (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (v : t.Role) (b : Bool) : t.endOwner h (t.openChildEnd v b) = v := by
  unfold openChildEnd
  split <;> apply Subtype.ext <;> exact List.dropLast_concat

@[simp] theorem position_openOutputEnd (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (v : t.Role) : t.endPosition h (t.openOutputEnd v) = none := by
  unfold openOutputEnd
  split <;> rfl

@[simp] theorem position_openChildEnd (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (v : t.Role) (b : Bool) : t.endPosition h (t.openChildEnd v b) = some b := by
  unfold openChildEnd
  split <;> apply congrArg some <;> exact List.getLast_append_singleton _

/-- Exactly one dart of every position occurs at each branch, including the root. -/
def treeEndEquiv (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) :
    t.TreeEnd ≃ t.Role × Option Bool where
  toFun e := (t.endOwner h e, t.endPosition h e)
  invFun x := match x.2 with
    | none => t.openOutputEnd x.1
    | some b => t.openChildEnd x.1 b
  right_inv := by rintro ⟨v, _ | b⟩ <;> simp
  left_inv := by
    rintro (⟨w,_|_⟩ | (_ | p))
    · simp [endPosition, endOwner, internalGraph, PortGraph.vertex, openOutputEnd, w.property]
    · have he := List.dropLast_concat_getLast w.property
      simp only [endPosition, endOwner, internalGraph, PortGraph.vertex, openChildEnd, he, w.val.property, ↓reduceDIte]
    · simp [endPosition, endOwner, attach, openOutputEnd]
    · have he := List.dropLast_concat_getLast (t.leaf_nonempty h p)
      simp only [endPosition, endOwner, attach, openChildEnd, he, t.leaf_not_branch p.property, ↓reduceDIte]

/-- The same darts, indexed locally at a fixed table. -/
def openDartEquiv (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) (v : t.Role) :
    t.internalGraph.Port v ⊕ {s : t.Stub // t.attach h s = v} ≃
      {e : t.TreeEnd // t.endOwner h e = v} where
  toFun := Sum.elim (fun p => ⟨.inl p.val,p.property⟩) (fun s => ⟨.inr s.val,s.property⟩)
  invFun
    | ⟨.inl p,hp⟩ => .inl ⟨p,hp⟩
    | ⟨.inr s,hs⟩ => .inr ⟨s,hs⟩
  left_inv := by rintro (p | s) <;> rfl
  right_inv := by rintro ⟨(p | s),hp⟩ <;> rfl

/-- The local table has exactly the three ordered positions at every role. -/
def openSlotEquiv (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) (v : t.Role) :
    t.internalGraph.Port v ⊕ {s : t.Stub // t.attach h s = v} ≃ Fin 3 :=
  (t.openDartEquiv h v).trans <| (Equiv.ofBijective (fun e => t.endPosition h e.val) (by
    constructor
    · rintro ⟨a,ha⟩ ⟨b,hb⟩ hab
      exact Subtype.ext ((t.treeEndEquiv h).injective (Prod.ext (ha.trans hb.symm) hab))
    · intro pos
      let e := (t.treeEndEquiv h).symm (v, pos)
      have he : (t.endOwner h e, t.endPosition h e) = (v,pos) := (t.treeEndEquiv h).apply_symm_apply _
      exact ⟨⟨e,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩)).trans slotOfPosition

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_TrivalentContour
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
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

open Equiv HyperbolicObstruction.PictureSwitch
open scoped Classical

variable {F V D : Type*} {d : V → ℕ} {q : ℕ}

/-- Vertex rotation on the actual internal ports and stubs. -/
def positiveTurn (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Perm t.TreeEnd :=
  (t.treeEndEquiv h).trans (((Equiv.refl t.Role).prodCongr positivePosition).trans (t.treeEndEquiv h).symm)

/-- Crossing a retained wire interchanges its two darts and fixes the stubs. -/
def internalPairing (t : TrivalentTree F d q) : Perm t.TreeEnd where
  toFun | .inl (w,b) => .inl (w,!b) | .inr s => .inr s
  invFun | .inl (w,b) => .inl (w,!b) | .inr s => .inr s
  left_inv := by rintro (⟨w, _ | _⟩ | s) <;> rfl
  right_inv := by rintro (⟨w, _ | _⟩ | s) <;> rfl

/-- At a stub the walk turns, while at an internal port it first crosses the wire. -/
def diskTurn (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Perm t.TreeEnd :=
  t.positiveTurn h * t.internalPairing

/-- Visit both input slots, traversing each child before returning through the output. -/
def body : {q : ℕ} → TrivalentTree F d q → Slots D → List D
  | _, .port _, _ => []
  | _, .branch _ l r, f =>
    f [] (some false) :: (body l (descend f false) ++
      f [] (some true) :: (body r (descend f true) ++ [f [] none]))

def atEnd (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) : Slots t.TreeEnd :=
  fun p pos => if hp : p ∈ t.branchAddresses then (t.treeEndEquiv h).symm (⟨p,hp⟩,pos) else .inr none

theorem atEnd_valid (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (a : Option Bool) :
    t.atEnd h p.val a = (t.treeEndEquiv h).symm (p,a) := by simp [atEnd,p.property]

theorem pair_pos (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h p.val (some b)) = t.atEnd h (p.val ++ [b]) none := by
  simp only [atEnd, p.property, hc, ↓reduceDIte, treeEndEquiv]
  simp [openOutputEnd,openChildEnd,hc,internalPairing]

theorem pair_leaf (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∉ t.branchAddresses) :
    t.internalPairing (t.atEnd h p.val (some b)) = t.atEnd h p.val (some b) := by
  simp only [atEnd, p.property, ↓reduceDIte, treeEndEquiv]
  simp [openChildEnd,hc,internalPairing]

theorem turn_pos (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : List Bool) (hp : p ∈ t.branchAddresses) (a : Option Bool) :
    t.positiveTurn h (t.atEnd h p a) = t.atEnd h p (positivePosition a) := by
  simp [atEnd,hp,positiveTurn]

theorem pair_root (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h [] none) = t.atEnd h [] none := by
  simp [atEnd,h,treeEndEquiv,openOutputEnd,internalPairing]

theorem body_length (t : TrivalentTree F d q) (f : Slots D) :
    (body t f).length = 3*t.vertices := by
  induction t generalizing f with
  | port => rfl
  | branch B l r il ir =>
    simp only [body, List.length_cons, List.length_append,List.length_nil,il,ir,vertices]
    omega

theorem mem_body (t : TrivalentTree F d q) (f : Slots D)
    (p : List Bool) (hp : p ∈ t.branchAddresses) (a : Option Bool) : f p a ∈ body t f := by
  induction t generalizing f p with
  | port => simp [branchAddresses] at hp
  | branch B l r il ir =>
    cases p with
    | nil => rcases a with _ | (_ | _) <;> simp [body]
    | cons b p =>
      cases b
      · have h := il (descend f false) p ((left_mem_branchAddresses ..).mp hp)
        simp only [descend] at h
        simp [body,h]
      · have h := ir (descend f true) p ((right_mem_branchAddresses ..).mp hp)
        simp only [descend] at h
        simp [body,h]

/-- The port list begins at the distinguished output. -/
def diskWalk : {q : ℕ} → (t : TrivalentTree F d q) → [] ∈ t.branchAddresses → List t.TreeEnd
  | _, .port _, h => False.elim (by simp [branchAddresses] at h)
  | _, .branch B l r, h =>
    let f := (branch B l r).atEnd h
    f [] none :: f [] (some false) :: (body l (descend f false) ++
      f [] (some true) :: body r (descend f true))

theorem body_perm_walk (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (body t (t.atEnd h)).Perm (diskWalk t h) := by
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    unfold body diskWalk
    simp only [← List.cons_append,← List.append_assoc]
    exact List.perm_append_singleton ..

theorem diskWalk_all (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (e : t.TreeEnd) :
    e ∈ diskWalk t h := by
  let p := t.treeEndEquiv h e
  have he := mem_body t (t.atEnd h) p.1.val p.1.property p.2
  rw [atEnd_valid] at he
  exact (body_perm_walk t h).mem_iff.mp (by simpa [p] using he)

theorem diskWalk_nodup (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (diskWalk t h).Nodup := by
  have hl := (body_perm_walk t h).length_eq
  rw [body_length] at hl
  have hc := Fintype.card_congr (t.treeEndEquiv h)
  rw [Fintype.card_prod,card_role,Fintype.card_option,Fintype.card_bool] at hc
  classical
  refine Multiset.coe_nodup.mp ((Multiset.toFinset_card_eq_card_iff_nodup
    (m := ((diskWalk t h : List t.TreeEnd) : Multiset t.TreeEnd))).mp ?_)
  change (diskWalk t h).toFinset.card = (diskWalk t h).length
  have he : (diskWalk t h).toFinset = Finset.univ := by ext; simp [diskWalk_all]
  rw [he,Finset.card_univ,hc,← hl]; omega

theorem Run.boundary [DecidableEq D] {f : Perm D} {a : D} {xs : List D}
    (r : Run f a xs a) (hn : xs.Nodup) : IsBoundary f xs := by
  refine ⟨hn, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.formPerm_apply_getElem xs hn i hi]
  have h := r.get_next i hi
  by_cases hlt : i+1 < xs.length
  · simpa only [Nat.mod_eq_of_lt hlt,List.getElem_append_left hlt] using h
  · have he : i+1 = xs.length := by omega
    rw [List.getElem_concat_length he] at h
    have hhead : xs[0]'(by omega) = a := by
      cases r with
      | nil => simp at hi
      | cons => rfl
    simpa only [he,Nat.mod_self,hhead] using h

theorem pair_return (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.internalPairing (t.atEnd h (p.val ++ [b]) none) = t.atEnd h p.val (some b) := by
  rw [← t.pair_pos h p b hc]
  generalize t.atEnd h p.val (some b) = e
  rcases e with ⟨w, _ | _⟩ | s <;> rfl

def subslots (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (p : List Bool) :
    Slots t.TreeEnd := fun a => t.atEnd h (p ++ a)

theorem descend_subslots (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) (p) (b) :
    descend (t.subslots h p) b = t.subslots h (p ++ [b]) := by
  funext a
  simp [descend,subslots]

theorem child_run (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) {i : ℕ}
    (u : TrivalentTree F d i) (p : t.Role) (b : Bool)
    (hs : ∀ a, (p.val ++ [b]) ++ a ∈ t.branchAddresses ↔ a ∈ u.branchAddresses) :
    Run (t.diskTurn h) (t.atEnd h p.val (some b))
      (t.atEnd h p.val (some b) :: body u (t.subslots h (p.val ++ [b])))
      (t.atEnd h p.val (positivePosition (some b))) := by
  induction u generalizing p b with
  | port v =>
    apply Run.one
    have hn : p.val ++ [b] ∉ t.branchAddresses := by simpa [branchAddresses] using hs []
    exact (congrArg (t.positiveTurn h) (t.pair_leaf h p b hn)).trans
      (t.turn_pos h p.val p.property (some b))
  | branch B l r il ir =>
    have hn : p.val ++ [b] ∈ t.branchAddresses := by simpa using (hs []).mpr (nil_mem_branchAddresses ..)
    let child : t.Role := ⟨p.val ++ [b],hn⟩
    have descend_left := il child false (fun a => by
      change ((p.val ++ [b]) ++ [false]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (false :: a)).trans (left_mem_branchAddresses ..))
    have descend_right := ir child true (fun a => by
      change ((p.val ++ [b]) ++ [true]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (true :: a)).trans (right_mem_branchAddresses ..))
    have enter : t.diskTurn h (t.atEnd h p.val (some b)) = t.atEnd h child.val (some false) :=
      (congrArg (t.positiveTurn h) (t.pair_pos h p b hn)).trans (t.turn_pos h _ hn none)
    have leave : t.diskTurn h (t.atEnd h child.val none) =
        t.atEnd h p.val (positivePosition (some b)) :=
      (congrArg (t.positiveTurn h) (t.pair_return h p b hn)).trans (t.turn_pos h _ p.property _)
    apply Run.cons
    rw [enter]
    simp only [body, descend_subslots]
    simpa [positivePosition,subslots, child, List.append_assoc] using
      (descend_left.append (descend_right.append (Run.one leave)))

theorem diskWalk_run (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    Run (t.diskTurn h) (t.atEnd h [] none) (diskWalk t h) (t.atEnd h [] none) := by
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    let t := branch B l r
    let root : t.Role := ⟨[],h⟩
    have left := t.child_run h l root false (fun a => left_mem_branchAddresses ..)
    have right := t.child_run h r root true (fun a => right_mem_branchAddresses ..)
    apply Run.cons
    have he : t.diskTurn h (t.atEnd h [] none) = t.atEnd h [] (some false) :=
      (congrArg (t.positiveTurn h) (t.pair_root h)).trans (t.turn_pos h [] h none)
    rw [he]
    change Run (t.diskTurn h) (t.atEnd h [] (some false))
      (t.atEnd h [] (some false) :: (body l (t.subslots h [false]) ++
        t.atEnd h [] (some true) :: body r (t.subslots h [true]))) (t.atEnd h [] none)
    simpa [positivePosition,root] using left.append right

/-- The literal port walk is the positive boundary of the vertex disks and all
internal tree bands. Every port occurs exactly once, including external stubs. -/
theorem diskWalk_isBoundary (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    IsBoundary (t.diskTurn h) (diskWalk t h) :=
  (t.diskWalk_run h).boundary (t.diskWalk_nodup h)

/-- Read only the unpaired darts of the disk, retaining each named stub. -/
def readStub (t : TrivalentTree F d q) : t.TreeEnd → Option t.Stub
  | .inl _ => none
  | .inr s => some s

def stubPath (t : TrivalentTree F d q) (e : t.TreeEnd) : Option (Option (List Bool)) :=
  (t.readStub e).map (Option.map Subtype.val)

theorem read_child_leaf (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∉ t.branchAddresses) :
    t.stubPath (t.atEnd h p.val (some b)) = some (some (p.val ++ [b])) := by
  simp [stubPath,atEnd,p.property,treeEndEquiv,openChildEnd,hc,readStub]

theorem skip_child (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses)
    (p : t.Role) (b : Bool) (hc : p.val ++ [b] ∈ t.branchAddresses) :
    t.stubPath (t.atEnd h p.val (some b)) = none ∧
    t.stubPath (t.atEnd h (p.val ++ [b]) none) = none := by
  simp [stubPath,atEnd,p.property,treeEndEquiv,openChildEnd,openOutputEnd,hc,readStub]

theorem child_stubs (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) {i : ℕ}
    (u : TrivalentTree F d i) (p : t.Role) (b : Bool)
    (hs : ∀ a, (p.val ++ [b]) ++ a ∈ t.branchAddresses ↔ a ∈ u.branchAddresses) :
    (t.atEnd h p.val (some b) :: body u (t.subslots h (p.val ++ [b]))).filterMap t.stubPath =
      u.leafPaths.map (fun a => some ((p.val ++ [b]) ++ a)) := by
  induction u generalizing p b with
  | port v =>
    have hn : p.val ++ [b] ∉ t.branchAddresses := by simpa [branchAddresses] using hs []
    simp [body,leafPaths,t.read_child_leaf h p b hn]
  | branch B l r il ir =>
    have hn : p.val ++ [b] ∈ t.branchAddresses := by simpa using (hs []).mpr (nil_mem_branchAddresses ..)
    let child : t.Role := ⟨p.val ++ [b],hn⟩
    have left := il child false (fun a => by
      change ((p.val ++ [b]) ++ [false]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (false :: a)).trans (left_mem_branchAddresses ..))
    have right := ir child true (fun a => by
      change ((p.val ++ [b]) ++ [true]) ++ a ∈ t.branchAddresses ↔ _
      rw [List.append_assoc]; exact (hs (true :: a)).trans (right_mem_branchAddresses ..))
    have he := t.skip_child h p b hn
    rw [List.filterMap_cons, he.1]
    simp only [body,descend_subslots]
    have join (a z o : t.TreeEnd) (ls rs : List t.TreeEnd) :
        a :: (ls ++ z :: (rs ++ [o])) = ((a :: ls) ++ (z :: rs)) ++ [o] := by simp
    rw [join,List.filterMap_append,List.filterMap_append]
    have sub_empty (pos : Option Bool) : t.subslots h (p.val ++ [b]) [] pos = t.atEnd h child.val pos := by simp [subslots,child]
    simp only [sub_empty]
    change (t.atEnd h child.val (some false) :: body l (t.subslots h (child.val ++ [false]))).filterMap t.stubPath ++
      (t.atEnd h child.val (some true) :: body r (t.subslots h (child.val ++ [true]))).filterMap t.stubPath ++
      [t.atEnd h (p.val ++ [b]) none].filterMap t.stubPath = _
    rw [left,right]
    simp [he.2,leafPaths,Function.comp_def,child]

/-- The stubs as encountered on the positive boundary, based at the output. -/
theorem diskWalk_stubs (t : TrivalentTree F d q) (h : [] ∈ t.branchAddresses) :
    (t.diskWalk h).filterMap t.readStub = none :: t.leafPaths.attach.map some := by
  apply List.map_injective_iff.mpr (Option.map_injective Subtype.val_injective)
  rw [List.map_filterMap]
  change (t.diskWalk h).filterMap t.stubPath = _
  cases t with
  | port => simp [branchAddresses] at h
  | branch B l r =>
    let t := branch B l r
    let root : t.Role := ⟨[],h⟩
    have left := t.child_stubs h l root false (fun a => left_mem_branchAddresses ..)
    have right := t.child_stubs h r root true (fun a => right_mem_branchAddresses ..)
    have he : t.stubPath (t.atEnd h [] none) = some none := by
      simp [stubPath,atEnd,treeEndEquiv,openOutputEnd,readStub]
    change (t.atEnd h [] none :: ((t.atEnd h root.val (some false) ::
      body l (t.subslots h (root.val ++ [false]))) ++ (t.atEnd h root.val (some true) ::
      body r (t.subslots h (root.val ++ [true]))))).filterMap t.stubPath = _
    rw [List.filterMap_cons,he,List.filterMap_append,left,right]
    simp [root,leafPaths,Function.comp_def]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_TrivalentStubNames
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the original boundary names in the tree replacement -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch.TrivalentTree

open PortGraph
open scoped Classical

variable {K V S : Type*} {d : V → ℕ} {q : ℕ}

/-- Number input leaves in the order in which pruning retained the boundary labels. -/
def leafSlot (t : TrivalentTree K d q) : t.Leaf ≃ Fin t.labels.length :=
  ((t.leafPaths_nodup).getEquiv t.leafPaths).symm.trans (finCongr t.leafPaths_length)

/-- Output first, followed by the left to right leaf slots. -/
def stubSlot (t : TrivalentTree K d q) : t.Stub ≃ Fin (t.labels.length+1) where
  toFun := Option.elim' 0 (fun p => (t.leafSlot p).succ)
  invFun := Fin.cases none (some ∘ t.leafSlot.symm)
  left_inv := by rintro (_ | p) <;> simp [Option.elim', Function.comp_def]
  right_inv := by intro i; induction i using Fin.cases <;> simp [Option.elim', Function.comp_def]

/-- The original name at an input leaf occurrence. -/
def leafName (t : TrivalentTree K d q) (p : t.Leaf) : V := t.labels.get (t.leafSlot p)

/-- The stub names are a bijection when the distinguished output followed by
the retained leaf list visits all original stubs exactly once. -/
def stubNames (t : TrivalentTree K d q) (out : V) (nd : (out :: t.labels).Nodup)
    (all : ∀ v, v ∈ out :: t.labels) : t.Stub ≃ V :=
  (t.stubSlot).trans (nd.getEquivOfForallMemList _ all)

@[simp] theorem stubNames_output (t : TrivalentTree K d q) (out : V)
    (nd : (out :: t.labels).Nodup) (all : ∀ v, v ∈ out :: t.labels) :
    t.stubNames out nd all none = out := rfl

@[simp] theorem stubNames_input (t : TrivalentTree K d q) (out : V)
    (nd : (out :: t.labels).Nodup) (all : ∀ v, v ∈ out :: t.labels) (p : t.Leaf) :
    t.stubNames out nd all (some p) = t.leafName p := rfl

/-- Renaming an attached stub induces a bijection on the three ports of each
role, preserving its prescribed slot number. -/
def namedSlotEquiv (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (e : S ≃ t.Stub) (v : t.Role) :
    t.internalGraph.Port v ⊕ {s : S // t.attach h (e s) = v} ≃ Fin 3 :=
  (Equiv.sumCongr (Equiv.refl _) (e.subtypeEquiv (fun _ => Iff.rfl))).trans (t.openSlotEquiv h v)

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_TrivalentNamedContour
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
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

/-- Reading the external stubs on the disk, in order, recovers their original names. -/
theorem diskWalk_namedStubs (out : V) (nd : (out :: t.labels).Nodup)
    (all : ∀ v, v ∈ out :: t.labels) :
    ((t.diskWalk h).filterMap t.readStub).map (t.stubNames out nd all) = out :: t.labels := by
  rw [diskWalk_stubs, List.map_cons, stubNames_output, List.map_map, List.cons.injEq]
  refine ⟨rfl, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < t.leafPaths.length := t.leafPaths_length ▸ hj
    let k : Fin t.leafPaths.length := ⟨i, hi'⟩
    have ht : t.leafPaths.attach[i]'(by simpa using hi') =
        (t.leafPaths_nodup.getEquiv t.leafPaths) k := by
      apply Subtype.ext
      simp [k]
    simp only [List.getElem_map, Function.comp_apply, ht, stubNames_input, leafName, leafSlot,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl

include h in
/-- The parent wire belongs to its nonroot child, and the root supplies the one extra role. -/
theorem card_internalWire_add_one : Fintype.card t.InternalWire + 1 = Fintype.card t.Role := by
  let r : t.Role := ⟨[],h⟩
  have hc := Fintype.card_congr (t.rootedTreeData h).edge
  have hn : Nonempty t.Role := ⟨r⟩
  have hp := Fintype.card_pos_iff.mpr hn
  change Fintype.card {v : t.Role // v ≠ r} = Fintype.card t.InternalWire at hc
  rw [Fintype.card_subtype_compl] at hc
  simp only [Fintype.card_unique] at hc
  omega

/-- Interpret an incident port carrying its original boundary name as an actual tree dart. -/
def namedDartEquiv (e : S ≃ t.Stub) (v : t.Role) :
    t.internalGraph.Port v ⊕ {s : S // t.attach h (e s) = v} ≃
      {a : t.TreeEnd // t.endOwner h a = v} :=
  (Equiv.sumCongr (Equiv.refl _) (e.subtypeEquiv (fun _ => Iff.rfl))).trans (t.openDartEquiv h v)

/-- The physical turn from a named port is the port with the next number in cyclic order. -/
theorem positiveTurn_namedSlot (e : S ≃ t.Stub) (v : t.Role) (i : Fin 3) :
    t.positiveTurn h ((t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm i)).val =
      ((t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm (finRotate 3 i))).val := by
  let a (j : Fin 3) := (t.namedDartEquiv h e v) ((t.namedSlotEquiv h e v).symm j)
  have hpos (j : Fin 3) : slotOfPosition (t.endPosition h (a j).val) = j :=
    (t.namedSlotEquiv h e v).apply_symm_apply j
  apply (t.treeEndEquiv h).injective
  change t.treeEndEquiv h ((t.positiveTurn h) (a i).val) = t.treeEndEquiv h (a (finRotate 3 i)).val
  simp only [positiveTurn, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
  apply Prod.ext
  · exact (a i).property.trans (a _).property.symm
  · apply slotOfPosition.injective
    change slotOfPosition (positivePosition (t.endPosition h (a i).val)) =
      slotOfPosition (t.endPosition h (a (finRotate 3 i)).val)
    rw [slotOfPosition_positive, hpos, hpos]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabelsCore
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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
variable (M : RootedMap V E)

/-- Embed the consecutive port numbers in the four-slot alphabet. -/
def slots : M.graph.FourPortNumbering :=
  fun v => (M.num v).toEmbedding.trans (Fin.castLEEmb (M.degree v))

/-- The tree uses the same order as the local tensor ports. -/
def slotNat (v : V) (p : M.graph.Port v) : ℕ := (M.num v p).val

theorem slotNat_injective (v : V) : Function.Injective (M.slotNat v) :=
  fun _ _ h => (M.num v).injective (Fin.ext h)

abbrev NameChecks (rec : TreeNameRecord V) :=
  TreeNameChecks M.graph M.root M.slotNat M.slotNat_injective rec

variable [DecidableEq E]

/-- Tests on the unpacked records, with a single certified preorder shared by
the face, subtree, and patch checks. -/
structure CertificateChecks (N K : ℕ) (ε : ℝ) (c : Certificate V E) : Prop where
  tree : M.NameChecks c.toTreeNameRecord
  cap : c.size M.root ≤ N
  face : letI := M.graph.namedPortOrder ⟨c.name, tree.name_injective⟩ M.slots
         PlanarFace.Valid M.num.rotation.picture.face c.face
  edges : SubtreeTotals M.root
    (canonicalParent M.graph M.slotNat M.slotNat_injective tree.distances)
    (edgeWeight M.graph) c.edges
  faces : letI := M.graph.namedPortOrder ⟨c.name, tree.name_injective⟩ M.slots
          SubtreeTotals M.root
            (canonicalParent M.graph M.slotNat M.slotNat_injective tree.distances)
            (faceWeight M.graph c.face) c.faces
  euler : (c.size M.root : ℤ) - c.edges M.root + observedFaces M.graph M.root (c.faces M.root) = 2
  patches : RecordsValid ⟨c.name, tree.name_injective⟩
    (candidatesOn M.graph.tail M.graph.head K ε) Finset.univ N c.patch

/-- The separator supplies a single patch bound for all sizes and maps. -/
def HasCandidates (K : ℕ) (ε : ℝ) : Prop :=
  ∀ R : Finset V, R.Nonempty → ∃ P, Candidate M.graph.tail M.graph.head K ε R P

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabelsEncoding
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The bounded numeric alphabet of simultaneous map records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.RootedMap

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ} {c : Certificate V E}

/-- A zero parent field at the root and the one-based parent port elsewhere. -/
def parentField (ht : M.NameChecks c.toTreeNameRecord) (v : V) : ℕ :=
  if h : v = M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective ht.distances v h) + 1

/-- The exact eight coordinates recorded once at each vertex. -/
def vertexField (ht : M.NameChecks c.toTreeNameRecord) (v : V) : VertexField → ℕ
  | .distance => c.distance v
  | .parentPort => M.parentField ht v
  | .subtreeSize => c.size v
  | .preorderName => c.name v
  | .subtreeEdges => c.edges v
  | .subtreeFaces => c.faces v
  | .removalRound => (c.patch v).1
  | .patchName => (c.patch v).2

/-- The three fields at a slot, with the all-zero report on unused positions. -/
def portField (v : V) (i : Fin 4) : PortField → ℕ :=
  let z := slotFace M.graph M.slots c.name c.face v i
  fun f => match f with
    | .minimumVertex => z.1
    | .minimumPort => z.2.1
    | .forwardDistance => z.2.2

theorem vertexField_le (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) (i : VertexField) :
    M.vertexField h.tree v i ≤ 4*N := by
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  have hd := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective h.tree.distances
  have hkey (w : V) : c.name w ≤ N := (h.tree.name_le_card w).trans hcard
  have hpatch := patchRecord_le ⟨c.name,h.tree.name_injective⟩ _ hkey h.patches (Finset.mem_univ v)
  let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
  cases i with
  | distance => exact (h.tree.distance_lt_card M.connected v).le.trans (by omega)
  | parentPort =>
    change M.parentField h.tree v ≤ _
    unfold parentField
    split
    · omega
    · rename_i hn
      have hslot := (M.num v (canonicalParentPort M.graph M.slotNat M.slotNat_injective h.tree.distances v hn)).isLt
      change (M.num v _).val + 1 ≤ _
      have := M.degree v
      omega
  | subtreeSize => exact (subtreeSize_le_card hd h.tree.sizes v).trans (by omega)
  | preorderName => exact (hkey v).trans (by omega)
  | subtreeEdges =>
    exact (edgeTotal_le_card M.graph hd h.edges v).trans
        ((card_edges_le M.graph hcard M.degree).trans (by omega))
  | subtreeFaces =>
    exact (rawFaceTotal_le_card M.graph _ hd h.faces v).trans
        (card_ports_le M.graph hcard M.degree)
  | removalRound => exact hpatch.1.trans (by omega)
  | patchName => exact hpatch.2.trans (by omega)

theorem portField_le (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) (i : Fin 4)
    (j : PortField) : M.portField (c := c) v i j ≤ 4*N := by
  classical
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  by_cases hi : ∃ p, M.slots v p = i
  · obtain ⟨p,rfl⟩ := hi
    let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
    cases j with
    | minimumVertex =>
      simp only [portField, slotFace_port, dartCode]
      exact (h.tree.name_le_card _).trans (by omega)
    | minimumPort =>
      simp only [portField, slotFace_port, dartCode]
      have := (M.slots _ ⟨(c.face p.val).1,rfl⟩).isLt
      omega
    | forwardDistance =>
      simp only [portField, slotFace_port]
      exact faceDistance_le _ hcard M.degree _ h.face _
  · cases j <;> simp [portField, slotFace_none _ _ _ _ _ _ hi]

/-- The type is copied at each walk endpoint. Vacant slots carry no direction. -/
def paddedDirection (θ : MapType) (i : Fin 4) : Option Bool :=
  if h : i.val < θ.degree.val then some (θ.direction ⟨i.val,h⟩) else none

/-- Pack the record into the single polynomial-size alphabet used at all maps. -/
def encodeBase (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) : BaseAlphabet N :=
  ((M.typeAt v).root, paddedDirection (M.typeAt v), fun f => match f with
    | .inl s => ⟨M.vertexField h.tree v s, Nat.lt_succ_of_le (M.vertexField_le hN h v s)⟩
    | .inr (i,j) => ⟨M.portField (c := c) v i j, Nat.lt_succ_of_le (M.portField_le hN h v i j)⟩)

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabelsViews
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
open RootedMap (paddedDirection)

namespace MapLabels

variable {N : ℕ}

def vertexVal (b : BaseAlphabet N) (f : VertexField) : ℕ := (b.2.2 (.inl f)).val
def portVal (b : BaseAlphabet N) (i : Fin 4) (f : PortField) : ℕ := (b.2.2 (.inr (i,f))).val

end MapLabels

/-- A local verifier is one vertex predicate and one predicate per ordered
pair of port positions, independent of the underlying map. -/
structure MapLabelTests (A : Type*) where
  vertex : MapType → A → Prop
  edge : Fin 4 → Fin 4 → A → A → Prop

namespace MapLabelTests

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (T : MapLabelTests A) (M : RootedMap V E)

/-- Evaluate the same two tables on a presentation of a rooted map. -/
def Pass (z : V → A) : Prop :=
  (∀ v, T.vertex (M.typeAt v) (z v)) ∧
    ∀ e, T.edge (M.slots _ ⟨(e,false),rfl⟩) (M.slots _ ⟨(e,true),rfl⟩)
      (z (M.graph.tail e)) (z (M.graph.head e))

/-- Adjoin the exact local consistency checks for a view of positive radius. -/
def views {N : ℕ} (r : ℕ) (valid : PortView (BaseAlphabet N) (r+1) → Prop) :
    MapLabelTests (PortView (BaseAlphabet N) (r+1)) where
  vertex θ z := valid z ∧ z.1.1 = θ.root ∧ z.1.2.1 = paddedDirection θ ∧
    ∀ i : Fin 4, θ.degree.val ≤ i.val → z.2 i = none
  edge i j z w := z.2 i = some (j, PortView.truncate r w) ∧
    w.2 j = some (i, PortView.truncate r z)

end MapLabelTests
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPatchRecord
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical records of bounded, numbered old patches

A record lists the old vertex types and full certificates in name order.
An involution on the actual numbered darts represents internal mate pairs;
its fixed darts are the individually distinguished stubs. Each internal wire
is named by its outgoing dart, even at a loop.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

/-- The numbered ports of a finite list of vertex types. -/
abbrev PatchDart {n : ℕ} (θ : Fin n → MapType) := Σ v, Fin (θ v).degree.val

def PatchDart.side {n : ℕ} {θ : Fin n → MapType} (p : PatchDart θ) : Bool :=
  (θ p.1).direction p.2

/-- The finite combinatorial part of an old patch record. Fixed darts are
stubs. Distinct darts paired by the involution must have opposite directions. -/
structure PatchShape (K : ℕ) where
  size : Fin (K+1)
  positive : 0 < size.val
  typeAt : Fin size.val → MapType
  opposite : Equiv.Perm (PatchDart typeAt)
  involutive : Function.Involutive opposite
  direction : ∀ p, opposite p ≠ p → (opposite p).side = !p.side

namespace PatchShape

variable {K : ℕ} (R : PatchShape K)
abbrev Vertex := Fin R.size.val
abbrev Dart := PatchDart R.typeAt
abbrev Stub := {p : R.Dart // R.opposite p = p}
/-- The tail of a nonfixed pair supplies a canonical internal wire name. -/
abbrev Wire := {p : R.Dart // R.opposite p ≠ p ∧ p.side = false}

def toPiece : OpenPiece R.Stub where
  Vertex := R.Vertex
  Edge := R.Wire
  graph := ⟨fun e => e.val.1, fun e => (R.opposite e.val).1⟩
  attach s := s.val.1

/-- Read a dart from its internal wire and side, or from its stub name. -/
def read : (R.Wire × Bool) ⊕ R.Stub → R.Dart
  | .inl (e,false) => e.val
  | .inl (e,true) => R.opposite e.val
  | .inr s => s.val

theorem read_bijective : Function.Bijective R.read := by
  have hn (e : R.Wire) : R.opposite (R.opposite e.val) ≠ R.opposite e.val := by
    rw [R.involutive]
    exact e.property.1.symm
  have ht (e : R.Wire) : (R.opposite e.val).side = true := by
    rw [R.direction _ e.property.1, e.property.2]
    rfl
  constructor
  · rintro (⟨e,(_|_)⟩|s) (⟨f,(_|_)⟩|t) h
    · exact congrArg (fun e : R.Wire => Sum.inl (e,false)) (Subtype.ext h)
    · exact False.elim (by have := congrArg PatchDart.side h; simp [read, ht, e.property.2] at this)
    · change e.val = t.val at h
      exact False.elim (e.property.1 (by rw [h, t.property]))
    · exact False.elim (by have := congrArg PatchDart.side h; simp [read, ht, f.property.2] at this)
    · exact congrArg (fun e : R.Wire => Sum.inl (e,true)) (Subtype.ext (R.opposite.injective h))
    · change R.opposite e.val = t.val at h
      exact False.elim (hn e (by rw [h, t.property]))
    · change s.val = f.val at h
      exact False.elim (f.property.1 (by rw [← h, s.property]))
    · change s.val = R.opposite f.val at h
      exact False.elim (hn f (by rw [← h, s.property]))
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro p
    by_cases hp : R.opposite p = p
    · exact ⟨.inr ⟨p,hp⟩,rfl⟩
    cases hs : p.side with
    | false => exact ⟨.inl (⟨p,hp,hs⟩,false),rfl⟩
    | true =>
      exact ⟨.inl (⟨R.opposite p, by rw [R.involutive]; exact Ne.symm hp,
        by rw [R.direction _ hp, hs]; rfl⟩,true),R.involutive _⟩

/-- Every port used when reassembling a piece is exactly one original
numbered port; neither unused slots nor extra stub names can be read. -/
def endEquiv : (R.toPiece.Edge × Bool) ⊕ R.Stub ≃ R.Dart :=
  Equiv.ofBijective R.read R.read_bijective

@[simp] theorem read_internal_owner (e : R.Wire) (b : Bool) :
    (R.read (.inl (e,b))).1 = R.toPiece.graph.vertex e b := by cases b <;> rfl

@[simp] theorem read_stub_owner (s : R.Stub) :
    (R.read (.inr s)).1 = R.toPiece.attach s := rfl

@[simp] theorem read_internal_side (e : R.Wire) (b : Bool) :
    (R.read (.inl (e,b))).side = b := by
  cases b
  · exact e.property.2
  · exact (R.direction _ e.property.1).trans (by rw [e.property.2]; rfl)

instance instFinite : Finite (PatchShape K) :=
  Finite.of_injective (fun R : PatchShape K =>
    (⟨R.size, R.typeAt, R.opposite⟩ : Σ n : Fin (K+1), Σ θ : Fin n.val → MapType, Equiv.Perm (PatchDart θ))) (by
      rintro ⟨n,h,t,o,i,d⟩ ⟨n',h',t',o',i',d'⟩ he
      cases he
      rfl)

noncomputable instance instFintype : Fintype (PatchShape K) := Fintype.ofFinite _

end PatchShape

/-- The certificates retain their entire alphabet, including the old vertex
name. This permits one common record per labelled patch. -/
structure PatchRecord (K : ℕ) (A : Type*) where
  shape : PatchShape K
  label : shape.Vertex → A

namespace PatchRecord

variable {K : ℕ} {A : Type*} (R : PatchRecord K A)

abbrev toPiece := R.shape.toPiece

/-- Canonical format and all old tests inspectable inside a single record.
Exterior wire tests refer to the records of the two corresponding stubs. -/
structure Valid {I : Type*} (name : A → ℕ) (patch : A → I)
    (vertex : MapType → A → Prop) (edge : Fin 4 → Fin 4 → A → A → Prop) : Prop where
  sorted : StrictMono (fun i => name (R.label i))
  commonPatch : ∀ i j, patch (R.label i) = patch (R.label j)
  connected : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Connected
  uniqueRoot : ∀ i j, (R.shape.typeAt i).root = true → (R.shape.typeAt j).root = true → i = j
  vertexTests : ∀ i, vertex (R.shape.typeAt i) (R.label i)
  edgeTests : ∀ e : R.shape.Wire, let p := e.val; let q := R.shape.opposite p
    edge (p.2.castLE (Nat.le_of_lt_succ (R.shape.typeAt p.1).degree.isLt))
      (q.2.castLE (Nat.le_of_lt_succ (R.shape.typeAt q.1).degree.isLt)) (R.label p.1) (R.label q.1)

def equivSigma : PatchRecord K A ≃ Σ s : PatchShape K, s.Vertex → A where
  toFun r := ⟨r.shape, r.label⟩
  invFun r := ⟨r.1, r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintype [Fintype A] : Fintype (PatchRecord K A) :=
  Fintype.ofEquiv _ equivSigma.symm

/-- The only fields whose range grows with the old map are the at most `K`
full vertex certificates. The number of shapes depends on `K` alone. -/
theorem card_le [Fintype A] [Nonempty A] :
    Fintype.card (PatchRecord K A) ≤ Fintype.card (PatchShape K) * Fintype.card A ^ K := by
  rw [Fintype.card_congr equivSigma, Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : PatchShape K, Fintype.card A ^ K := by
      apply Finset.sum_le_sum
      intro s _
      simp only [Fintype.card_fun, PatchShape.Vertex, Fintype.card_fin]
      exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ s.size.isLt)
    _ = _ := by simp

/-- The actual radius-`2K+2` certificate alphabet of the map-labels lemma
therefore gives a polynomial-size catalogue, with exponent depending only on `K`. -/
theorem full_card_le {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    Fintype.card (PatchRecord K (PortView (PlanarCertSize.BaseAlphabet N) (2*K+2))) ≤
      (2*N) ^ (Nat.clog 2 (Fintype.card (PatchShape K)) + (80 * 5^(2*K+2)) * K) := by
  let : Nonempty (PortView (PlanarCertSize.BaseAlphabet N) (2*K+2)) :=
    ⟨(default, fun _ => none)⟩
  have hc := PortView.card_le_pow (2*K+2) hN (PlanarCertSize.baseAlphabet_card_le hN)
  have hs := (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card (PatchShape K))).trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ 2*N) _)
  exact (card_le (K := K)).trans (by rw [pow_add, pow_mul]; exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hc _))

end PatchRecord
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementPartition
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering an original graph by gluing its induced patches -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

noncomputable section
open scoped Classical

universe u
variable {V E J : Type u} (G : PortGraph V E) (p : V → J) [Fintype V] [Fintype E]

/-- A cut edge supplies one named stub in each of its endpoint occurrences. -/
def boundaryPairing : StubPairing (G.PatchBoundary p) where
  Wire := G.CrossEdge p
  ends :=
    { toFun := fun q => if q.2 then ⟨p (G.head q.1.1),⟨q.1,Or.inr rfl⟩⟩
        else ⟨p (G.tail q.1.1),⟨q.1,Or.inl rfl⟩⟩
      invFun := fun s => (s.2.1, if p (G.tail s.2.1.1) = s.1 then false else true)
      left_inv := by
        rintro ⟨e,(_|_)⟩ <;> simp [e.property]
      right_inv := by
        rintro ⟨j,⟨e,h⟩⟩
        rcases h with rfl | rfl <;> simp [e.property] }
  cross e := e.property

/-- The induced old patch, keeping both internal edges and all outside stubs. -/
def originalPiece (j : J) : OpenPiece (G.PatchBoundary p j) where
  Vertex := {v : V // p v = j}
  Edge := G.PatchInternal p j
  graph :=
    { tail := fun e => ⟨G.tail e.1,e.property.1⟩
      head := fun e => ⟨G.head e.1,e.property.2⟩ }
  attach s := if h : p (G.tail s.1.1) = j then ⟨G.tail s.1.1,h⟩
    else ⟨G.head s.1.1,s.property.resolve_left h⟩

/-- Recover the original edge name by forgetting whether this was an internal
edge or an exterior wire. -/
def originalEdgeEquiv : (G.boundaryPairing p).Edge (G.originalPiece p) ≃ E where
  toFun
    | .inl e => e.1
    | .inr ⟨_,e⟩ => e.1
  invFun e := if h : p (G.tail e) = p (G.head e) then .inr ⟨_,⟨e,rfl,h.symm⟩⟩
    else .inl ⟨e,h⟩
  left_inv := by
    rintro (⟨e,h⟩ | ⟨j,⟨e,ht,hh⟩⟩)
    · simp [h]
    · subst j
      simp [hh.symm]
  right_inv e := by by_cases h : p (G.tail e) = p (G.head e) <;> simp [h]

end
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ReplacementConnected
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Connectivity and size of a patch replacement

Contracting each patch to a point gives the graph of occurrences with one
edge per paired wire. Walks in the old map project to this graph. They lift
to the replacement by walking inside a connected piece between successive
stubs. In a connected graph with more than one occurrence each occurrence
has a stub, so the local vertex estimates sum to at most twice the cut size.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

universe u
variable {V E J : Type u} {S : J → Type u}

theorem reverse_walk (G : PortGraph V E) {x y : V}
    (h : Relation.ReflTransGen G.Adj x y) : Relation.ReflTransGen G.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    exact ih.head ⟨e,!b,rfl,by simp⟩

namespace StubPairing

variable (C : StubPairing S)

/-- Graph on occurrences with one edge for each exterior wire. -/
def occurrenceGraph : PortGraph J C.Wire :=
  ⟨fun e => (C.ends (e,false)).1, fun e => (C.ends (e,true)).1⟩

@[simp] theorem occurrenceGraph_vertex (e : C.Wire) (b : Bool) :
    C.occurrenceGraph.vertex e b = (C.ends (e,b)).1 := by cases b <;> rfl

variable (P : ∀ j, OpenPiece (S j))

/-- Contract an assembled walk onto its sequence of occurrences, dropping
the steps on internal wires. -/
theorem project_walk {x y : Vertex P}
    (h : Relation.ReflTransGen (C.assemble P).Adj x y) :
    Relation.ReflTransGen C.occurrenceGraph.Adj x.1 y.1 := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨(e | ⟨j,e⟩),b,rfl,rfl⟩ := h
    · exact ih.tail ⟨e,b,by cases b <;> rfl,by cases b <;> rfl⟩
    · simpa only [vertex_internal] using ih

/-- Connectivity of a decoded assembly implies connectivity of its
occurrences, because each occurrence supplies a role. -/
theorem occurrence_connected {x : Vertex P} (h : (C.assemble P).ConnectedFrom x)
    (represented : ∀ j, Nonempty (P j).Vertex) : C.occurrenceGraph.ConnectedFrom x.1 := by
  intro j
  exact C.project_walk P (h ⟨j,(represented j).some⟩)

/-- Walks inside a replacement tree remain walks after gluing. -/
theorem lift_piece_walk (j : J) {v w : (P j).Vertex}
    (h : Relation.ReflTransGen (P j).graph.Adj v w) :
    Relation.ReflTransGen (C.assemble P).Adj ⟨j,v⟩ ⟨j,w⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    exact ih.tail ⟨.inr ⟨j,e⟩,b,C.vertex_internal P j e b,C.vertex_internal P j e (!b)⟩

/-- Given connected replacements, any chosen role in the root occurrence
connects the assembled graph. -/
theorem assemble_connected {j₀ : J} (v₀ : (P j₀).Vertex)
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (hpiece : ∀ j, ∃ r, (P j).graph.ConnectedFrom r) :
    (C.assemble P).ConnectedFrom ⟨j₀,v₀⟩ := by
  have inside (j : J) (x y : (P j).Vertex) :
      Relation.ReflTransGen (C.assemble P).Adj ⟨j,x⟩ ⟨j,y⟩ := by
    obtain ⟨r,hr⟩ := hpiece j
    exact C.lift_piece_walk P j ((reverse_walk _ (hr x)).trans (hr y))
  rintro ⟨j,w⟩
  induction hocc j with
  | refl => exact inside _ _ _
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    have step : (C.assemble P).Adj (C.outside P e b) (C.outside P e (!b)) :=
      ⟨.inl e,b,C.vertex_exterior P e b,C.vertex_exterior P e (!b)⟩
    cases b <;> exact ((ih _).tail step).trans (inside _ _ _)

include C in
/-- A single occurrence has no exterior wires. -/
theorem isEmpty_stub_of_subsingleton [Subsingleton J] (j : J) : IsEmpty (S j) := by
  constructor
  intro s
  let e := (C.ends.symm ⟨j,s⟩).1
  exact C.cross e (Subsingleton.elim _ _)

/-- Every occurrence in a connected graph with at least two occurrences
meets an exterior wire. -/
theorem nonempty_stub [Nontrivial J] {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀) (j : J) : Nonempty (S j) := by
  obtain ⟨k,hk⟩ := exists_ne j
  have h := (reverse_walk _ (hocc j)).trans (hocc k)
  rcases h.cases_head with heq | ⟨l,⟨e,b,he,_⟩,_⟩
  · exact (hk heq.symm).elim
  · rw [occurrenceGraph_vertex] at he
    exact he ▸ ⟨(C.ends (e,b)).2⟩

variable [Fintype J] [∀ j, Fintype (S j)]

/-- The number of vertices after replacement satisfies the bound of the
compression step, including the single scalar patch. -/
theorem card_assemble_le {a N : ℕ} (ha : 0 < a) {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (localSize : ∀ j, Fintype.card (P j).Vertex ≤ max 1 (Fintype.card (S j)))
    (cutSize : Fintype.card C.Wire * (2*a) ≤ N) :
    Fintype.card (Vertex P) ≤ max 1 (N/a) := by
  rw [Fintype.card_sigma]
  rcases subsingleton_or_nontrivial J with hs | hn
  · let : Unique J := ⟨⟨j₀⟩,fun _ => Subsingleton.elim _ _⟩
    have := C.isEmpty_stub_of_subsingleton j₀
    have h : Fintype.card (P j₀).Vertex ≤ 1 := by simpa using localSize j₀
    rw [Fintype.sum_unique]
    exact h.trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply (Nat.le_div_iff_mul_le ha).2
    have hsum : (∑ j, Fintype.card (P j).Vertex) ≤ ∑ j, Fintype.card (S j) := by
      apply Finset.sum_le_sum
      intro j _
      have := C.nonempty_stub hocc j
      have hpos : 1 ≤ Fintype.card (S j) := Fintype.card_pos
      simpa only [max_eq_right hpos] using localSize j
    have hcard := Fintype.card_congr C.ends
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma] at hcard
    calc
      _ ≤ (∑ j, Fintype.card (S j)) * a := Nat.mul_le_mul_right a hsum
      _ = Fintype.card C.Wire * (2*a) := by rw [← hcard, Nat.mul_assoc]
      _ ≤ N := cutSize

/-- Real-valued separator budgets with ε = 1/(2a) give the integral
floor bound on the assembled vertex set. -/
theorem card_assemble_le_of_cut_budget {a N n : ℕ} (ha : 0 < a) (hn : n ≤ N) {j₀ : J}
    (hocc : C.occurrenceGraph.ConnectedFrom j₀)
    (localSize : ∀ j, Fintype.card (P j).Vertex ≤ max 1 (Fintype.card (S j)))
    (cutSize : (Fintype.card C.Wire : ℝ) ≤ 1 / (2 * (a : ℝ)) * n) :
    Fintype.card (Vertex P) ≤ max 1 (N/a) := by
  apply C.card_assemble_le P ha hocc localSize
  rw [one_div, inv_mul_eq_div] at cutSize
  have h := (le_div_iff₀ (show (0 : ℝ) < 2 * a by positivity)).mp cutSize
  exact le_trans (by exact_mod_cast h : Fintype.card C.Wire * (2*a) ≤ n) hn

/-- At each vertex, the chosen consecutive numbering is a numbering of its
local internal darts and attached stubs. -/
abbrev LocalPort (j : J) (v : (P j).Vertex) :=
  (P j).graph.Port v ⊕ {s : S j // (P j).attach s = v}

theorem card_assemble_port (j : J) (v : (P j).Vertex) :
    Fintype.card ((C.assemble P).Port ⟨j,v⟩) = Fintype.card (LocalPort P j v) :=
  Fintype.card_congr (C.portEquiv P j v)

/-- Transport the piece port orders, including the exterior stubs. -/
def assembleNumbering
    (num : ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v))) :
    (C.assemble P).Numbering := fun ⟨j,v⟩ =>
  ((C.portEquiv P j v).trans (num j v)).trans (finCongr (C.card_assemble_port P j v).symm)

/-- The global port number at a role is the local number of its dart or stub. -/
@[simp] theorem assembleNumbering_val
    (num : ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v)))
    (j : J) (v : (P j).Vertex) (d : (C.assemble P).Port ⟨j,v⟩) :
    (C.assembleNumbering P num ⟨j,v⟩ d).val = (num j v (C.portEquiv P j v d)).val := rfl

end StubPairing

/-- A walk in the original graph projects to a walk in the occurrence
graph after dropping steps internal to a patch. -/
theorem boundaryPairing_connected (G : PortGraph V E) [Fintype E] (p : V → J)
    (hp : Function.Surjective p) {r : V} (hG : G.ConnectedFrom r) :
    (G.boundaryPairing p).occurrenceGraph.ConnectedFrom (p r) := by
  intro j
  obtain ⟨v,rfl⟩ := hp j
  induction hG v with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e,b,rfl,rfl⟩ := h
    by_cases he : p (G.tail e) = p (G.head e)
    · cases b <;> simpa [vertex,he] using ih
    · exact ih.tail ⟨⟨e,he⟩,b,by cases b <;> rfl,by cases b <;> rfl⟩

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementOldMap
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
  (C : StubPairing (fun j => (R j).shape.Stub))

abbrev pieces (j : J) := (R j).toPiece
abbrev vertices := StubPairing.Vertex (pieces R)
abbrev graph := C.assemble (pieces R)

def reassoc :
    (Σ j, (R j).shape.Dart) ≃ Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val where
  toFun q := ⟨⟨q.1,q.2.1⟩, q.2.2⟩
  invFun q := ⟨q.1.1, q.1.2, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At an assembled dart, read its old occurrence, old vertex and numbered
port. Every original numbered port occurs once. -/
def namedDarts : C.Edge (pieces R) × Bool ≃
    Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val :=
  ((C.dartEquiv (pieces R)).trans (Equiv.sigmaCongrRight (fun j => (R j).shape.endEquiv))).trans (reassoc R)

theorem namedDarts_owner (q : C.Edge (pieces R) × Bool) :
    (namedDarts R C q).1 = (graph R C).vertex q.1 q.2 := by
  rcases q with ⟨(e | ⟨j,d⟩),(_|_)⟩ <;> rfl

variable (orient : ∀ (e : C.Wire) (b : Bool), (C.ends (e,b)).2.val.side = b)

include orient in
theorem namedDarts_side (q : C.Edge (pieces R) × Bool) :
    ((R (namedDarts R C q).1.1).shape.typeAt (namedDarts R C q).1.2).direction
      (namedDarts R C q).2 = q.2 := by
  rcases q with ⟨e | ⟨j,d⟩,b⟩
  · exact orient e b
  · exact (R j).shape.read_internal_side d b

/-- The actual ports at an old vertex are exactly the slots listed for it in
its record. -/
def slotEquiv (v : vertices R) :
    (graph R C).Port v ≃ Fin ((R v.1).shape.typeAt v.2).degree.val :=
  ((namedDarts R C).subtypeEquiv (fun q => by rw [namedDarts_owner])).trans (fiberSlot v)

theorem slotEquiv_val {v : vertices R} (d : (graph R C).Port v) :
    (slotEquiv R C v d).val = (namedDarts R C d.val).2.val := by
  let a := namedDarts R C d.val
  have h : a.1 = v := (namedDarts_owner R C d.val).trans d.property
  change (fiberSlot v ⟨a,h⟩).val = a.2.val
  exact fiberSlot_val v _

theorem card_ports [Fintype J] (v : vertices R) :
    Fintype.card ((graph R C).Port v) = ((R v.1).shape.typeAt v.2).degree.val := by
  rw [Fintype.card_congr (slotEquiv R C v), Fintype.card_fin]

variable [Fintype J] (r : vertices R) (hc : (graph R C).ConnectedFrom r)

/-- The reconstructed rooted numbered graph carries exactly the port orders
advertised in its records. -/
def asMap : RootedMap (vertices R) (C.Edge (pieces R)) where
  graph := graph R C
  root := r
  connected := hc
  num v := (slotEquiv R C v).trans (finCongr (card_ports R C v).symm)
  degree v := (card_ports R C v).le.trans (Nat.le_of_lt_succ ((R v.1).shape.typeAt v.2).degree.isLt)

theorem asMap_portNumber (e : C.Edge (pieces R)) (b : Bool) :
    (asMap R C r hc).portNumber e b = (namedDarts R C (e,b)).2.val :=
  slotEquiv_val R C _

variable (hr : ∀ v : vertices R, ((R v.1).shape.typeAt v.2).root = decide (v = r))

include orient hr in
/-- Directions, root flag, and degree all coincide with the listed old type. -/
theorem asMap_typeAt (v : vertices R) : (asMap R C r hc).typeAt v = (R v.1).shape.typeAt v.2 := by
  have map_ext {t s : MapType} (hd : t.degree.val = s.degree.val) (hf : t.root = s.root)
      (ha : ∀ a b, a.val = b.val → t.direction a = s.direction b) : t = s := by
    obtain ⟨d,f,i⟩ := t
    obtain ⟨d',f',i'⟩ := s
    obtain rfl : d = d' := Fin.ext hd
    obtain rfl : f = f' := hf
    exact congrArg (MapType.mk d f) (funext fun a => ha a a rfl)
  apply map_ext (card_ports R C v) (hr v).symm
  intro a b hab
  let p := ((asMap R C r hc).num v).symm a
  have hp : (slotEquiv R C v p).val = b.val := by
    exact (congrArg Fin.val (((asMap R C r hc).num v).apply_symm_apply a)).trans hab
  have hd := namedDarts_side R C orient p.val
  have ho : (namedDarts R C p.val).1 = v := (namedDarts_owner R C p.val).trans p.property
  have hn : (namedDarts R C p.val).2.val = b.val := (slotEquiv_val R C p).symm.trans hp
  change p.val.2 = _
  generalize namedDarts R C p.val = x at ho hn hd
  obtain ⟨y,i⟩ := x
  dsimp only at ho hn hd
  subst y
  rw [Fin.ext hn] at hd
  exact hd.symm

/-- Old certificate fields on expanded vertices are read unchanged. -/
def labels (v : vertices R) := (R v.1).label v.2

/-- Test the numbered old ports and their full certificates at a pair of stubs. -/
def stubTest (T : MapLabelTests A) (d t : Σ j, (R j).shape.Stub) : Prop :=
  let p := d.2.val
  let q := t.2.val
  T.edge (p.2.castLE (Nat.le_of_lt_succ ((R d.1).shape.typeAt p.1).degree.isLt))
    (q.2.castLE (Nat.le_of_lt_succ ((R t.1).shape.typeAt q.1).degree.isLt))
    ((R d.1).label p.1) ((R t.1).label q.1)

include orient hr in
/-- Each old vertex test and each old edge test passes on the single expanded
map, verifying the hypotheses of the old map-label theorem. -/
theorem asMap_pass {I : Type*} (T : MapLabelTests A) (name : A → ℕ) (id : A → I)
    (valid : ∀ j, (R j).Valid name id T.vertex T.edge)
    (external : ∀ e, stubTest R T (C.ends (e,false)) (C.ends (e,true))) :
    T.Pass (asMap R C r hc) (labels R) := by
  constructor
  · intro v
    rw [asMap_typeAt R C orient r hc hr]
    exact (valid v.1).vertexTests v.2
  · have hs (e : C.Edge (pieces R)) (b : Bool) :
        (asMap R C r hc).slots _ ⟨(e,b),rfl⟩ =
        (namedDarts R C (e,b)).2.castLE (Nat.le_of_lt_succ
          ((R (namedDarts R C (e,b)).1.1).shape.typeAt (namedDarts R C (e,b)).1.2).degree.isLt) :=
      Fin.ext (asMap_portNumber R C r hc e b)
    rintro (e | ⟨j,e⟩)
    · rw [hs, hs]
      exact external e
    · rw [hs, hs]
      exact (valid j).edgeTests e

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarAssemblyIncidence
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val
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

namespace StubPairing

universe u
variable {J : Type u} {S : J → Type u} (C : StubPairing S) (P : ∀ j, OpenPiece (S j))

abbrev PieceDart (j : J) := ((P j).Edge × Bool) ⊕ S j

/-- The exterior partner of a named stub, including its destination occurrence. -/
def stubMate : Perm (Σ j, S j) := C.ends.permCongr PortGraph.cross

/-- Embed the two sides of each cut wire in the assembled set of darts. -/
def exteriorMark : C.Wire × Bool ↪ C.Edge P × Bool where
  toFun q := (.inl q.1,q.2)
  inj' := by rintro ⟨e,b⟩ ⟨e',b'⟩ h; simpa using h

/-- Embed a stub by recovering its cut wire and side through the pairing. -/
def stubMark : (Σ j, S j) ↪ C.Edge P × Bool :=
  C.ends.symm.toEmbedding.trans (C.exteriorMark P)

theorem dartEquiv_stubMark (s : Σ j, S j) :
    C.dartEquiv P (C.stubMark P s) = ⟨s.1, Sum.inr s.2⟩ := by
  obtain ⟨⟨e,b⟩,rfl⟩ := C.ends.surjective s
  change C.dartEquiv P (C.exteriorMark P (C.ends.symm (C.ends (e,b)))) = _
  rw [C.ends.symm_apply_apply]
  rfl

/-- Cross just the cut wires, fixing both sides of every internal wire. -/
def outsidePairing : Perm (C.Edge P × Bool) :=
  Function.Involutive.toPerm (fun q => match q with
    | (.inl e,b) => (.inl e,!b)
    | (.inr e,b) => (.inr e,b)) (by rintro ⟨e|e,b⟩ <;> cases b <;> rfl)

theorem outsidePairing_mark (q : C.Wire × Bool) :
    C.outsidePairing P (C.exteriorMark P q) = C.exteriorMark P (PortGraph.cross q) := rfl

theorem outsidePairing_off_mark (x : C.Edge P × Bool) (h : x ∉ Set.range (C.exteriorMark P)) :
    C.outsidePairing P x = x := by
  rcases x with ⟨e|e,b⟩
  · exact False.elim (h ⟨(e,b),rfl⟩)
  · rfl

theorem outsidePairing_apply (x : C.Edge P × Bool) :
    C.outsidePairing P x = if (C.dartEquiv P x).1 = (C.dartEquiv P (PortGraph.cross x)).1
      then x else PortGraph.cross x := by
  rcases x with ⟨e|⟨j,e⟩,b⟩
  · cases b
    · exact (ite_eq_right (C.cross e)).symm
    · exact (ite_eq_right (C.cross e).symm).symm
  · exact (ite_eq_left rfl).symm

theorem outsidePairing_support_card [Fintype J] :
    (C.outsidePairing P).support.card = Fintype.card (C.Wire × Bool) := by
  let a : C.Wire × Bool ≃ ↥(C.outsidePairing P).support :=
    { toFun := fun q => ⟨C.exteriorMark P q, mem_support.mpr (by
        rw [C.outsidePairing_mark]
        exact (C.exteriorMark P).injective.ne (by cases q with | mk e b => cases b <;> intro h; all_goals cases h))⟩
      invFun := by
        rintro ⟨⟨e|e,b⟩,h⟩
        · exact (e,b)
        · exact False.elim ((mem_support.mp h) rfl)
      left_inv := by rintro ⟨e,b⟩; rfl
      right_inv := by rintro ⟨⟨e|e,b⟩,h⟩; exact rfl; exact False.elim ((mem_support.mp h) rfl) }
  simpa only [Fintype.card_coe] using (Fintype.card_congr a).symm

/-- Apply independent permutations of the piece darts in global edge coordinates. -/
def liftPiecePerm (f : ∀ j, Perm (PieceDart P j)) : Perm (C.Edge P × Bool) :=
  (C.dartEquiv P).symm.permCongr (Equiv.sigmaCongrRight f)

theorem dartEquiv_liftPiecePerm (f : ∀ j, Perm (PieceDart P j)) (x : C.Edge P × Bool) :
    C.dartEquiv P (C.liftPiecePerm P f x) = Equiv.sigmaCongrRight f (C.dartEquiv P x) :=
  (C.dartEquiv P).apply_symm_apply _

/-- Cross the internal wires of this occurrence and fix its boundary stubs. -/
def insideMate (j : J) : Perm (PieceDart P j) := Equiv.sumCongr PortGraph.cross (Equiv.refl _)

theorem liftPiecePerm_subpairing (f : ∀ j, Perm (PieceDart P j))
    (hf : ∀ j d, f j d = d ∨ f j d = insideMate P j d) (x : C.Edge P × Bool) :
    C.liftPiecePerm P f x = x ∨ C.liftPiecePerm P f x = PortGraph.cross x := by
  let e := C.dartEquiv P
  rcases hf (e x).1 (e x).2 with h | h
  · left
    apply e.injective
    exact (C.dartEquiv_liftPiecePerm P f x).trans (congrArg (Sigma.mk _) h)
  · rcases x with ⟨a | ⟨j,a⟩,b⟩
    · exact Or.inl (e.injective ((C.dartEquiv_liftPiecePerm P f _).trans (congrArg (Sigma.mk _) h)))
    · exact Or.inr (e.injective ((C.dartEquiv_liftPiecePerm P f _).trans (congrArg (Sigma.mk _) h)))

/-- Crossing all internal wires followed by the boundary matching gives the full edge pairing. -/
theorem inside_mul_outsidePairing :
    C.liftPiecePerm P (insideMate P) * C.outsidePairing P = PortGraph.cross := by
  apply Equiv.ext
  rintro ⟨e|⟨j,e⟩, b⟩
  all_goals
    apply (C.dartEquiv P).injective
    rw [mul_apply, dartEquiv_liftPiecePerm]
    rfl

/-- Collect the ports of a single piece at their vertices. -/
def piecePorts (j : J) : (Σ v, LocalPort P j v) ≃ PieceDart P j :=
  (Equiv.sigmaCongrRight fun v => (Equiv.subtypeSum
    (p := fun q => owner P j q = v)).symm).trans (Equiv.sigmaFiberEquiv (owner P j))

theorem dartEquiv_port (j : J) (v : (P j).Vertex) (p : (C.assemble P).Port ⟨j,v⟩) :
    C.dartEquiv P p.val = ⟨j, piecePorts P j ⟨v,C.portEquiv P j v p⟩⟩ := by
  obtain ⟨t,rfl⟩ := (C.portEquiv P j v).symm.surjective p
  rw [Equiv.apply_symm_apply]
  rcases t with x | x
  · exact (C.dartEquiv P).apply_symm_apply ⟨j,.inl x.val⟩
  · exact (C.dartEquiv P).apply_symm_apply ⟨j,.inr x.val⟩

variable [∀ j, Fintype (S j)]

abbrev PieceNumbering := ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v))

/-- The permutation on a piece obtained by turning in its given port order. -/
def pieceTurn (num : PieceNumbering P) (j : J) : Perm (PieceDart P j) :=
  (piecePorts P j).permCongr (Equiv.sigmaCongrRight fun v =>
    (num j v).symm.permCongr (finRotate _))

theorem pieceTurn_port (num : PieceNumbering P) (j : J) (v : (P j).Vertex) (p : LocalPort P j v) :
    pieceTurn P num j (piecePorts P j ⟨v,p⟩) =
      piecePorts P j ⟨v, (num j v).symm (finRotate _ (num j v p))⟩ := by
  simp [pieceTurn]

variable [Fintype J]

theorem portEquiv_successor (num : PieceNumbering P) (j : J) (v : (P j).Vertex)
    (p : (C.assemble P).Port ⟨j,v⟩) :
    C.portEquiv P j v ((C.assembleNumbering P num).successor ⟨j,v⟩ p) =
      (num j v).symm (finRotate _ (num j v (C.portEquiv P j v p))) := by
  let e := C.portEquiv P j v
  let n := num j v
  let a := finCongr (C.card_assemble_port P j v).symm
  change e (e.symm (n.symm (a.symm (finRotate _ (a (n (e p))))))) = n.symm _
  rw [e.apply_symm_apply, ← finCongr_rotate, Equiv.symm_apply_apply]

theorem dartEquiv_assemble_turn (num : PieceNumbering P) (p : C.Edge P × Bool) :
    C.dartEquiv P ((C.assembleNumbering P num).turn p) =
      Equiv.sigmaCongrRight (pieceTurn P num) (C.dartEquiv P p) := by
  suffices h : ∀ (v : Vertex P) (q : (C.assemble P).Port v),
      C.dartEquiv P ((C.assembleNumbering P num).turn q.val) =
        Equiv.sigmaCongrRight (pieceTurn P num) (C.dartEquiv P q.val) from h _ ⟨p,rfl⟩
  rintro ⟨j,v⟩ q
  rw [Numbering.turn_port, C.dartEquiv_port P j v q, C.dartEquiv_port, C.portEquiv_successor]
  exact congrArg (Sigma.mk j) (pieceTurn_port P num j v _).symm

omit [∀ j, Fintype (S j)]

/-- Rotate each vertex after switching along the edges of a local forest. -/
def turnAfterForest (num : (C.assemble P).Numbering) (f : ∀ j, Perm (PieceDart P j)) :
    Perm (C.Edge P × Bool) :=
  num.turn * (C.dartEquiv P).symm.permCongr (Equiv.sigmaCongrRight f)

theorem dartEquiv_turnAfterForest (num : (C.assemble P).Numbering)
    (t f : ∀ j, Perm (PieceDart P j))
    (ht : ∀ p, C.dartEquiv P (num.turn p) = Equiv.sigmaCongrRight t (C.dartEquiv P p))
    (p : C.Edge P × Bool) :
    C.dartEquiv P (C.turnAfterForest P num f p) =
      Equiv.sigmaCongrRight (fun j => t j * f j) (C.dartEquiv P p) := by
  simp only [turnAfterForest, mul_apply, ht, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

section OccurrenceCycles

open HyperbolicObstruction.PictureSwitch

variable {D I : Type*} {L : I → Type*}
    (e : D ≃ Σ i, L i) (g : Perm D) (p : ∀ i, Perm (L i))
    (h : ∀ d, e (g d) = Equiv.sigmaCongrRight p (e d))

include h

/-- An assembled orbit is classified by its occurrence and its local orbit. -/
theorem sameCycle_iff_pieceClass (x y : D) :
    g.SameCycle x y ↔ (⟨(e x).1,Quotient.mk _ (e x).2⟩ : Σ i, VertexClasses (p i)) =
      ⟨(e y).1,Quotient.mk _ (e y).2⟩ := by
  let c : (Σ i, L i) → Σ i, VertexClasses (p i) := fun d => ⟨d.1, Quotient.mk _ d.2⟩
  constructor
  · intro hh
    apply sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Σ i, VertexClasses (p i))))
      (j := fun d => c (e d)) ?_ hh)
    intro d
    rw [h]
    exact congrArg (Sigma.mk (e d).1) (Quotient.sound (SameCycle.rfl (f := p (e d).1)).apply_left)
  · have lift (i : I) (z : L i) : e.symm ⟨i,p i z⟩ = g (e.symm ⟨i,z⟩) := by
      apply e.injective
      simp only [h,Equiv.apply_symm_apply]
      rfl
    obtain ⟨⟨a,x⟩,rfl⟩ := e.symm.surjective x
    obtain ⟨⟨b,y⟩,rfl⟩ := e.symm.surjective y
    change c (e (e.symm ⟨a,x⟩)) = c (e (e.symm ⟨b,y⟩)) → _
    rw [e.apply_symm_apply, e.apply_symm_apply]
    intro he
    obtain rfl : a = b := congrArg Sigma.fst he
    exact semiconj_perm_sameCycle (j := fun z => e.symm ⟨a,z⟩) (lift a)
      (Quotient.exact (Sigma.mk.inj_iff.mp he).2.eq)

/-- When every local contour has a single orbit, two darts lie on the same
assembled contour precisely when their occurrences coincide. -/
theorem sameCycle_iff_piece (hc : ∀ i (x y : L i), (p i).SameCycle x y) (x y : D) :
    g.SameCycle x y ↔ (e x).1 = (e y).1 := by
  rw [sameCycle_iff_pieceClass e g p h]
  refine ⟨congrArg Sigma.fst, ?_⟩
  generalize e x = a; generalize e y = b
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  rintro rfl
  exact congrArg (Sigma.mk a) (Quotient.sound (hc a x y))

variable [Fintype D] [Fintype I] [∀ i, Fintype (L i)] [DecidableEq D] [∀ i, DecidableEq (L i)]

/-- The assembly cycle count is additive over its occurrence permutations. -/
theorem cycles_of_piecePerm : cycles g = ∑ i, cycles (p i) := by
  let (i : I) := Fintype.ofFinite (VertexClasses (p i))
  let c : D → Σ i, VertexClasses (p i) := fun x => ⟨(e x).1, Quotient.mk _ (e x).2⟩
  have hs : Function.Surjective c := by
    rintro ⟨i,q⟩
    obtain ⟨d,rfl⟩ := Quotient.exists_rep q
    let cls : (Σ i, L i) → Σ i, VertexClasses (p i) := fun z => ⟨z.1, Quotient.mk _ z.2⟩
    exact ⟨e.symm ⟨i,d⟩, congrArg cls (e.apply_symm_apply _)⟩
  rw [cycles_of_classifier g c (sameCycle_iff_pieceClass e g p h) hs, Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cycles_eq_card_classes,Nat.card_eq_fintype_card]

end OccurrenceCycles

end StubPairing

namespace PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
  (C : StubPairing (fun j => (R j).shape.Stub))

/-- The old records rotate by the successor in each recorded list of slots. -/
def recordTurn (j : J) : Perm (StubPairing.PieceDart (pieces R) j) :=
  (R j).shape.endEquiv.symm.permCongr (Equiv.sigmaCongrRight fun _ => finRotate _)

theorem namedDarts_port (v : vertices R) (p : (graph R C).Port v) :
    namedDarts R C p.val = ⟨v, slotEquiv R C v p⟩ := by
  obtain ⟨w,i⟩ := v
  have ho := (namedDarts_owner R C p.val).trans p.property
  have hv := slotEquiv_val R C p
  generalize namedDarts R C p.val = q at ho hv ⊢
  obtain ⟨q,k⟩ := q
  obtain rfl : q = ⟨w,i⟩ := ho
  exact congrArg (Sigma.mk _) (Fin.ext hv.symm)

variable [Fintype J] (r : vertices R) (hc : (graph R C).ConnectedFrom r)

theorem namedDarts_asMap_turn (p : C.Edge (pieces R) × Bool) :
    namedDarts R C ((asMap R C r hc).num.turn p) =
      Equiv.sigmaCongrRight (fun _ => finRotate _) (namedDarts R C p) := by
  let M := asMap R C r hc
  suffices h : ∀ v (q : (graph R C).Port v), namedDarts R C (M.num.turn q.val) =
      Equiv.sigmaCongrRight (fun _ => finRotate _) (namedDarts R C q.val) from h _ ⟨p,rfl⟩
  intro v q
  rw [M.num.turn_port q, namedDarts_port R C v q, namedDarts_port R C v (M.num.successor v q)]
  apply congrArg (Sigma.mk v)
  have deg : ((R v.1).shape.typeAt v.2).degree.val = Fintype.card ((graph R C).Port v) := by
    rw [Fintype.card_congr (slotEquiv R C v), Fintype.card_fin]
  let e := slotEquiv R C v
  let a := finCongr deg
  change e (e.symm (a.symm (finRotate _ (a (e q))))) = _
  rw [e.apply_symm_apply, ← finCongr_rotate, Equiv.symm_apply_apply]

/-- In occurrence coordinates the old map turns entirely inside its record. -/
theorem dartEquiv_asMap_turn (p : C.Edge (pieces R) × Bool) :
    C.dartEquiv (pieces R) ((asMap R C r hc).num.turn p) =
      Equiv.sigmaCongrRight (recordTurn R) (C.dartEquiv (pieces R) p) := by
  let e := C.dartEquiv (pieces R)
  let n := namedDarts R C
  apply (e.symm.trans n).injective
  change n (e.symm (e _)) = n (e.symm _)
  rw [e.symm_apply_apply, namedDarts_asMap_turn]
  change _ = ((e.symm.trans n) (Equiv.sigmaCongrRight (recordTurn R) (e p)))
  suffices h : ∀ d, Equiv.sigmaCongrRight (fun _ => finRotate _) ((e.symm.trans n) d) =
      (e.symm.trans n) (Equiv.sigmaCongrRight (recordTurn R) d) by
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using h (e p)
  rintro ⟨j,d⟩
  dsimp only [e, n, namedDarts, Equiv.trans_apply]
  simp only [Equiv.apply_symm_apply]
  change (⟨⟨j,((R j).shape.endEquiv d).1⟩, finRotate _ ((R j).shape.endEquiv d).2⟩ :
      Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val) =
    ⟨⟨j, ((R j).shape.endEquiv (recordTurn R j d)).1⟩, ((R j).shape.endEquiv (recordTurn R j d)).2⟩
  have ht : (R j).shape.endEquiv (recordTurn R j d) = Equiv.sigmaCongrRight
      (fun _ => finRotate _) ((R j).shape.endEquiv d) := (R j).shape.endEquiv.apply_symm_apply _
  rw [ht]
  rfl

end PatchRecord
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_TrivalentVertexCycles
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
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
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch
namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)

/-- The three positions at a branch form exactly one vertex cycle. -/
theorem cycles_positiveTurn (h : [] ∈ t.branchAddresses) :
    cycles (t.positiveTurn h) = Fintype.card t.Role := by
  let e := (t.treeEndEquiv h).trans (sigmaEquivProd t.Role (Option Bool)).symm
  have turn (a : t.TreeEnd) :
      e (t.positiveTurn h a) = Equiv.sigmaCongrRight (fun _ : t.Role => positivePosition) (e a) := by
    simp only [e, positiveTurn, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  apply cycles_of_classifier _ (fun a => (e a).1)
    (PortGraph.StubPairing.sameCycle_iff_piece e _ _ turn (fun _ => positivePosition_sameCycle))
  exact fun v => ⟨e.symm ⟨v,none⟩, congrArg Sigma.fst (e.apply_symm_apply _)⟩

/-- Each internal wire contributes both its darts to the support; every stub is fixed. -/
theorem internalPairing_support_card :
    t.internalPairing.support.card = 2 * Fintype.card t.InternalWire := by
  have hs : t.internalPairing.support =
      Finset.univ.map (Function.Embedding.inl : t.InternalWire × Bool ↪ t.TreeEnd) := by
    ext e
    rcases e with ⟨w, _ | _⟩ | s <;> simp [internalPairing, mem_support, Finset.mem_map]
  rw [hs, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarSurgery_PlanarFirstReturn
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

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D S : Type*} [Fintype D] (p : Perm D) (j : S ↪ D)

variable (hc : Covers p j)

variable [Fintype S]

variable (e : Perm S) (g : Perm D) (hedge : ∀ s, g (j s) = p (j (e s)))
  (hghost : ∀ x, x ∉ Set.range j → g x = p x)

include hedge hghost in
/-- Close up the external stubs using their prescribed pairing. Ports in the
interior of an arc encounter the same next stub before and after closing. -/
def faceEquiv : Quotient (SameCycle.setoid g) ≃ Quotient (SameCycle.setoid (onStubs p j hc * e)) := by
  let q := onStubs p j hc * e
  have forward : SameCycle.setoid g ≤ (SameCycle.setoid q).comap (firstStub p j hc) := by
    apply sameCycle_le_of_apply
    intro x
    change q.SameCycle (firstStub p j hc x) (firstStub p j hc (g x))
    by_cases h : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := h
      rw [firstStub_mark, hedge]
      exact (SameCycle.rfl (f := q) (x := s)).apply_right
    · rw [hghost x h, firstStub_advance p j hc h]
  have backward : SameCycle.setoid q ≤ (SameCycle.setoid g).comap j := by
    apply sameCycle_le_of_apply
    intro s
    apply (SameCycle.rfl (f := g) (x := j s)).apply_right.trans
    rw [hedge]
    exact full_firstStub p j hc g hghost _
  refine ⟨Quotient.map (firstStub p j hc) (fun _ _ h => forward h),
    Quotient.map j (fun _ _ h => backward h), ?_, ?_⟩
  · intro x
    induction x using Quotient.inductionOn with
    | h x => exact Quotient.sound (full_firstStub p j hc g hghost x).symm
  · intro s
    induction s using Quotient.inductionOn with
    | h s => exact congrArg (Quotient.mk _) (firstStub_mark p j hc s)

include hedge hghost in
theorem cycles_close [DecidableEq D] [DecidableEq S] :
    cycles g = cycles (onStubs p j hc * e) := by
  rw [cycles_eq_card_classes, cycles_eq_card_classes]
  exact_mod_cast Nat.card_congr (faceEquiv p j hc e g hedge hghost)

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarSurgery_PlanarReturnWord
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D S : Type*} [DecidableEq D] [Fintype D]
    (p : Perm D) (j : S ↪ D) (hc : Covers p j)
    (read : D → Option S) (hr : Function.IsPartialInv j read)

include hr in
/-- Along an arc ending at a marked dart, the scan stops at the first
surviving letter. The unscanned suffix closes the cyclic word. -/
theorem firstStub_arc (s : S) (xs tail : List D)
    (h : IsBoundary p (xs ++ j s :: tail)) :
    firstStub p j hc (xs.headD (j s)) = (xs.filterMap read).headD s := by
  induction xs generalizing tail with
  | nil => simp
  | cons x xs ih =>
    rw [List.headD_cons]
    cases hx : read x with
    | some t =>
      obtain rfl := (hr t x).mp hx
      simp [hx]
    | none =>
      have hnot : x ∉ Set.range j := by
        rintro ⟨t,rfl⟩
        rw [hr.eq] at hx
        contradiction
      have step : p x = xs.headD (j s) := by
        cases xs with
        | nil => exact (h.turn x List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
        | cons y ys => exact (h.turn x List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
      have hturn : IsBoundary p (xs ++ j s :: (tail ++ [x])) := by
        simpa only [List.append_assoc, List.cons_append] using
          IsBoundary.rotate_append (l := [x]) (r := xs ++ j s :: tail) h
      rw [← firstStub_advance p j hc hnot, step, ih _ hturn]
      simp [hx]

variable [Fintype S] [DecidableEq S]

include hr in
omit [DecidableEq S] in
theorem firstStub_after_head (s : S) (xs : List D) (h : IsBoundary p (j s :: xs)) :
    onStubs p j hc s = (xs.filterMap read).headD s := by
  rw [onStubs_apply]
  cases xs with
  | nil =>
    have hfix : p (j s) = j s := by simpa using h.turn (j s) List.mem_cons_self
    simp [hfix]
  | cons x xs =>
    have step := (h.turn (j s) List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
    rw [step]
    exact firstStub_arc p j hc read hr s (x::xs) []
      (IsBoundary.rotate_append (l := [j s]) (r := x::xs) h)

include hr in
/-- Reading just the named stubs gives a boundary of the first-return
permutation in the original orientation, including empty and singleton words. -/
theorem onStubs_boundary_of_read {w : List D} (h : IsBoundary p w) :
    IsBoundary (onStubs p j hc) (w.filterMap read) := by
  have hn := filter_nodup j read hr h.nodup
  refine ⟨hn, ?_⟩
  intro s hs
  obtain ⟨x,hx,hread⟩ := List.mem_filterMap.mp hs
  obtain rfl := (hr s x).mp hread
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hx
  let tail := r ++ l
  have hb : IsBoundary p (j s :: tail) :=
    IsBoundary.rotate_append (l := l) (r := j s :: r) h
  have rot : (List.filterMap read (l ++ j s :: r)) ~r (s :: tail.filterMap read) := by
    simp only [List.filterMap_append,List.filterMap_cons,hr.eq,tail]
    exact List.isRotated_append
  rw [List.formPerm_eq_of_isRotated hn rot, firstStub_after_head p j hc read hr s tail hb]
  have hnod := rot.nodup_iff.mp hn
  cases he : tail.filterMap read with
  | nil => simp
  | cons a as =>
    rw [he] at hnod
    exact (List.formPerm_apply_head _ _ _ hnod).symm

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_TrivalentNamedForest
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # First return of the actual tree forest in named dart coordinates

Turning at the vertices and crossing all the internal wires follows the disk
boundary. Reading the named stubs along this orbit gives the cyclic permutation
of the original boundary list.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PlanarPatch.TrivalentTree
open PlanarSurgery

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)

abbrev NamedEnd (S : Type*) := (t.InternalWire × Bool) ⊕ S

/-- Name the boundary stubs, preserving both darts of each internal edge. -/
def nameEnds (e : t.Stub ≃ S) : t.TreeEnd ≃ t.NamedEnd S := Equiv.sumCongr (.refl _) e

variable (h : [] ∈ t.branchAddresses) (e : t.Stub ≃ S)

/-- The vertex rotation in the original boundary names. -/
def namedTurn : Perm (t.NamedEnd S) := (t.nameEnds e).permCongr (t.positiveTurn h)

/-- The internal forest involution in the names of the closed occurrence. -/
def namedMate (S : Type*) : Perm (t.NamedEnd S) := Equiv.sumCongr PortGraph.cross (Equiv.refl S)

theorem nameEnds_turn (a : t.TreeEnd) :
    t.nameEnds e (t.positiveTurn h a) = t.namedTurn h e (t.nameEnds e a) := by simp [namedTurn]

theorem nameEnds_mate (a : t.TreeEnd) :
    t.nameEnds e (t.internalPairing a) = t.namedMate S (t.nameEnds e a) := by
  rcases a with ⟨w,b⟩ | s <;> rfl

theorem nameEnds_diskTurn (a : t.TreeEnd) :
    t.nameEnds e (t.diskTurn h a) = (t.namedTurn h e * t.namedMate S) (t.nameEnds e a) := by
  rw [diskTurn, mul_apply, mul_apply, nameEnds_turn, nameEnds_mate]

/-- The tree disk visits all occurrence darts in a single orbit. -/
theorem sameCycle_namedContour (a b : t.NamedEnd S) :
    (t.namedTurn h e * t.namedMate S).SameCycle a b := by
  obtain ⟨a,rfl⟩ := (t.nameEnds e).surjective a
  obtain ⟨b,rfl⟩ := (t.nameEnds e).surjective b
  exact semiconj_perm_sameCycle (t.nameEnds_diskTurn h e)
    ((t.diskWalk_isBoundary h).sameCycle (t.diskWalk_all h a) (t.diskWalk_all h b))

/-- Every contour reaches a named boundary stub, including the root output stub. -/
theorem covers_namedContour : Covers (t.namedTurn h e * t.namedMate S) (.inr : S ↪ t.NamedEnd S) :=
  fun a => ⟨e none, t.sameCycle_namedContour h e a _⟩

def readNamed (a : t.NamedEnd S) : Option S := Sum.elim (fun _ => none) some a

theorem readNamed_partialInv :
    Function.IsPartialInv (.inr : S ↪ t.NamedEnd S) (t.readNamed (S := S)) := by
  rintro s (p | s')
  · simp [readNamed]
  · simp [readNamed, eq_comm]

theorem namedWord (out : V) (nd : (out :: t.labels).Nodup)
    (all : ∀ v, v ∈ out :: t.labels) :
    (((t.diskWalk h).map (t.nameEnds (t.stubNames out nd all))).filterMap t.readNamed) =
      out :: t.labels := by
  rw [← t.diskWalk_namedStubs h out nd all, List.map_filterMap, List.filterMap_map]
  congr 1
  funext a
  cases a <;> rfl

/-- First return to the named boundary runs through the output and then the
ordered input names, including the closing step back to the output. -/
theorem onStubs_namedContour [Fintype V] [DecidableEq V] (out : V)
    (nd : (out :: t.labels).Nodup) (all : ∀ v, v ∈ out :: t.labels) :
    let names := t.stubNames out nd all
    onStubs (t.namedTurn h names * t.namedMate V) .inr (t.covers_namedContour h names) =
      (out :: t.labels).formPerm := by
  let e := t.stubNames out nd all
  have hw := (t.diskWalk_isBoundary h).map (t.nameEnds e) (t.nameEnds e).injective (t.nameEnds_diskTurn h e)
  have hr := onStubs_boundary_of_read _ _ (t.covers_namedContour h e)
    t.readNamed (t.readNamed_partialInv (S := V)) hw
  rw [show (((t.diskWalk h).map (t.nameEnds e)).filterMap t.readNamed) = out :: t.labels from
    t.namedWord h out nd all] at hr
  apply Equiv.ext
  exact fun v => hr.turn v (all v)

/-- Every internal edge merges two successive vertex cycles. The final contour
has one cycle and the edge pairing moves two darts per merge. -/
theorem namedForest_euler [Fintype S] :
    2 * (cycles (t.namedTurn h e) - cycles (t.namedTurn h e * t.namedMate S)) =
      ((t.namedMate S).support.card : ℤ) := by
  have ht := (cycles_equiv _ _ (t.nameEnds e) (t.nameEnds_turn h e)).symm.trans
    (t.cycles_positiveTurn h)
  have hdisk := (t.diskWalk_isBoundary h).cycles_eq_one (t.diskWalk_all h)
    (List.ne_nil_of_mem (t.diskWalk_all h (.inr none)))
  have hc := (cycles_equiv _ _ (t.nameEnds e) (t.nameEnds_diskTurn h e)).symm.trans hdisk
  have hs (a : t.TreeEnd) :
      a ∈ t.internalPairing.support ↔ t.nameEnds e a ∈ (t.namedMate S).support := by
    simp only [mem_support, ← nameEnds_mate]
    exact (not_congr (t.nameEnds e).injective.eq_iff).symm
  have hcard := Fintype.card_congr ((t.nameEnds e).subtypeEquiv hs)
  simp only [Fintype.card_coe] at hcard
  have hr := t.card_internalWire_add_one h
  have hi := t.internalPairing_support_card
  omega

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_TrivalentRoleCoefficients
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_input _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_output _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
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
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_TrivalentOpenContraction
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leafPaths_length _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.owner_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openChildEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.position_openOutputEnd _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_input _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.stubNames_output _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map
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
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_TrivalentOpenNetwork
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The open tensor network of a trivalent tree

Slots zero, one, and two read the output, left input, and right input of the
original coefficient tensor. Interior edges share a padded alphabet. Each
external stub may have its own alphabet and supplies its index via `read`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {V K : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
variable (h : [] ∈ t.branchAddresses) (D : ℕ) {A : t.Stub → Type}
variable (read : (s : t.Stub) → A s → ℕ)

/-- Natural indices on the three ordered slots of one actual table. -/
def localCoordinate (v : t.Role) (a : t.internalGraph.Port v → Fin D)
    (s : (e : {s : t.Stub // t.attach h s = v}) → A e.val) (i : Fin 3) : ℕ :=
  Sum.elim (fun p => (a p).val) (fun p => read p.val (s p)) ((t.openSlotEquiv h v).symm i)

/-- The original tensor zero-extended to arbitrary slot indices. -/
def slotTensor [CommSemiring K] (v : t.Role) (z : Fin 3 → ℕ) : K :=
  (t.branchAt v).paddedCoeff (z 0) (z 1) (z 2)

/-- A genuine open network with the incidence graph and local order of the tree. -/
def openNetwork [CommSemiring K] : OpenNetwork t.Stub A K where
  Vertex := t.Role
  Wire := t.InternalWire
  graph := t.internalGraph
  Index _ := Fin D
  attach := t.attach h
  table v a s := t.slotTensor v (t.localCoordinate h D read v a s)

def globalRead (y : t.InternalWire → Fin D) (z : (s : t.Stub) → A s) : t.TreeEnd → ℕ
  | .inl (w,_) => (y w).val
  | .inr s => read s (z s)

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PortWiringClass
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofPower_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Relocation.MovingTensor.ofRaw_grouped _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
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

variable {V E : Type} (G : PortGraph V E) (K : Type*) [Field K] [Fintype V] [Nonempty V]
    [Fintype E] (A : E → Type) [∀ e, Fintype (A e)]

/-- One leg per vertex records exactly the wire values at all of its ports. -/
def rawWiring : Raw.{0} V K where
  Leg := G.State A
  finiteLeg _ := inferInstance
  coeff := G.wiring A

/-- An individual wire is the common-label diagonal on its two endpoints. -/
def edgeRaw (e : E) : Raw.{0} V K :=
  (Raw.diagonal (Fin 2) K (A e)).group ![G.tail e, G.head e]

omit [Fintype V] [Nonempty V] [Fintype E] in
theorem vertex_bit (e : E) (j : Fin 2) :
    G.vertex e (endBit j) = ![G.tail e, G.head e] j := by fin_cases j <;> rfl

def splitPorts (v : V) : G.State A v ≃ ((e : E) → (G.edgeRaw K A e).Leg v) where
  toFun x e j := x ⟨(e,endBit j.val),(G.vertex_bit e j.val).trans j.property⟩
  invFun y p := y p.val.1 ⟨endIndex p.val.2, by
    rw [← G.vertex_bit, bit_index]; exact p.property⟩
  left_inv x := by
    funext ⟨⟨e,b⟩,h⟩
    cases b <;> rfl
  right_inv x := by
    funext e j
    dsimp
    exact congrArg (x e) (Subtype.ext (index_bit _))

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_BoundedPatchReplacementClosure
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.label_transpose _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CornerTable.value_transpose _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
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

variable {V E B J : Type*} (G : PortGraph V E) (attach : B → V) (order : V ⊕ B ≃ J)

/-- The closed incidence graph, with a new wire leading to each named stub. -/
def closeStubs : PortGraph J (E ⊕ B) where
  tail := Sum.elim (fun e => order (.inl (G.tail e))) (fun b => order (.inl (attach b)))
  head := Sum.elim (fun e => order (.inl (G.head e))) (fun b => order (.inr b))

@[simp] theorem closeStubs_vertex_inl (e : E) (b : Bool) :
    (G.closeStubs attach order).vertex (.inl e) b = order (.inl (G.vertex e b)) := by cases b <;> rfl

/-- Local ports of the closed graph correspond exactly to the old internal ports and stubs. -/
def closeOriginalPorts (v : V) : G.Port v ⊕ {b // attach b = v} ≃
    (G.closeStubs attach order).Port (order (.inl v)) where
  toFun
    | .inl p => ⟨(.inl p.1.1, p.1.2), by simp [p.2]⟩
    | .inr b => ⟨(.inr b.1, false), congrArg (fun t => order (.inl t)) b.2⟩
  invFun p := by
    obtain ⟨⟨e,b⟩,h⟩ := p
    rcases e with e | s
    · exact .inl ⟨(e,b), by simpa using h⟩
    · cases b with
      | false => exact .inr ⟨s, Sum.inl.inj (order.injective h)⟩
      | true => cases order.injective h
  left_inv p := by rcases p with ⟨⟨e,b⟩,h⟩ | ⟨s,h⟩ <;> rfl
  right_inv p := by
    obtain ⟨⟨e,b⟩,h⟩ := p
    rcases e with e | s
    · rfl
    · cases b with
      | false => rfl
      | true => cases order.injective h

def closeStubPort (b : B) : (G.closeStubs attach order).Port (order (.inr b)) :=
  ⟨(.inr b, true),rfl⟩

/-- Tables with homogeneous internal and free indices. -/
abbrev StubTable (D R : Type*) :=
  (v : V) → (G.Port v → D) → ({b : B // attach b = v} → D) → R

/-- Sum the internal indices of a patch, holding its named exterior indices fixed. -/
def openValue {D R : Type*} [Fintype E] [Fintype V] [Fintype D] [CommSemiring R]
    (u : G.StubTable attach D R) (x : B → D) : R :=
  ∑ y : E → D, ∏ v, u v (G.atVertex y v) (fun b => x b.1)

def closedCorners {R : Type*} [CommSemiring R] {q : ℕ} (u : G.StubTable attach (Fin q) R)
    (i : J) : CornerTable R (fun _ : B => q) ((G.closeStubs attach order).Port i → Fin q) :=
  Equiv.piCongrLeft (fun i => CornerTable R (fun _ : B => q)
    ((G.closeStubs attach order).Port i → Fin q)) order
    (fun vb => match vb with
      | .inl v => .scalar (fun a => u v (fun p => a (G.closeOriginalPorts attach order v (.inl p)))
          (fun b => a (G.closeOriginalPorts attach order v (.inr b))))
      | .inr b => .stub b (fun a c => if a (G.closeStubPort attach order b) = c then 1 else 0)) i

@[simp] theorem closedCorners_inl {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (v : V) :
    G.closedCorners attach order u (order (.inl v)) =
    .scalar (fun a => u v (fun p => a (G.closeOriginalPorts attach order v (.inl p)))
      (fun b => a (G.closeOriginalPorts attach order v (.inr b)))) := by
  apply Equiv.piCongrLeft_apply_apply

@[simp] theorem closedCorners_inr {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (b : B) :
    G.closedCorners attach order u (order (.inr b)) =
    .stub b (fun a c => if a (G.closeStubPort attach order b) = c then 1 else 0) := by
  apply Equiv.piCongrLeft_apply_apply

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_TrivalentNamedNetwork
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Boundary names and external widths in a trivalent replacement

The uniform table uses the padded internal width on every wire. A boundary
port keeps its original width by assigning zero to any entry outside that
range. On the original boundary assignments the network evaluates the tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {K V S : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
variable (h : [] ∈ t.branchAddresses) (D U : ℕ) (e : S ≃ t.Stub)

/-- Local table in the three ordered slots, after renaming stubs and padding their indices. -/
def namedTable [CommSemiring K] : t.internalGraph.StubTable (t.attach h ∘ e) (Fin D) K :=
  fun v a s => if ∀ b, (s b).val < U then
    t.slotTensor v (fun i => Sum.elim (fun p => (a p).val) (fun b => (s b).val)
      ((t.namedSlotEquiv h e v).symm i)) else 0

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarSurgery_PlanarForestEuler
attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.componentDarts_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_dual _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_edge _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_euler _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_face _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_vertex _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_face_right _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_left _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_middle _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.triangulation_vertex_right _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euler's equation after retaining patch forests

A forest band joins two vertex cycles. Each such band decreases the number of
vertices by one and accounts for two darts. In the disk contour model the
only other retained bands are the exterior wires. Counting with these literal
subpairings works even when redundant edges of the old patch were loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarSurgery
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D : Type*} [DecidableEq D] [Fintype D]

theorem swap_count_lower (p : Perm D) (l : List (D × D)) :
    cycles p - l.length ≤ cycles (p * swaps l) := by
  induction l generalizing p with
  | nil => simp [swaps]
  | cons ab l ih =>
    have h := ih (p * swap ab.1 ab.2)
    have hstep : cycles p - 1 ≤ cycles (p * swap ab.1 ab.2) := by
      by_cases he : ab.1 = ab.2
      · rw [he,show swap ab.2 ab.2 = 1 from swap_self _, mul_one]
        omega
      by_cases hs : p.SameCycle ab.1 ab.2
      · rw [cycles_split_right p he hs]
        omega
      · have := cycles_merge_right p hs
        omega
    change cycles p - _ ≤ cycles (p * (swap ab.1 ab.2 * swaps l))
    rw [← mul_assoc]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem swaps_support_le (l : List (D × D)) :
    (swaps l).support.card ≤ 2 * l.length := by
  induction l with
  | nil => simp [swaps]
  | cons ab l ih =>
    have hb : (swap ab.1 ab.2).support.card ≤ 2 := by
      by_cases he : ab.1 = ab.2
      · simp [he]
      · rw [card_support_swap he]
    have h := (Finset.card_le_card (support_mul_le (swap ab.1 ab.2) (swaps l))).trans
      (Finset.card_union_le _ _)
    change (swap ab.1 ab.2 * swaps l).support.card ≤ _
    simp only [List.length_cons]
    omega

omit [Fintype D] in
/-- Any product of actual paired-wire swaps fixes a dart or sends it to its partner. -/
theorem swaps_paired_sub (q : Perm D) (sq : q*q = 1) (l : List (D × D))
    (paired : ∀ ab ∈ l, q ab.1 = ab.2) (x : D) : swaps l x = x ∨ swaps l x = q x := by
  have inv (a : D) : q (q a) = a := congrArg (fun f : Perm D => f a) sq
  have one {a b : D} (hab : q a = b) (z : D) : swap a b z = z ∨ swap a b z = q z := by
    by_cases ha : z = a
    · subst z; exact Or.inr ((swap_apply_left a b).trans hab.symm)
    by_cases hb : z = b
    · subst z; exact Or.inr ((swap_apply_right a b).trans (hab ▸ inv a).symm)
    exact Or.inl (swap_apply_of_ne_of_ne ha hb)
  induction l with
  | nil => exact Or.inl rfl
  | cons ab l ih =>
    have h := one (paired ab List.mem_cons_self) (swaps l x)
    change swap ab.1 ab.2 (swaps l x) = x ∨ swap ab.1 ab.2 (swaps l x) = q x
    rcases ih (fun cd hm => paired cd (List.mem_cons_of_mem _ hm)) with he | he
    · simpa only [he] using h
    · rw [he] at h ⊢
      exact (h.imp_right fun hh => hh.trans (inv x)).symm

omit [Fintype D] in
/-- The paired ports may include fixed stubs. Every partial product of the
actual wire swaps remains an involution on the same named ports. -/
theorem swaps_paired_sq (q : Perm D) (sq : q*q = 1) (l : List (D × D))
    (paired : ∀ ab ∈ l, q ab.1 = ab.2) : swaps l * swaps l = 1 := by
  ext x
  have inv : q (q x) = x := congrArg (fun f : Perm D => f x) sq
  rcases swaps_paired_sub q sq l paired x with he | he
  · simp [mul_apply,he]
  · change swaps l (swaps l x) = x
    rw [he]
    rcases swaps_paired_sub q sq l paired (q x) with hh | hh
    · exact hh.trans ((swaps l).injective (he.trans hh.symm)).symm
    · exact hh.trans inv

/-- Each retained edge joins distinct vertex cycles. If its swaps are
disjoint actual edge pairs, the cycle drop counts exactly half the support. -/
theorem forest_support_card_of_sq (v : Perm D) (l : List (D × D))
    (sq : let f := swaps (forestEdges (SameCycle.setoid v) l); f*f = 1) :
    (swaps (forestEdges (SameCycle.setoid v) l)).support.card =
      2 * (forestEdges (SameCycle.setoid v) l).length := by
  let t := forestEdges (SameCycle.setoid v) l
  let f := swaps t
  obtain ⟨pairs, hp, hn, _⟩ := involution_pairs f sq
  change swaps pairs = f at hp
  have lower := swap_count_lower v pairs
  rw [hp] at lower
  have upper := forestEdges_cycles v (SameCycle.setoid v) le_rfl l
  change cycles (v * f) = cycles v - t.length at upper
  have small := swaps_support_le t
  change f.support.card ≤ 2 * t.length at small
  change f.support.card = 2 * t.length
  omega

omit [DecidableEq D] in
theorem setoid_disjoint_mul {f e : Perm D} (dis : f.Disjoint e) :
    SameCycle.setoid (f*e) = SameCycle.setoid f ⊔ SameCycle.setoid e := by
  apply le_antisymm (sameCycle_mul_le le_sup_left le_sup_right)
  have left {s t : Perm D} (hst : s.Disjoint t) : SameCycle.setoid s ≤ SameCycle.setoid (s*t) := by
    apply sameCycle_le_of_apply
    intro x
    rcases hst x with h | h
    · rw [h]
    · have h' : (s*t) x = s x := by simp only [mul_apply,h]
      rw [← h']
      exact SameCycle.rfl.apply_right
  exact sup_le (left dis) (dis.commute.eq ▸ left dis.symm)

variable (M : PictureMap D)

/-- Algebraic form of forest contraction for disjoint forest and exterior
subpairings. The contracted vertex cycles are the components of the forest. -/
theorem subpairing_forest_euler (f e : Perm D)
    (hf : ∀ x, f x = x ∨ f x = M.edge x) (he : ∀ x, e x = x ∨ e x = M.edge x)
    (dis : f.Disjoint e)
    (hcy : cycles (M.vertex*f) = cycles M.vertex - (f.support.card : ℤ)/2)
    (hspan : SameCycle.setoid (M.vertex*f) = SameCycle.setoid M.vertex ⊔ SameCycle.setoid f)
    (hs : M.GenusZero) :
    cycles (M.vertex*f) + cycles ((M.vertex*f)*e) - (e.support.card : ℤ)/2 =
      2 * (Nat.card (Quotient (SameCycle.setoid (M.vertex*f) ⊔ SameCycle.setoid e)) : ℤ) := by
  have h := M.subpairing_euler (f*e) (M.subpairing_mul f e hf he) hs
  obtain ⟨l,_,hl,_⟩ := involution_pairs f (M.subpairing_sq f hf)
  rw [setoid_disjoint_mul dis,← sup_assoc,← hspan,dis.card_support_mul,Nat.cast_add,
    ← mul_assoc] at h
  omega

/-- If every internal edge is a forest edge, the contour Euler equation
also implies sphericity of the original ribbon map. -/
theorem forest_euler_iff_of_full (f e : Perm D)
    (hf : ∀ x, f x = x ∨ f x = M.edge x) (dis : f.Disjoint e) (full : f*e = M.edge)
    (hcy : cycles (M.vertex*f) = cycles M.vertex - (f.support.card : ℤ)/2) :
    (cycles (M.vertex*f) + cycles ((M.vertex*f)*e) - (e.support.card : ℤ)/2 =
      2 * (Nat.card (Quotient M.components) : ℤ)) ↔ M.GenusZero := by
  have hD : M.edge.support = Finset.univ := by ext x; simp [mem_support,M.edge_ne]
  have hadd := dis.card_support_mul
  rw [full, hD, Finset.card_univ] at hadd
  obtain ⟨l,_,hl,_⟩ := involution_pairs f (M.subpairing_sq f hf)
  have hface : (M.vertex*f)*e = M.face := by
    rw [mul_assoc,full,PictureMap.vertex,mul_assoc,M.edge_sq,mul_one]
  rw [hface,hcy,PictureMap.GenusZero,PictureMap.euler]
  omega

variable {P : Type*} [DecidableEq P] (k : D → P)

/-- Inputs in occurrence coordinates: the contour has one cycle per
occurrence, forest darts stay in their occurrence, and the exterior
pairing crosses exactly at the old cut wires. -/
theorem forest_euler_of_fibers (f e : Perm D)
    (hf : ∀ x, f x = x ∨ f x = M.edge x)
    (hv : ∀ x, k (M.vertex x) = k x) (hk : ∀ x, k (f x) = k x)
    (he : ∀ x, e x = if k x = k (M.edge x) then x else M.edge x)
    (orbit : ∀ x y, (M.vertex*f).SameCycle x y ↔ k x = k y)
    (hcy : cycles (M.vertex*f) = cycles M.vertex - (f.support.card : ℤ)/2)
    (hs : M.GenusZero) :
    cycles (M.vertex*f) + cycles ((M.vertex*f)*e) - (e.support.card : ℤ)/2 =
      2 * (Nat.card (Quotient M.components) : ℤ) := by
  have esub (x : D) : e x = x ∨ e x = M.edge x := by rw [he]; split <;> simp
  have dis : f.Disjoint e := by
    intro x
    rcases hf x with h | h
    · exact Or.inl h
    · have heq := hk x
      rw [h] at heq
      exact Or.inr (by simp [he,heq.symm])
  have span : SameCycle.setoid (M.vertex*f) = SameCycle.setoid M.vertex ⊔ SameCycle.setoid f := by
    apply le_antisymm (sameCycle_mul_le le_sup_left le_sup_right)
    exact sup_le (sameCycle_le_of_apply fun x => (orbit _ _).mpr (hv x).symm)
      (sameCycle_le_of_apply fun x => (orbit _ _).mpr (hk x).symm)
  have sub {q : Perm D} (h : ∀ x, q x = x ∨ q x = M.edge x) : SameCycle.setoid q ≤ M.components := by
    apply sameCycle_le_of_apply
    intro x
    rcases h x with h | h <;> rw [h]
    exact M.edge_le_components SameCycle.rfl.apply_right
  have hcomp : SameCycle.setoid (M.vertex*f) ⊔ SameCycle.setoid e = M.components := by
    apply le_antisymm
    · rw [span]
      exact sup_le (sup_le M.vertex_le_components (sub hf)) (sub esub)
    · apply sup_le
      · rw [span]
        exact le_sup_of_le_left le_sup_left
      · apply sameCycle_le_of_apply
        intro x
        by_cases h : k x = k (M.edge x)
        · exact (show SameCycle.setoid (M.vertex*f) ≤ _ from le_sup_left) ((orbit x _).mpr h)
        · have hx : e x = M.edge x := by simp [he,h]
          exact (show SameCycle.setoid e ≤ _ from le_sup_right)
            (hx ▸ SameCycle.rfl.apply_right (f := e) (x := x))
  rw [← hcomp]
  exact subpairing_forest_euler M f e hf esub dis hcy span hs

end PlanarSurgery
end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPatchWiring
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Placing port equality checks on triangulation edges

One separator table checks every original wire with those endpoints. This
includes parallel wires in either direction. A wire having a singleton state
space is automatically consistent.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

variable {n : ℕ} {E K : Type*} [CommSemiring K]
variable (G : PortGraph (Fin n) E) (A : E → Type*) (S : ℕ → Type*)
variable (read : (i : Fin n) → S i.val → G.State A i)

/-- Sorted integer endpoints used to assign a wire its triangulation edge. -/
def sortedEnds (e : E) : ℕ × ℕ :=
  (min (G.tail e).val (G.head e).val, max (G.tail e).val (G.head e).val)

def checkForward (u v : ℕ) (x : S u) (y : S v) : Prop :=
  ∀ (e : E) (hu : (G.tail e).val = u) (hv : (G.head e).val = v),
    read (G.tail e) (hu.symm ▸ x) ⟨(e,false),rfl⟩ =
      read (G.head e) (hv.symm ▸ y) ⟨(e,true),rfl⟩

/-- Local equality factor at a triangulation edge. Each direction checks the
fiber of wires with the indicated tail and head. -/
def edgeFactor (u v : ℕ) (x : S u) (y : S v) : K :=
  if G.checkForward A S read u v x y ∧ G.checkForward A S read v u y x then 1 else 0

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PortChordWidths
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Collecting parallel port-graph wires into chord widths -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph

noncomputable section

open SiteTensor ChordGraph
open scoped BigOperators Classical

variable {k : ℕ} {E : Type} [Fintype E] (G : PortGraph (Fin k) E)

/-- Sort the two endpoints of a non-loop edge. A loop has both ends at one
site, so its entire tensor is a local vector. -/
def chordWidth (e : E) (w : ℕ) : Widths k :=
  if h : G.tail e < G.head e then Finsupp.single ⟨(G.tail e, G.head e),h⟩ w
  else if h' : G.head e < G.tail e then Finsupp.single ⟨(G.head e, G.tail e),h'⟩ w
  else 0

/-- The integer width of each unoriented chord, summed over parallel edges. -/
def chordWidths (w : E → ℕ) : Widths k := ∑ e, G.chordWidth e (w e)

end
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_BoundedPatchReplacementOpen
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The patch replacement theorem on the original open incidence graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

open SiteTensor ChordGraph PlanarPatch Arithmetic

variable {V E B : Type} [Fintype E] [Fintype V] [Fintype B]

/-- One independent variable for each entry of an original local table. -/
abbrev PatchEntry (G : PortGraph V E) (attach : B → V) (q : ℕ) :=
  (v : V) × (G.Port v → Fin q) × ({b // attach b = v} → Fin q)

def inputTable (G : PortGraph V E) (attach : B → V) (q : ℕ) (F : Type*) [Field F] :
    G.StubTable attach (Fin q) (MvPolynomial (G.PatchEntry attach q) F) :=
  fun v a s => MvPolynomial.X ⟨v,a,s⟩

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RootedMapRelabel
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.instFintypeLabelValidFamily _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_exterior _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.vertex_internal _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relabelling a rooted spherical map

Bijections of the vertex and edge names transport the whole map, including
the rotations induced by its ordered ports. In particular any finite spherical
map on arbitrary types has a representative in the finite sum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PortGraph

variable {V E W D : Type*}

namespace RootedMap

variable [Fintype V] [Fintype E] [DecidableEq V]
variable [Fintype W] [Fintype D] [DecidableEq W]

namespace Iso

variable {M : RootedMap V E} {H : RootedMap W D} (f : M.Iso H)

/-- The edge-name bijection commutes with cyclic successor on ports. -/
theorem turn (p : E × Bool) :
    (f.edge.prodCongr (Equiv.refl Bool)) (M.num.turn p) =
      H.num.turn ((f.edge.prodCongr (Equiv.refl Bool)) p) := by
  let v := M.graph.vertex p.1 p.2
  let q : M.graph.Port v := ⟨p,rfl⟩
  have hsucc : f.portEquiv v (M.num.successor v q) =
      H.num.successor _ (f.portEquiv v q) := by
    apply (H.num _).injective
    apply Fin.ext
    rw [← f.map_num, Numbering.successor, Numbering.successor]
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact rotate_eq (Fintype.card_congr (f.portEquiv v)) (f.map_num v q)
  have h := congrArg Subtype.val hsucc
  rw [M.num.turn_port q]
  exact h.trans (H.num.turn_port (f.portEquiv v q)).symm
where
  rotate_eq {n m : ℕ} (h : n = m) {i : Fin n} {j : Fin m} (hij : i.val = j.val) :
      (finRotate n i).val = (finRotate m j).val := by
    subst m
    rw [Fin.ext hij]

include f in
/-- An isomorphism intertwines both cross and turn, so it preserves genus. -/
theorem spherical_iff [DecidableEq E] [DecidableEq D] : M.Spherical ↔ H.Spherical := by
  apply HyperbolicObstruction.PictureSwitch.PictureMap.genusZero_equiv _ _
    (f.edge.prodCongr (Equiv.refl Bool))
  · intro p
    exact f.turn (cross p)
  · exact fun _ => rfl

end Iso

variable (M : RootedMap V E) (a : V ≃ W) (b : E ≃ D)

/-- Transport of the two endpoint functions along names. -/
def relabelGraph : PortGraph W D where
  tail d := a (M.graph.tail (b.symm d))
  head d := a (M.graph.head (b.symm d))

omit [Fintype W] [Fintype D] [DecidableEq W] in
theorem relabelGraph_vertex (d : D) (t : Bool) :
    (M.relabelGraph a b).vertex d t = a (M.graph.vertex (b.symm d) t) := by
  cases t <;> rfl

def originalPorts (w : W) : (M.relabelGraph a b).Port w ≃ M.graph.Port (a.symm w) :=
  incidentEquiv a.symm b.symm (by intro d t; rw [M.relabelGraph_vertex, a.symm_apply_apply]) w

/-- Give the relabelled ports their original consecutive numbers. -/
def relabel (M : RootedMap V E) (a : V ≃ W) (b : E ≃ D) : RootedMap W D where
  graph := M.relabelGraph a b
  root := a M.root
  num w := ((M.originalPorts a b w).trans (M.num _)).trans
    (finCongr (Fintype.card_congr (M.originalPorts a b w)).symm)
  degree w := (Fintype.card_congr (M.originalPorts a b w)).trans_le (M.degree _)
  connected w := by
    rw [← a.apply_symm_apply w]
    apply Relation.ReflTransGen.lift a _ _ _ (M.connected _)
    rintro x y ⟨e,t,rfl,rfl⟩
    exact ⟨b e,t,by simp [M.relabelGraph_vertex],by simp [M.relabelGraph_vertex]⟩

/-- Relabelling is a map isomorphism. -/
def relabelIso : M.Iso (M.relabel a b) where
  vertex := a
  edge := b
  incidence e t := by
    change _ = (M.relabelGraph a b).vertex _ _
    rw [M.relabelGraph_vertex, b.symm_apply_apply]
  root := rfl
  number e t := by
    change (M.num _ ⟨(e,t),rfl⟩).val =
      (M.num _ ((M.originalPorts a b _) ⟨(b e,t),rfl⟩)).val
    exact slot_val_eq M.num _ _ (Prod.ext (b.symm_apply_apply e).symm rfl)

/-- Every finite spherical map within the vertex cap has a named representative
in the quotient. The edge cap follows by counting the two ports of each wire. -/
def toRep [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) : MapRep N where
  vertexCount := ⟨_, Nat.lt_succ_of_le hN⟩
  edgeCount := ⟨_, Nat.lt_succ_of_le (PlanarCertSize.card_edges_le _ hN M.degree)⟩
  map := M.relabel (Fintype.equivFin V) (Fintype.equivFin E)
  spherical := (M.relabelIso _ _).spherical_iff.mp hs

/-- The presentation on integer names is isomorphic to the original map. -/
def toRepIso [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) :
    M.Iso (M.toRep hN hs).map := M.relabelIso _ _

/-- The isomorphism class of an arbitrary finite spherical map. -/
def toClass [DecidableEq E] {N : ℕ} (hN : Fintype.card V ≤ N) (hs : M.Spherical) : MapClass N :=
  Quotient.mk _ (M.toRep hN hs)

end RootedMap
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_UniformDecorations_UniformDecorations
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.instFintypeLabelValidFamily _root_.OAI.LinearAlgebra.SpectralBooks.noncentralGrid_nonempty _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

def width (s h : ℕ) := s + 2*h + 2*tagWidth

abbrev Header (h : ℕ) := Bits h × Bits tagWidth

def encodeTag (t : Tag) : Bits tagWidth :=
  ((Fintype.equivFin Tag) t).castLE (by unfold tagWidth; exact Nat.le_pow_clog (by decide) _)

instance instNonemptyTag : Nonempty Tag := ⟨⟨⟨1, false, fun _ => false⟩, ⟨0, by decide⟩⟩⟩

def writeEnd {h : ℕ} (t : Bits h × Tag) : Header h := (t.1, encodeTag t.2)

def readEnd {h : ℕ} (x : Header h) : Bits h × Tag :=
  (x.1, Function.invFun encodeTag x.2)

abbrev Record (s h : ℕ) := Bits s × Header h × Header h

def pack (s h : ℕ) : Record s h ≃ Bits (width s h) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, width]
    simp only [← pow_add]
    congr 1
    omega)

namespace Spec

variable {K : Type*} {s h : ℕ} (S : Spec K s h)

def pass (θ : MapType) (d : Bits h) (x : Fin θ.degree.val → Record s h) : Prop :=
  S.vertexOK θ d ∧ ∀ i, own (θ.direction i) (x i).2 = writeEnd (d, ⟨θ,i⟩) ∧
    (θ.direction i = false → S.edgeOK (readEnd (x i).2.1) (readEnd (x i).2.2))

/-- The compiled entry uses just its own type and the fixed-width incident words. -/
def compiled [CommSemiring K] : Tables K (width s h) := fun θ a =>
  let x i := (pack s h).symm (a i)
  ∑ d, if S.pass θ d x then S.tensor θ d (fun i => (x i).1) else 0

variable {V E : Type*} {G : PortGraph V E} (M : View G)

def headers (d : V → Bits h) (e : E) : Header h × Header h :=
  (writeEnd (M.endpoint d e false), writeEnd (M.endpoint d e true))

def atSlot {α : Type*} (a : E → α) (v : V) (i : Fin (M.typeAt v).degree.val) : α :=
  a ((M.slot v).symm i).val.1

end Spec

section Maps

variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {K : Type*} [CommSemiring K] {w : ℕ}

variable {M : RootedMap V E} {H : RootedMap W D}

/-- The manuscript's sum over spherical map classes on at most `N` vertices. -/
def Z (N w : ℕ) (U : Tables K w) : K := ∑ c : MapClass N, classEval c U

end Maps

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabelsPatchCandidates
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reconstructing the candidate tests on the named vertices of a port view -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

abbrev PatchRow (N : ℕ) := PortView (BaseAlphabet N) 1

variable {N : ℕ}

def rowName (s : PatchRow N) := vertexVal s.1 .preorderName
def rowRound (s : PatchRow N) := vertexVal s.1 .removalRound

def rowTarget (s : PatchRow N) (i : Fin 4) : Option ℕ :=
  (s.2 i).map fun p => vertexVal p.2 .preorderName

def namedStep (rows : Finset (PatchRow N)) (x : ℕ) (i : Fin 4) (y : ℕ) : Prop :=
  ∃ s ∈ rows, rowName s = x ∧ rowTarget s i = some y

def namedGraph (rows : Finset (PatchRow N)) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ ((∃ i, namedStep rows x i y) ∨ (∃ i, namedStep rows y i x))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def namedRemaining (rows : Finset (PatchRow N)) (t : ℕ) : Finset ℕ :=
  (rows.filter fun s => t < rowRound s).image rowName

def namedBoundary (rows : Finset (PatchRow N)) (R P : Finset ℕ) : ℕ := by
  classical
  exact ∑ x ∈ P, (Finset.univ.filter (fun i : Fin 4 => ∃ y ∈ R \ P, namedStep rows x i y)).card

def namedCandidates (rows : Finset (PatchRow N)) (K : ℕ) (ε : ℝ) (R : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact R.powerset.filter fun P => P.Nonempty ∧ ((namedGraph rows).induce (P : Set ℕ)).Connected ∧
    P.card ≤ K ∧ (namedBoundary rows R P : ℝ) ≤ ε * P.card

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N) (key : V ↪ ℕ) (hk : ∀ v, vertexVal (b v) .preorderName = key v)
variable (r : ℕ) (v : V)

abbrev observedRows := patchRows r (PortView.actual M.slots b (r+1) v)

def reportedBall (t : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun w =>
    t < vertexVal (b w) .removalRound ∧ (underlying M.graph.tail M.graph.head).edist v w ≤ r

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabelsPatch
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The removal-round test on a single labeled port view

The last layer supplies all boundary incidences of the named vertices in the
closed ball of radius `2*K+1`. Selection there agrees with selection in the
full remainder for each candidate containing the center.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {N : ℕ}

/-- The same bounded-view test is used on every rooted map. -/
def patchValid (K : ℕ) (ε : ℝ) (z : PortView (BaseAlphabet N) (2*K+2)) : Prop :=
  let rows := patchRows (2*K+1) z
  let d := vertexVal z.1 .removalRound
  let x := vertexVal z.1 .preorderName
  0 < d ∧ d ≤ N ∧ ∀ t < d,
    let B := selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t))
    (d = t+1 ↔ ∃ P ∈ B, x ∈ P) ∧
      ∀ P ∈ B, x ∈ P → vertexVal z.1 .patchName = leastName (Function.Embedding.refl ℕ) P

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N) (key : V ↪ ℕ) (hk : ∀ v, vertexVal (b v) .preorderName = key v)

def patchRecord (v : V) : ℕ × ℕ := (vertexVal (b v) .removalRound, vertexVal (b v) .patchName)

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabelsFace
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- Current and reported dart identifiers are compared in lexicographic order. -/
def selfKey (b : BaseAlphabet N) (i : Fin 4) : FaceKey :=
  toLex (vertexVal b .preorderName, i.val + 1)

def faceKey (b : BaseAlphabet N) (i : Fin 4) : FaceKey :=
  toLex (portVal b i .minimumVertex, portVal b i .minimumPort)

def baseDegree (b : BaseAlphabet N) : ℕ :=
  (Finset.univ.filter (fun i => (b.2.1 i).isSome)).card

/-- Face equations at one port and at the successor at the opposite vertex. -/
def faceStep (b : BaseAlphabet N) (i : Fin 4) (w : BaseAlphabet N) (j : Fin 4) : Prop :=
  faceKey w j = faceKey b i ∧ faceKey b i ≤ selfKey b i ∧
    (faceKey b i = selfKey b i → portVal b i .forwardDistance = 0) ∧
    (faceKey b i ≠ selfKey b i →
      portVal b i .forwardDistance = portVal w j .forwardDistance + 1)

/-- At vacant slots all three face fields are zero. -/
def faceTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  ∀ i : Fin 4, match z.2 i with
    | none => ∀ f, portVal z.1 i f = 0
    | some (j,w) => faceStep z.1 i w (nextSlot (baseDegree w) j)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N)

/-- Dart codes read relative to a tentative base labeling. -/
def atDart (g : BaseAlphabet N → Fin 4 → A) (p : E × Bool) : A :=
  g (b (M.graph.vertex p.1 p.2)) (M.slots _ ⟨p,rfl⟩)

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabelsDecode
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

variable {D : Type*} (φ : Equiv.Perm D) (own claim : D → FaceKey) (dist : D → ℕ)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N)

/-- The marked-port weight, computed solely from the four labels. -/
def markedCount (x : BaseAlphabet N) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => (x.2.1 i).isSome ∧ faceKey x i = selfKey x i)).card

/-- The edge weight is the number of outgoing slots, including the outgoing
end of a loop. -/
def tailCount (x : BaseAlphabet N) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => x.2.1 i = some false)).card

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabelsTreeChildren
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading children from the two port numbers on a wire -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize PortView
open scoped Classical

/-- The arrival slot belongs to a tree child precisely when the child designates it as its parent. -/
def childAt {N : ℕ} (z : PortView (BaseAlphabet N) 1) (i : Fin 4) : Option (BaseAlphabet N) :=
  (z.2 i).bind fun (j,w) => if vertexVal w .parentPort = j.val+1 then some w else none

end PortGraph.MapLabels

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabelsTreeDistance
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Radius-one distance and parent-port tests -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {N : ℕ}

/-- An occupied departure slot leads to a closer reported distance. -/
def closerSlot (z : PortView (BaseAlphabet N) 1) (i : Fin 4) : Prop :=
  ∃ j a, z.2 i = some (j,a) ∧ vertexVal a .distance < vertexVal z.1 .distance

def distanceParentTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  (vertexVal z.1 .distance = 0 ↔ z.1.1 = true) ∧
  (∀ i j a, z.2 i = some (j,a) → vertexVal z.1 .distance ≤ vertexVal a .distance + 1) ∧
  (if z.1.1 then vertexVal z.1 .parentPort = 0 else
    ∃ i, closerSlot z i ∧ vertexVal z.1 .parentPort = i.val + 1 ∧
      ∀ k, closerSlot z k → i ≤ k)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) (b : V → BaseAlphabet N)

@[reducible] def parentCode (d : V → ℕ)
    (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root d) (v : V) : ℕ :=
  if h : v = M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v h) + 1

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabelsTree
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local verification of subtree sums and preorder names

At a parent, the one-based port reported by each neighbor identifies the child
slots. A prefix sum over these slots gives the preorder offset for each child.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize
open scoped Classical BigOperators

variable {N : ℕ}

/-- Read the three fields determining the named spanning tree. -/
def treeRecord {V : Type*} (b : V → BaseAlphabet N) : TreeNameRecord V where
  distance v := vertexVal (b v) .distance
  size v := vertexVal (b v) .subtreeSize
  name v := vertexVal (b v) .preorderName

def childSum (z : PortView (BaseAlphabet N) 1) (keep : ℕ → Bool) (f : VertexField) : ℕ :=
  ∑ i : Fin 4, (childAt z i).elim 0 (fun a => if keep i.val then vertexVal a f else 0)

def subtreeTest (f : VertexField) (weight : ℕ) (z : PortView (BaseAlphabet N) 1) : Prop :=
  vertexVal z.1 f = weight + childSum z (fun _ => true) f

def namesTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  (z.1.1 = true → vertexVal z.1 .preorderName = 1) ∧
  ∀ i a, childAt z i = some a →
    vertexVal a .preorderName = vertexVal z.1 .preorderName + 1 +
      childSum z (fun j => decide (j < i.val)) .subtreeSize

def treeTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  distanceParentTest z ∧ subtreeTest .subtreeSize 1 z ∧ namesTest z ∧
    (z.1.1 = true → vertexVal z.1 .subtreeSize ≤ N)

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabelsStar
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The tree and Euler part of the uniform vertex table -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize
open RootedMap (Certificate)

variable {N : ℕ}

/-- Euler's integer equation, read on the root label. The one-vertex map has
one exterior face. -/
def eulerTest (x : BaseAlphabet N) : Prop :=
  x.1 = true → (vertexVal x .subtreeSize : ℤ) - vertexVal x .subtreeEdges +
    (if baseDegree x = 0 then 1 else vertexVal x .subtreeFaces : ℕ) = 2

/-- The tests which use only the centered one-step view. -/
def starTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  treeTest z ∧ faceTest z ∧ subtreeTest .subtreeEdges (tailCount z.1) z ∧
    subtreeTest .subtreeFaces (markedCount z.1) z ∧ eulerTest z.1

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable {K : ℕ} {ε : ℝ} (b : V → BaseAlphabet N)

/-- Unpack all numerical fields. Walking to a claimed minimum is defined for
any input, and the face tests ensure that it reaches the claimed coordinates. -/
def unpack : Certificate V E where
  toTreeNameRecord := treeRecord b
  face := decodeFace M.num.rotation.picture.face (atDart M b (fun x i => portVal x i .forwardDistance))
  edges v := vertexVal (b v) .subtreeEdges
  faces v := vertexVal (b v) .subtreeFaces
  patch v := (vertexVal (b v) .removalRound,vertexVal (b v) .patchName)

def TypesAgree : Prop :=
  ∀ v, (b v).1 = (M.typeAt v).root ∧ (b v).2.1 = RootedMap.paddedDirection (M.typeAt v)

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CompleteMapLabels
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The unique, logarithmic-size local certificate for spherical maps

This is the map-labels lemma of the sharp planar restriction paper. The
vertex and edge predicates are fixed for the entire sum over maps. The
port positions at the two ends retain both incidences of a loop.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize PlanarPatch

universe u v

/-- Full certificate alphabet at cap `N` and patch-size cutoff `K`. -/
abbrev Label (N K : ℕ) := PortView (BaseAlphabet N) (2*K+2)

/-- The common predicate on a full view. -/
def viewTest {N : ℕ} (K : ℕ) (ε : ℝ) (z : Label N K) : Prop :=
  starTest (PortView.shorten (show 1 ≤ 2*K+2 by omega) z) ∧ patchValid K ε z

/-- The vertex predicate sees only the type and label. The edge predicate
sees the two endpoint slots and labels. -/
def tests (N K : ℕ) (ε : ℝ) : MapLabelTests (Label N K) :=
  MapLabelTests.views (2*K+1) (viewTest K ε)

def vertexName {N K : ℕ} (z : Label N K) : ℕ := vertexVal z.1 .preorderName
def patchName {N K : ℕ} (z : Label N K) : ℕ := vertexVal z.1 .patchName

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_MapLabelTestsIso
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Invariance of local label tests under map isomorphisms -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph.MapLabelTests

variable {A V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

/-- Transporting the vertex labels through a rooted map isomorphism preserves
the vertex tests and both ordered ports of every edge test. -/
theorem pass_iso (T : MapLabelTests A) (f : M.Iso H) (z : V → A) (z' : W → A)
    (same : ∀ v, z v = z' (f.vertex v)) : T.Pass M z ↔ T.Pass H z' := by
  have slot (e : E) (b : Bool) :
      M.slots _ ⟨(e,b),rfl⟩ = H.slots _ ⟨(f.edge e,b),rfl⟩ :=
    Fin.ext (f.number e b)
  have tail (e : E) : f.vertex (M.graph.tail e) = H.graph.tail (f.edge e) :=
    f.incidence e false
  have head (e : E) : f.vertex (M.graph.head e) = H.graph.head (f.edge e) :=
    f.incidence e true
  unfold Pass
  rw [← f.vertex.forall_congr_right, ← f.edge.forall_congr_right]
  simp only [UniformDecorations.typeAt_iso f, same, slot, tail, head]

end PortGraph.MapLabelTests

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPatchRecordExtract
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {n K : ℕ} (M : RootedMap V E) (old : Fin n ↪ V)

/-- The original oriented dart, read from the vertex slot and port number. -/
def actual (p : PatchDart (fun i => M.typeAt (old i))) : E × Bool :=
  ((M.num _).symm p.2).val

theorem actual_owner (p : PatchDart (fun i => M.typeAt (old i))) :
    M.graph.vertex (actual M old p).1 (actual M old p).2 = old p.1 :=
  ((M.num _).symm p.2).property

theorem actual_injective : Function.Injective (actual M old) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hij := old.injective (((actual_owner M old ⟨i,u⟩).symm.trans
    (congrArg (fun p : E × Bool => M.graph.vertex p.1 p.2) h)).trans (actual_owner M old ⟨j,v⟩))
  change i = j at hij
  subst j
  exact congrArg (Sigma.mk i) ((M.num _).symm.injective (Subtype.ext h))

/-- The dart at an endpoint in the patch has one and only one valid slot. -/
theorem actual_range (p : E × Bool) :
    (∃ q, actual M old q = p) ↔ ∃ i, old i = M.graph.vertex p.1 p.2 := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.1, (actual_owner M old q).symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨i, M.num _ ⟨p,hi.symm⟩⟩, congrArg Subtype.val ((M.num _).symm_apply_apply _)⟩

/-- Retain the actual other port if it belongs to the patch. Otherwise this
port is a boundary stub, represented by a fixed point. -/
def partner (p : PatchDart (fun i => M.typeAt (old i))) : PatchDart (fun i => M.typeAt (old i)) :=
  if h : ∃ q, actual M old q = cross (actual M old p) then h.choose else p

theorem partner_of_internal {p q : PatchDart (fun i => M.typeAt (old i))}
    (h : actual M old q = cross (actual M old p)) : partner M old p = q := by
  have he : ∃ q, actual M old q = cross (actual M old p) := ⟨q,h⟩
  exact (dite_eq_left he).trans (actual_injective M old (he.choose_spec.trans h.symm))

omit [Fintype E] in
theorem cross_twice (p : E × Bool) : cross (cross p) = p := by
  rcases p with ⟨e,(_|_)⟩ <;> rfl

omit [Fintype E] in
theorem cross_ne (p : E × Bool) : cross p ≠ p := by
  rcases p with ⟨e,(_|_)⟩ <;> exact fun h => Bool.noConfusion (congrArg Prod.snd h)

theorem partner_fixed_iff (p : PatchDart (fun i => M.typeAt (old i))) :
    partner M old p = p ↔ ¬ ∃ q, actual M old q = cross (actual M old p) := by
  constructor
  · rintro hf ⟨q,hq⟩
    have he := hf.symm.trans (partner_of_internal M old hq)
    exact cross_ne _ (hq.symm.trans (congrArg _ he.symm))
  · exact fun h => dite_eq_right h

theorem actual_partner {p : PatchDart (fun i => M.typeAt (old i))} (hp : partner M old p ≠ p) :
    actual M old (partner M old p) = cross (actual M old p) := by
  obtain ⟨q,hq⟩ := not_not.mp (mt (partner_fixed_iff M old p).mpr hp)
  rw [partner_of_internal M old hq, hq]

theorem partner_involutive : Function.Involutive (partner M old) := by
  intro p
  by_cases hf : partner M old p = p
  · rw [hf,hf]
  · exact partner_of_internal M old (by rw [actual_partner M old hf, cross_twice])

/-- Restriction to the indicated injection of vertex slots. -/
def ofSlots (label : V → A) (hn : 0 < n) (hk : n ≤ K) : PatchRecord K A where
  shape := {
    size := ⟨n,Nat.lt_succ_of_le hk⟩
    positive := hn
    typeAt i := M.typeAt (old i)
    opposite := (partner_involutive M old).toPerm _
    involutive := partner_involutive M old
    direction := by
      intro p hp
      exact congrArg Prod.snd (actual_partner M old hp) }
  label i := label (old i)

/-- Extracting a record retains the complete labels on the sorted slots. -/
def extract (label : V → A) (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K) :
    PatchRecord K A :=
  ofSlots M (slots P name) label (Finset.card_pos.mpr hn) hk

/-- Opposite ports are paired inside the record exactly on internal wires. -/
theorem extract_stub_iff (label : V → A) (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty)
    (hk : P.card ≤ K) (p : (extract M label P name hn hk).shape.Dart) :
    (extract M label P name hn hk).shape.opposite p = p ↔
      M.graph.vertex (actual M (slots P name) p).1 (!(actual M (slots P name) p).2) ∉ P := by
  exact (partner_fixed_iff M (slots P name) p).trans (not_congr
    ((actual_range M (slots P name) _).trans (mem_slots_iff P name _)))

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPatchRecordChecks
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Verification of the extracted patch records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {n K : ℕ} (M : RootedMap V E) (old : Fin n ↪ V)
  (z : V → A) (hn : 0 < n) (hk : n ≤ K)

/-- The wire denoted by a nonfixed outgoing dart in the old record. -/
def originalEdge (e : (ofSlots M old z hn hk).shape.Wire) : E := (actual M old e.val).1

theorem wire_darts (e : (ofSlots M old z hn hk).shape.Wire) (b : Bool) :
    actual M old ((ofSlots M old z hn hk).shape.read (.inl (e,b))) =
      (originalEdge M old z hn hk e,b) := by
  have ht : actual M old e.val = (originalEdge M old z hn hk e,false) := Prod.ext rfl e.property.2
  cases b with
  | false => exact ht
  | true => exact (actual_partner M old e.property.1).trans (congrArg cross ht)

theorem wire_incidence (e : (ofSlots M old z hn hk).shape.Wire) (b : Bool) :
    M.graph.vertex (originalEdge M old z hn hk e) b =
      old ((ofSlots M old z hn hk).toPiece.graph.vertex e b) := by
  let s := (ofSlots M old z hn hk).shape
  exact ((congrArg (fun d : E × Bool => M.graph.vertex d.1 d.2)
    (wire_darts M old z hn hk e b)).symm.trans (actual_owner M old _)).trans
    (congrArg old (s.read_internal_owner e b))

/-- Every internal wire has one record endpoint pair. This includes parallel
wires and the two differently numbered ends of a loop. -/
theorem existsUnique_wire (e : E) (ht : ∃ i, old i = M.graph.tail e)
    (hh : ∃ i, old i = M.graph.head e) :
    ∃! w, originalEdge M old z hn hk w = e := by
  obtain ⟨p,hp⟩ := (actual_range M old (e,false)).mpr ht
  obtain ⟨q,hq⟩ := (actual_range M old (e,true)).mpr hh
  have hc : actual M old q = cross (actual M old p) := by rw [hp,hq]; rfl
  have he : partner M old p ≠ p := fun h => (partner_fixed_iff M old p).1 h ⟨q,hc⟩
  refine ⟨⟨p,he,congrArg Prod.snd hp⟩,congrArg Prod.fst hp,?_⟩
  intro w hw
  exact Subtype.ext (actual_injective M old ((wire_darts M old z hn hk w false).trans
    ((congrArg (fun t => (t,false)) hw).trans hp.symm)))

/-- Read-back from the internal pair table has exactly the original oriented
edge incidences. -/
theorem exists_wire_iff (i j : Fin n) :
    (∃ w, (ofSlots M old z hn hk).toPiece.graph.tail w = i ∧
      (ofSlots M old z hn hk).toPiece.graph.head w = j) ↔
    ∃ e, M.graph.tail e = old i ∧ M.graph.head e = old j := by
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨_, wire_incidence M old z hn hk w false, wire_incidence M old z hn hk w true⟩
  · rintro ⟨e,ht,hh⟩
    obtain ⟨w,hw,_⟩ := existsUnique_wire M old z hn hk e ⟨i,ht.symm⟩ ⟨j,hh.symm⟩
    refine ⟨w,old.injective ?_,old.injective ?_⟩
    · exact (wire_incidence M old z hn hk w false).symm.trans (hw ▸ ht)
    · exact (wire_incidence M old z hn hk w true).symm.trans (hw ▸ hh)

/-- The internal graph of the record is the induced graph of the patch,
with its vertices in certified name order. -/
def inducedIso (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K) :
    let R := extract M z P name hn hk
    PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head ≃g
      (PlanarPatch.underlying M.graph.tail M.graph.head).induce (P : Set V) where
  toEquiv := slotOrder P name
  map_rel_iff' := by
    intro i j
    let f := slots P name
    let R := extract M z P name hn hk
    change (f i ≠ f j ∧ ∃ e, (M.graph.tail e = f i ∧ M.graph.head e = f j) ∨
      (M.graph.tail e = f j ∧ M.graph.head e = f i)) ↔
      i ≠ j ∧ ∃ w, (R.toPiece.graph.tail w = i ∧ R.toPiece.graph.head w = j) ∨
        (R.toPiece.graph.tail w = j ∧ R.toPiece.graph.head w = i)
    have hij := exists_wire_iff M f z (Finset.card_pos.mpr hn) hk i j
    have hji := exists_wire_iff M f z (Finset.card_pos.mpr hn) hk j i
    simp only [ne_eq, exists_or]
    exact Iff.and (not_congr f.injective.eq_iff) (hij.symm.or hji.symm)

theorem actual_slot (p : PatchDart (fun i => M.typeAt (old i))) :
    (M.slots _ ⟨actual M old p,rfl⟩).val = p.2.val := by
  let q := (M.num _).symm p.2
  have hslot {v w : V} (p : M.graph.Port v) (q : M.graph.Port w) (h : p.val = q.val) :
      (M.slots v p).val = (M.slots w q).val := by
    rcases p with ⟨p,rfl⟩
    rcases q with ⟨q,rfl⟩
    change p = q at h
    subst q
    rfl
  refine (hslot (⟨actual M old p,rfl⟩ : M.graph.Port _) q rfl).trans ?_
  change ((M.num _) ((M.num _).symm p.2)).val = p.2.val
  exact congrArg Fin.val ((M.num (old p.1)).apply_symm_apply p.2)

/-- An actual connected patch of a passing map, sorted by its certified
names and with one common identifier, passes every test inside its record. -/
theorem extract_valid {I : Type*} (T : MapLabelTests A) (pass : T.Pass M z)
    (P : Finset V) (hconn : PlanarPatch.Connected M.graph.tail M.graph.head P)
    (hn : P.Nonempty) (hk : P.card ≤ K) (readName : A → ℕ) (name : V ↪ ℕ)
    (hnames : ∀ v, readName (z v) = name v) (patch : A → I)
    (hpatch : ∀ v ∈ P, ∀ w ∈ P, patch (z v) = patch (z w)) :
    (extract M z P name hn hk).Valid readName patch T.vertex T.edge := by
  let f := slots P name
  let R := extract M z P name hn hk
  refine ⟨?_,?_,(inducedIso M z P name hn hk).connected_iff.mpr hconn,?_,?_,?_⟩
  · change StrictMono (fun i => readName (z (f i)))
    intro i j hij
    change readName (z (f i)) < readName (z (f j))
    rw [hnames (f i), hnames (f j)]
    exact slotOrder_strict P name hij
  · exact fun i j => hpatch _ (slotOrder P name i).property _ (slotOrder P name j).property
  · intro i j hi hj
    apply f.injective
    exact (of_decide_eq_true hi).trans (of_decide_eq_true hj).symm
  · exact fun i => pass.1 _
  · intro w
    let e := originalEdge M f z (Finset.card_pos.mpr hn) hk w
    have hd (b : Bool) := wire_darts M f z (Finset.card_pos.mpr hn) hk w b
    have hv (b : Bool) := wire_incidence M f z (Finset.card_pos.mpr hn) hk w b
    have hs (b : Bool) : (M.slots _ ⟨(e,b),rfl⟩).val = (R.shape.read (.inl (w,b))).2.val :=
      (congrArg (fun d : E × Bool => (M.slots _ ⟨d,rfl⟩).val) (hd b).symm).trans (actual_slot M f _)
    have h := pass.2 e
    change T.edge _ _ (z (f (R.toPiece.graph.tail w))) (z (f (R.toPiece.graph.head w)))
    convert h using 1
    · exact Fin.ext (hs false).symm
    · exact Fin.ext (hs true).symm
    · exact congrArg z (hv false).symm
    · exact congrArg z (hv true).symm

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPatchRecordIso
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Equality of canonically sorted patch records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {A : Type*} {K : ℕ}

/-- Sorted slots remove the freedom to rename vertices. The recorded type,
label and actual mate at each numbered port therefore determine the entire
record. The argument also applies when a compared pair of records has
a priori different dependent dart types. -/
theorem eq_of_congr (R S : PatchRecord K A) (v : R.shape.Vertex ≃ S.shape.Vertex)
    (hv : StrictMono v) (t : ∀ i, R.shape.typeAt i = S.shape.typeAt (v i))
    (l : ∀ i, R.label i = S.label (v i)) (d : R.shape.Dart → S.shape.Dart)
    (owner : ∀ p, (d p).1 = v p.1) (number : ∀ p, (d p).2.val = p.2.val)
    (opposite : ∀ p, d (R.shape.opposite p) = S.shape.opposite (d p)) : R = S := by
  rcases R with ⟨⟨n,hn,θ,o,_,_⟩,z⟩
  rcases S with ⟨⟨m,hm,θ',o',_,_⟩,z'⟩
  have hnm : n = m := Fin.ext (by simpa only [PatchShape.Vertex, Fintype.card_fin] using Fintype.card_congr v)
  subst m
  have hi : ∀ i, v i = i := congrFun hv.eq_id
  have ht : θ = θ' := funext fun i => (t i).trans (congrArg θ' (hi i))
  subst θ'
  have hd (p : PatchDart θ) : d p = p := by
    obtain ⟨i,j⟩ := p
    have h₁ := (owner ⟨i,j⟩).trans (hi i)
    have h₂ := number ⟨i,j⟩
    generalize hh : d ⟨i,j⟩ = q at h₁ h₂ ⊢
    obtain ⟨i',j'⟩ := q
    change i' = i at h₁
    subst i'
    exact congrArg (Sigma.mk i) (Fin.ext h₂)
  have hO : o = o' := Equiv.ext fun p => (hd (o p)).symm.trans ((opposite p).trans (congrArg o' (hd p)))
  have hZ : z = z' := funext fun i => (l i).trans (congrArg z' (hi i))
  subst o'
  subst z'
  rfl

variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

/-- The incident vertex and its local number determine an oriented dart,
including in the presence of loops. -/
theorem dart_ext (M : RootedMap V E) (p q : E × Bool)
    (hv : M.graph.vertex p.1 p.2 = M.graph.vertex q.1 q.2)
    (hs : M.portNumber p.1 p.2 = M.portNumber q.1 q.2) : p = q :=
  port_ext ⟨p,rfl⟩ ⟨q,rfl⟩ hv hs
where
  port_ext {v w : V} (p : M.graph.Port v) (q : M.graph.Port w) (hv : v = w)
      (hs : (M.num _ p).val = (M.num _ q).val) : p.val = q.val := by
    subst w
    exact congrArg Subtype.val ((M.num _).injective (Fin.ext hs))

/-- Transport a record to another named presentation of the same labelled
patch. The two canonically sorted records agree literally. -/
theorem extract_iso (f : M.Iso H) {P : Finset V} {Q : Finset W}
    (hPQ : ∀ x, x ∈ P ↔ f.vertex x ∈ Q) (name : V ↪ ℕ) (name' : W ↪ ℕ)
    (hnm : ∀ x, name x = name' (f.vertex x)) (z : V → A) (z' : W → A)
    (hl : ∀ x, z x = z' (f.vertex x))
    (hp : P.Nonempty) (hpK : P.card ≤ K) (hq : Q.Nonempty) (hqK : Q.card ≤ K) :
    extract M z P name hp hpK = extract H z' Q name' hq hqK := by
  let s := slots P name
  let t := slots Q name'
  let v := (slotOrder P name).trans ((f.vertex.subtypeEquiv hPQ).trans (slotOrder Q name').symm)
  have ho (i) : t (v i) = f.vertex (s i) :=
    congrArg Subtype.val ((slotOrder Q name').apply_symm_apply _)
  have hm : StrictMono v := by
    intro i j hij
    apply (slotOrder_strict Q name').lt_iff_lt.mp
    change name' (t (v i)) < name' (t (v j))
    rw [ho,ho,← hnm,← hnm]
    exact slotOrder_strict P name hij
  have ht (i) : M.typeAt (s i) = H.typeAt (t (v i)) := (UniformDecorations.typeAt_iso f _).trans (congrArg H.typeAt (ho i).symm)
  let d : PatchDart (fun i => M.typeAt (s i)) ≃ PatchDart (fun i => H.typeAt (t i)) :=
    Equiv.sigmaCongr v (fun i => finCongr (congrArg (fun a : MapType => a.degree.val) (ht i)))
  let a := f.edge.prodCongr (Equiv.refl Bool)
  have ha (p) : actual H t (d p) = a (actual M s p) := by
    apply dart_ext H
    · exact (actual_owner H t (d p)).trans ((ho p.1).trans
        ((congrArg f.vertex (actual_owner M s p).symm).trans (f.incidence _ _)))
    · have h₁ := actual_slot H t (d p)
      have h₂ := actual_slot M s p
      exact h₁.trans (h₂.symm.trans (f.number _ _))
  have hcross (p) : a (cross p) = cross (a p) := rfl
  apply eq_of_congr _ _ v hm ht (fun i => (hl _).trans (congrArg z' (ho i).symm)) d (fun _ => rfl) (fun _ => rfl)
  intro p
  change PatchDart (fun i => M.typeAt (s i)) at p
  change d (partner M s p) = partner H t (d p)
  by_cases hp : partner M s p = p
  · rw [hp]
    apply Eq.symm
    apply (partner_fixed_iff H t _).mpr
    rintro ⟨q,hq⟩
    apply (partner_fixed_iff M s _).mp hp
    refine ⟨d.symm q, a.injective ?_⟩
    rw [← ha, d.apply_symm_apply, hcross, ← ha, hq]
  · apply Eq.symm
    apply partner_of_internal
    rw [ha, actual_partner M s hp, hcross, ← ha]

/-- Reading a labelled presentation of the internal pairs and stubs gives
the original record. The hypotheses refer to actual darts in the ambient map.
-/
theorem extract_presented (M : RootedMap V E) (z : V → A) (R : PatchRecord K A)
    (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K)
    (x : R.shape.Vertex ≃ ↥P) (sorted : StrictMono (fun i => name (x i).val))
    (types : ∀ i, M.typeAt (x i).val = R.shape.typeAt i)
    (labels : ∀ i, z (x i).val = R.label i) (port : R.shape.Dart → E × Bool)
    (owner : ∀ p, M.graph.vertex (port p).1 (port p).2 = (x p.1).val)
    (number : ∀ p, M.portNumber (port p).1 (port p).2 = p.2.val)
    (stub : ∀ p, R.shape.opposite p = p →
      M.graph.vertex (cross (port p)).1 (cross (port p)).2 ∉ P)
    (inside : ∀ p, R.shape.opposite p ≠ p → port (R.shape.opposite p) = cross (port p)) :
    extract M z P name hn hk = R := by
  let s := slots P name
  let v := x.trans (slotOrder P name).symm
  have ho (i) : s (v i) = (x i).val := congrArg Subtype.val ((slotOrder P name).apply_symm_apply _)
  have hm : StrictMono v := by
    intro i j hij
    apply (slotOrder_strict P name).lt_iff_lt.mp
    change name (s (v i)) < name (s (v j))
    rw [ho,ho]
    exact sorted hij
  have ht (i) : R.shape.typeAt i = M.typeAt (s (v i)) := (types i).symm.trans (congrArg M.typeAt (ho i).symm)
  let d : R.shape.Dart ≃ PatchDart (fun i => M.typeAt (s i)) :=
    Equiv.sigmaCongr v (fun i => finCongr (congrArg (fun a : MapType => a.degree.val) (ht i)))
  have ha (p) : actual M s (d p) = port p := dart_ext M _ _
    ((actual_owner M s (d p)).trans ((ho p.1).trans (owner p).symm))
    ((actual_slot M s (d p)).trans (number p).symm)
  symm
  apply eq_of_congr _ _ v hm ht (fun i => (labels i).symm.trans (congrArg z (ho i).symm))
    d (fun _ => rfl) (fun _ => rfl)
  intro p
  change d (R.shape.opposite p) = partner M s (d p)
  by_cases hp : R.shape.opposite p = p
  · rw [hp]
    apply Eq.symm
    apply (partner_fixed_iff M s _).mpr
    intro h
    apply stub p hp
    rw [← ha p]
    exact (mem_slots_iff P name _).mp ((actual_range M s _).mp h)
  · apply Eq.symm
    exact partner_of_internal M s ((ha _).trans ((inside _ hp).trans (congrArg cross (ha p).symm)))

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementChoices
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical old records and choices of replacement terms

The full passing label at each vertex is unique. Its reported patch identifier
indexes the occurrences, and its preorder name orders the slots of each old
record. Transport of a choice preserves both the record and the list position.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices

open MapLabels

/-- The uniform tests on old maps at one cutoff and vertex cap. -/
structure System (N K : ℕ) (ε : ℝ) : Prop where
  encoding : Nonempty (Label N K ↪ (Fin ((80*5^(2*K+2))*Nat.clog 2 (2*N)) → Bool))
  member : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (z : V → Label N K), (tests N K ε).Pass M z →
      Fintype.card V ≤ N ∧ M.Spherical
  unique : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E), Fintype.card V ≤ N → M.Spherical → ∃! z, (tests N K ε).Pass M z
  partition_checks : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (z : V → Label N K), (tests N K ε).Pass M z →
      Function.Injective (fun v => vertexName (z v)) ∧
      (∀ v, PlanarPatch.Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
        (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
      ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
        patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V

/-- A record indexing the replacement catalogue has passed every internal test. -/
abbrev Checked (N K : ℕ) (ε : ℝ) :=
  {R : PatchRecord K (Label N K) //
    R.Valid vertexName patchName (tests N K ε).vertex (tests N K ε).edge}

namespace System

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

theorem cap : Fintype.card (Fin M.vertexCount.val) ≤ N := by
  simpa using Nat.le_of_lt_succ M.vertexCount.isLt

/-- Canonical full labelling of a member of the old map family. -/
def label : Fin M.vertexCount.val → Label N K := (C.unique M.map (cap M) M.spherical).choose

theorem pass : (tests N K ε).Pass M.map (C.label M) :=
  (C.unique M.map (cap M) M.spherical).choose_spec.1

theorem eq_label {z} (hz : (tests N K ε).Pass M.map z) : z = C.label M :=
  (C.unique M.map (cap M) M.spherical).choose_spec.2 z hz

def name : Fin M.vertexCount.val ↪ ℕ :=
  ⟨fun v => vertexName (C.label M v), (C.partition_checks M.map _ (C.pass M)).1⟩

/-- Only patch identifiers actually reported by the old vertices occur. -/
abbrev Occ := ↥(Finset.univ.image (fun v => patchName (C.label M v)))

def part (v : Fin M.vertexCount.val) : C.Occ M :=
  ⟨patchName (C.label M v), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def block (j : C.Occ M) : Finset (Fin M.vertexCount.val) :=
  Finset.univ.filter (fun v => patchName (C.label M v) = j.val)

theorem mem_block (j : C.Occ M) (v) : v ∈ C.block M j ↔ C.part M v = j := by
  simp [block, part, Subtype.ext_iff]

theorem part_surjective : Function.Surjective (C.part M) := by
  intro j
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp j.property
  exact ⟨v,Subtype.ext hv⟩

theorem nonempty (j : C.Occ M) : (C.block M j).Nonempty := by
  obtain ⟨v,hv⟩ := C.part_surjective M j
  exact ⟨v,(C.mem_block M j v).mpr hv⟩

theorem connected (j : C.Occ M) :
    PlanarPatch.Connected M.map.graph.tail M.map.graph.head (C.block M j) := by
  obtain ⟨v,rfl⟩ := C.part_surjective M j
  exact ((C.partition_checks M.map _ (C.pass M)).2.1 v).1

theorem bounded (j : C.Occ M) : (C.block M j).card ≤ K := by
  obtain ⟨v,rfl⟩ := C.part_surjective M j
  exact ((C.partition_checks M.map _ (C.pass M)).2.1 v).2

/-- Each crossing edge is counted once, regardless of the multiplicity of
edges between its two patches. -/
theorem cut_budget :
    (Fintype.card (M.map.graph.CrossEdge (C.part M)) : ℝ) ≤ ε * Fintype.card (Fin M.vertexCount.val) := by
  have h := (C.partition_checks M.map _ (C.pass M)).2.2
  simpa [CrossEdge, Fintype.card_subtype, part, Subtype.ext_iff] using h

/-- The old record with certified labels on its sorted original vertex slots. -/
def record (j : C.Occ M) : PatchRecord K (Label N K) :=
  PatchRecord.extract M.map (C.label M) (C.block M j) (C.name M) (C.nonempty M j) (C.bounded M j)

theorem record_valid (j : C.Occ M) :
    (C.record M j).Valid vertexName patchName (tests N K ε).vertex (tests N K ε).edge := by
  apply PatchRecord.extract_valid M.map (C.label M) _ (C.pass M) _ (C.connected M j)
    _ _ _ _ (fun _ => rfl)
  intro v hv w hw
  exact ((Finset.mem_filter.mp hv).2).trans (Finset.mem_filter.mp hw).2.symm

def checked (j : C.Occ M) : Checked N K ε := ⟨C.record M j,C.record_valid M j⟩

/-- The patch name stored at any slot is the occurrence identifier. -/
theorem record_patch (j : C.Occ M) (i : (C.record M j).shape.Vertex) :
    patchName ((C.record M j).label i) = j.val :=
  (Finset.mem_filter.mp (PatchRecord.slotOrder (C.block M j) (C.name M) i).property).2

/-- A passing labelling on any presentation of this map is its canonical
labelling read through the isomorphism. -/
theorem label_iso_of_pass {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {H : RootedMap V E} (f : H.Iso M.map) (z : V → Label N K) (hz : (tests N K ε).Pass H z)
    (v : V) : z v = C.label M (f.vertex v) := by
  let z' := z ∘ f.vertex.symm
  have pull (v) : z v = z' (f.vertex v) := by simp [z']
  have pass' := ((tests N K ε).pass_iso f z z' pull).mp hz
  exact (pull v).trans (congrFun (C.eq_label M pass') (f.vertex v))

variable {M} {H : MapRep N}

theorem label_iso (f : M.map.Iso H.map) (v) : C.label M v = C.label H (f.vertex v) :=
  C.label_iso_of_pass H f _ (C.pass M) v

/-- A relabelling preserves the actual natural-number patch identifiers. -/
def occEquiv (f : M.map.Iso H.map) : C.Occ M ≃ C.Occ H where
  toFun j := ⟨j.val, by
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp j.property
    exact Finset.mem_image.mpr ⟨f.vertex v, Finset.mem_univ _, (congrArg patchName (C.label_iso f v).symm).trans hv⟩⟩
  invFun j := ⟨j.val, by
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp j.property
    exact Finset.mem_image.mpr ⟨f.vertex.symm w, Finset.mem_univ _, (congrArg patchName (C.label_iso f.symm w).symm).trans hw⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem part_iso (f : M.map.Iso H.map) (v) :
    C.occEquiv f (C.part M v) = C.part H (f.vertex v) :=
  Subtype.ext (congrArg patchName (C.label_iso f v))

theorem block_iso (f : M.map.Iso H.map) (j : C.Occ M) (v) :
    v ∈ C.block M j ↔ f.vertex v ∈ C.block H (C.occEquiv f j) := by
  rw [C.mem_block, C.mem_block, ← C.part_iso f v]
  exact (C.occEquiv f).injective.eq_iff.symm

theorem record_iso (f : M.map.Iso H.map) (j : C.Occ M) :
    C.record M j = C.record H (C.occEquiv f j) :=
  PatchRecord.extract_iso f (C.block_iso f j) (C.name M) (C.name H)
    (fun v => congrArg vertexName (C.label_iso f v)) _ _ (C.label_iso f) _ _ _ _

theorem checked_iso (f : M.map.Iso H.map) (j : C.Occ M) :
    C.checked M j = C.checked H (C.occEquiv f j) := Subtype.ext (C.record_iso f j)

end System
end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementUniform
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_internal_owner _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.read_stub_owner _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling the replacement tests into the uniform table

A decoration names the saved patch record, its list index and a role in that
tree. An edge test reads only the two endpoint headers of the uniform table.
The two role names and their port numbers identify the prescribed ends of the
replacement. The decoder consequently sees exactly the vertex and edge tests
used to reconstruct a replacement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open UniformDecorations

variable {J I : Type*} (T : J → ReplacementTemplate)

abbrev RoleLabel := (j : J) × (T j).Role

/-- The bounded role name is a fixed-width decoration. -/
def roleCode [Fintype (RoleLabel T)] {h : ℕ} (size : Fintype.card (RoleLabel T) ≤ 2^h) :
    RoleLabel T ↪ Bits h := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb size)

def slot4 (θ : MapType) (i : Fin θ.degree.val) : Fin 4 :=
  i.castLE (Nat.le_of_lt_succ θ.degree.isLt)

/-- Consecutive port numbers, embedded in the four available slots. -/
def actualSlots {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E) :
    M.graph.FourPortNumbering := fun v => (M.num v).toEmbedding.trans (Fin.castLEEmb (M.degree v))

/-- The tests fixed by the finite catalogue. A tag consists of both an old
patch record and its position in that record's list. -/
structure LocalRules where
  slot : Numbering T
  patchId : J → I
  oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop
  recordOK : J → Prop
  marked : RoleLabel T → Prop

namespace LocalRules

variable {T} (R : LocalRules (I := I) T)

def Fits (θ : MapType) (a : RoleLabel T) : Prop :=
  ∀ (i : Fin 4) (b : Bool),
    (∃ k : Fin θ.degree.val, slot4 θ k = i ∧ θ.direction k = b) ↔
      ∃ u : RolePort T a, R.slot a u = i ∧ side T u.val = b

variable {s h : ℕ} (code : RoleLabel T ↪ Bits h)

/-- One type/slot header identifies an end from its role and numbered port. -/
def AtHeader (x : Bits h × Tag) (u : End T) : Prop :=
  code (owner T u) = x.1 ∧ endNumber R.slot u = slot4 x.2.1 x.2.2

/-- Entry at a named role, read in the port order of the uniform table. -/
def entry {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K)
    (θ : MapType) (d : Bits h) (x : Fin θ.degree.val → Bits s) : K :=
  if ha : ∃ a, code a = d then
    let a := ha.choose
    if hn : ∀ u, (R.slot a u).val < θ.degree.val then
      coefficient a (fun u => x ⟨(R.slot a u).val,hn u⟩) else 0
  else 0

/-- The single, map-independent specification used on every compressed map. -/
def spec {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K) :
    Spec K s h where
  vertexOK θ d := ∃ a, code a = d ∧ R.recordOK a.1 ∧ (R.marked a ↔ θ.root = true) ∧ R.Fits θ a
  edgeOK x y := ∃ u v, R.AtHeader code x u ∧ R.AtHeader code y v ∧ PairTest R.patchId R.oldEdge u v
  tensor := R.entry code coefficient

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

theorem fits_iff (z : V → RoleLabel T) (v : V) :
    R.Fits (M.typeAt v) (z v) ↔ VertexTest T (actualSlots M) R.slot z v := by
  have port (i : Fin 4) (b : Bool) :
      (∃ k : Fin (M.typeAt v).degree.val, slot4 _ k = i ∧ (M.typeAt v).direction k = b) ↔
      (∃ p : M.graph.Port v, actualSlots M v p = i ∧ p.val.2 = b) := by
    constructor
    · rintro ⟨k,hk,hb⟩
      refine ⟨(M.num v).symm k, ?_,hb⟩
      exact ((congrArg (slot4 (M.typeAt v)) ((M.num v).apply_symm_apply k))).trans hk
    · rintro ⟨p,hp,hb⟩
      refine ⟨M.num v p,hp,?_⟩
      exact ((view M).direction_slot v p).trans hb
  unfold Fits VertexTest
  simp only [port]

/-- The decoder's exact vertex, root and pairing checks for an actual map. -/
def Accepts (z : V → RoleLabel T) : Prop :=
  (∀ v, R.recordOK (z v).1) ∧ (∀ v, R.marked (z v) ↔ v = M.root) ∧
    ∃ hv : ∀ v, VertexTest T (actualSlots M) R.slot z v,
      ∀ e, PairTest R.patchId R.oldEdge (readEnd hv e false) (readEnd hv e true)

theorem end_ext {u w : End T} (ho : owner T u = owner T w)
    (hn : endNumber R.slot u = endNumber R.slot w) : u = w := by
  have number {a : RoleLabel T} (p : End T) (hp : owner T p = a) :
      R.slot a ⟨p,hp⟩ = endNumber R.slot p := by subst a; rfl
  have he := (R.slot (owner T w)).injective ((number u ho).trans hn)
  exact congrArg Subtype.val he

theorem header_iff (z : V → RoleLabel T)
    (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v) (e : E) (b : Bool) (u : End T) :
    R.AtHeader code ((view M).endpoint (code ∘ z) e b) u ↔ u = readEnd hv e b := by
  have ownerEq := owner_readEnd hv e b
  have slotEq := number_readEnd hv e b
  constructor
  · rintro ⟨hc,hs⟩
    exact R.end_ext ((code.injective hc).trans ownerEq.symm) (hs.trans slotEq.symm)
  · rintro rfl
    exact ⟨congrArg code ownerEq,slotEq⟩

variable {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K)

theorem valid_encoded_iff (z : V → RoleLabel T) :
    (R.spec code coefficient).Valid (view M) (code ∘ z) ↔ R.Accepts M z := by
  have vertex (v : V) :
      (R.spec code coefficient).vertexOK (M.typeAt v) (code (z v)) ↔
        R.recordOK (z v).1 ∧ (R.marked (z v) ↔ v = M.root) ∧
        VertexTest T (actualSlots M) R.slot z v := by
    change (∃ a, code a = code (z v) ∧ _) ↔ _
    have root : (M.typeAt v).root = true ↔ v = M.root := by simp [RootedMap.typeAt]
    simp only [EmbeddingLike.apply_eq_iff_eq, root]
    constructor
    · rintro ⟨_,rfl,hR,hM,hF⟩
      exact ⟨hR,hM,(R.fits_iff M z v).mp hF⟩
    · rintro ⟨hR,hM,hF⟩
      exact ⟨_,rfl,hR,hM,(R.fits_iff M z v).mpr hF⟩
  have edges (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v) (e : E) :
      (R.spec code coefficient).edgeOK ((view M).endpoint (code ∘ z) e false)
        ((view M).endpoint (code ∘ z) e true) ↔
        PairTest R.patchId R.oldEdge (readEnd hv e false) (readEnd hv e true) := by
    change (∃ u v, R.AtHeader _ _ _ ∧ R.AtHeader _ _ _ ∧ _) ↔ _
    simp only [R.header_iff code M z hv]
    constructor
    · rintro ⟨_,_,rfl,rfl,hh⟩
      exact hh
    · intro hh
      exact ⟨_,_,rfl,rfl,hh⟩
  constructor
  · rintro ⟨hV,hE⟩
    have hs := fun v => (vertex v).mp (hV v)
    let hv := fun v => (hs v).2.2
    exact ⟨fun v => (hs v).1, fun v => (hs v).2.1, hv, fun e => (edges hv e).mp (hE e)⟩
  · rintro ⟨hR,hM,hv,he⟩
    exact ⟨fun v => (vertex v).mpr ⟨hR v,hM v,hv v⟩, fun e => (edges hv e).mpr (he e)⟩

/-- Acceptance rejects all unused words, and a passing word at every vertex
decodes to exactly one assignment of roles passing the decoder tests. -/
theorem valid_iff (d : V → Bits h) :
    (R.spec code coefficient).Valid (view M) d ↔
      ∃! z : V → RoleLabel T, code ∘ z = d ∧ R.Accepts M z := by
  constructor
  · intro ok
    choose z hc _ using ok.1
    have hd : code ∘ z = d := funext hc
    refine ⟨z,⟨hd,(R.valid_encoded_iff code M coefficient z).mp (hd ▸ ok)⟩,?_⟩
    exact fun z' hz' => funext fun v => code.injective (congrFun (hz'.1.trans hd.symm) v)
  · rintro ⟨z,⟨rfl,hz⟩,_⟩
    exact (R.valid_encoded_iff code M coefficient z).mpr hz

/-- On an occupied type, the local tensor receives each wire index at the
actual port corresponding to the prescribed role port. -/
theorem entry_at_role (z : V → RoleLabel T) (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v)
    (v : V) (x : M.graph.Port v → Bits s) :
    (R.spec code coefficient).tensor (M.typeAt v) (code (z v))
      (fun i => x ((M.num v).symm i)) =
    coefficient (z v) (fun u => x ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u)) := by
  have num (u : RolePort T (z v)) :
      R.slot (z v) u = actualSlots M v ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u) := by
    let p := (Equiv.ofBijective _ (readPort_bijective hv v)).symm u
    have hp : readPort hv p = u := (Equiv.ofBijective _ (readPort_bijective hv v)).apply_symm_apply u
    exact (congrArg (R.slot _) hp.symm).trans (readPort_spec hv p).1
  simp only [spec]
  unfold entry
  split
  next h =>
    have hh := code.injective h.choose_spec
    dsimp only
    rw [hh]
    split
    next hn =>
      apply congrArg (coefficient (z v))
      funext u
      apply congrArg x
      apply (M.num v).injective
      exact ((M.num v).apply_symm_apply ⟨_,hn u⟩).trans (Fin.ext (congrArg (fun i : Fin 4 => i.val) (num u)))
    next hn =>
      exact False.elim (hn fun u => (congrArg (fun i : Fin 4 => i.val) (num u)) ▸ (M.num v _).isLt)
  next h => exact False.elim (h ⟨_,rfl⟩)

/-- The code identifies accepted role assignments bijectively with the passing
bit decorations. -/
def acceptedEquiv :
    {z : V → RoleLabel T // R.Accepts M z} ≃
      {d : V → Bits h // (R.spec code coefficient).Valid (view M) d} :=
  Equiv.ofBijective
    (fun z => ⟨code ∘ z.val, (R.valid_encoded_iff code M coefficient z.val).mpr z.property⟩)
    ⟨by
        intro z y he
        apply Subtype.ext
        exact funext fun v => code.injective (congrFun (congrArg Subtype.val he) v),
     by
        intro d
        obtain ⟨z,⟨hz,ha⟩,_⟩ := (R.valid_iff code M coefficient d.val).mp d.property
        exact ⟨⟨z,ha⟩,Subtype.ext hz⟩⟩

@[simp] theorem acceptedEquiv_val (z : {z : V → RoleLabel T // R.Accepts M z}) :
    (R.acceptedEquiv code M coefficient z).val = code ∘ z.val := rfl

section Contraction

variable {A : Type*} [CommSemiring A]
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)

/-- Original, role-indexed contraction on an accepted replacement. -/
def roleContraction (z : {z : V → RoleLabel T // R.Accepts M z}) : A :=
  let hv := z.property.2.2.choose
  M.graph.contraction (A := fun _ => Bits s) (fun v x =>
    C (z.val v) (fun u => x ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u)))

theorem decoratedContraction_role (z : {z : V → RoleLabel T // R.Accepts M z}) :
    (R.spec code C).decoratedContraction (view M) (code ∘ z.val) = R.roleContraction M C z := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro v _
  exact R.entry_at_role code M C z.val z.property.2.2.choose v _

include code C in
/-- Isomorphisms transport the decoded roles by relabeling vertices, with
the same checked record, list position, role number and mark. -/
theorem accepts_iso {W D : Type*} [Fintype W] [Fintype D] [DecidableEq W]
    {H : RootedMap W D} (f : M.Iso H) (z : V → RoleLabel T) (z' : W → RoleLabel T)
    (he : ∀ v, z' (f.vertex v) = z v) :
    R.Accepts M z ↔ R.Accepts H z' := by
  rw [← R.valid_encoded_iff code M C, ← R.valid_encoded_iff code H C]
  exact (R.spec code C).valid_iso f _ _ (fun v => congrArg code (he v))

/-- The class family for the reverse construction has actual tree roles as
labels. Its transport preserves every underlying role name. -/
def acceptedFamily (N : ℕ) : DecoratedMaps.Family N where
  Label A := {z // R.Accepts A.map z}
  move {A B} f :=
    { toFun z := ⟨z.val ∘ f.vertex.symm, (R.accepts_iso code A.map C f z.val _ (by simp)).mp z.property⟩
      invFun z := ⟨z.val ∘ f.vertex, (R.accepts_iso code A.map C f _ z.val (fun _ => rfl)).mpr z.property⟩
      left_inv := fun z => Subtype.ext (by funext v; simp)
      right_inv := fun z => Subtype.ext (by funext v; simp) }
  move_refl _ _ := rfl
  move_trans _ _ _ := rfl

instance instFintypeLabelAcceptedFamilyOfRoleLabel [Fintype (RoleLabel T)] (N : ℕ) (A : MapRep N) :
    Fintype ((R.acceptedFamily code C N).Label A) :=
  inferInstanceAs (Fintype {z // R.Accepts A.map z})

/-- Original tensor contraction as a function on accepted labelled map classes. -/
def acceptedWeight {N : ℕ} : (R.acceptedFamily code C N).Class → A :=
  Quotient.lift (fun x : (R.acceptedFamily code C N).Rep => R.roleContraction x.1.map C x.2) (by
    rintro a b ⟨f,hf⟩
    refine (R.decoratedContraction_role code a.1.map C a.2).symm.trans
      (((R.spec code C).decoratedContraction_iso f _ _ ?_).trans
        (R.decoratedContraction_role code b.1.map C b.2))
    intro v
    have := congrFun (congrArg Subtype.val hf) (f.vertex v)
    change (a.2.val ∘ f.vertex.symm) (f.vertex v) = b.2.val (f.vertex v) at this
    exact congrArg code (by simpa using this.symm))

end Contraction

end LocalRules
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_CheckedRoleHeader
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Encoding roles from the checked record catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices

open UniformDecorations ReplacementTemplate
open scoped Classical

/-- A fixed exponent bounds all old record shapes and the full certificates
on their vertices. It depends only on the maximum patch size. -/
def recordExponent (K : ℕ) := Nat.clog 2 (Fintype.card (PatchShape K)) +
    80 * 5^(2*K+2) * K

theorem card_checked_le {n : ℕ} (hn : 0 < n) (K : ℕ) (ε : ℝ) :
    Fintype.card (Checked n K ε) ≤ (2*n)^recordExponent K :=
  (Fintype.card_subtype_le _).trans (PatchRecord.full_card_le hn K)

/-- The same header alphabet accommodates every checked record, list entry,
and numbered tree vertex in a round, with one copy of the width `w`. -/
theorem checked_role_card {n K w c b : ℕ} {ε : ℝ} (hn : 0 < n) (L : Checked n K ε → ℕ)
    (hL : ∀ r, L r ≤ 2^(w+c)) (T : ((r : Checked n K ε) × Fin (L r)) → ReplacementTemplate.{0,0,0})
    [∀ j, Fintype (T j).Role] (hroles : ∀ j, Fintype.card (T j).Role ≤ b) :
    Fintype.card (RoleLabel T) ≤ 2^(w + (recordExponent K+c+b)*Nat.clog 2 (2*n)) :=
  card_replacement_roles hn (card_checked_le hn K ε) L hL _ hroles

end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarAssemblyReturn
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading each patch's stub order in the glued map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.StubPairing

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch PlanarSurgery

universe u
variable {J : Type u} {S : J → Type u} (P : ∀ i, OpenPiece (S i)) [∀ i, Fintype (S i)]

/-- Local rotations and the selected spanning tree. The final two conditions
say that the selected bands merge the incident vertex disks into one disk. -/
structure PieceDiskData where
  turn : ∀ i, Perm (PieceDart P i)
  forest : ∀ i, Perm (PieceDart P i)
  subpair : ∀ i x, forest i x = x ∨ forest i x = insideMate P i x
  oneBoundary : ∀ i x y, (turn i * forest i).SameCycle x y
  cost : ∀ i, 2 * (cycles (turn i) - cycles (turn i * forest i)) = ((forest i).support.card : ℤ)

variable (C : StubPairing S) [Fintype J]

omit [Fintype J] in
theorem localCover (A : PieceDiskData P) (live : ∀ i, Nonempty (S i)) (i : J) :
    Covers (A.turn i * A.forest i) (Function.Embedding.inr : S i ↪ PieceDart P i) :=
  fun x => ⟨(live i).some, A.oneBoundary i x _⟩

/-- Return at a named stub inside its record or its replacement tree. -/
def PieceDiskData.stubTurn (A : PieceDiskData P) (live : ∀ i, Nonempty (S i)) (i : J) : Perm (S i) :=
  onStubs _ _ (localCover P A live i)

variable (num : (C.assemble P).Numbering) (A : PieceDiskData P)
  (hturn : ∀ x, C.dartEquiv P (num.turn x) = Equiv.sigmaCongrRight A.turn (C.dartEquiv P x))
  (live : ∀ i, Nonempty (S i))

def pieceIn (i : J) (x : PieceDart P i) := (C.dartEquiv P).symm ⟨i,x⟩

include hturn in
theorem pieceIn_turn (i : J) (x : PieceDart P i) :
    pieceIn P C i ((A.turn i * A.forest i) x) = C.turnAfterForest P num A.forest (pieceIn P C i x) := by
  apply (C.dartEquiv P).injective
  rw [C.dartEquiv_turnAfterForest P num A.turn A.forest hturn]
  simp only [pieceIn, Equiv.apply_symm_apply]
  rfl

omit [∀ i, Fintype (S i)] [Fintype J] in
theorem pieceIn_mark (i : J) (s : S i) :
    pieceIn P C i (.inr s) = C.stubMark P ⟨i,s⟩ := by
  apply (C.dartEquiv P).injective
  rw [C.dartEquiv_stubMark]
  exact (C.dartEquiv P).apply_symm_apply _

omit [∀ i, Fintype (S i)] [Fintype J] in
theorem pieceIn_reflect (i : J) (x : PieceDart P i)
    (h : pieceIn P C i x ∈ Set.range (C.stubMark P)) :
    x ∈ Set.range (Function.Embedding.inr : S i ↪ PieceDart P i) := by
  obtain ⟨⟨k,t⟩,h⟩ := h
  have hh := congrArg (C.dartEquiv P) h
  rw [C.dartEquiv_stubMark] at hh
  change (⟨k,.inr t⟩ : Σ i, PieceDart P i) = C.dartEquiv P ((C.dartEquiv P).symm ⟨i,x⟩) at hh
  rw [Equiv.apply_symm_apply] at hh
  cases hh
  exact ⟨_,rfl⟩

include hturn live in
theorem assembledCover : Covers (C.turnAfterForest P num A.forest) (C.stubMark P) := by
  intro x
  obtain ⟨⟨i,z⟩,rfl⟩ := (C.dartEquiv P).symm.surjective x
  let s := (live i).some
  refine ⟨⟨i,s⟩, ?_⟩
  rw [← pieceIn_mark]
  exact semiconj_perm_sameCycle (pieceIn_turn P C num A hturn i) (A.oneBoundary i z (.inr s))

include hturn in
theorem assembled_onStubs :
    onStubs _ _ (assembledCover P C num A hturn live) = Equiv.sigmaCongrRight (A.stubTurn P live) := by
  apply Equiv.ext
  rintro ⟨i,s⟩
  exact onStubs_map _ _ _ _ (localCover P A live i) (assembledCover P C num A hturn live)
    (pieceIn P C i) (Sigma.mk i) (pieceIn_turn P C num A hturn i)
    (pieceIn_mark P C i) (pieceIn_reflect P C i) s

include hturn in
/-- Once interpatch edges are restored, the entire face count is computed on
the common set of stubs, by alternating their pairing with the local rotations. -/
theorem closedFaceCount :
    cycles (C.turnAfterForest P num A.forest * C.outsidePairing P) =
      cycles (Equiv.sigmaCongrRight (A.stubTurn P live) * C.stubMate) := by
  let p := C.turnAfterForest P num A.forest
  have hc := assembledCover P C num A hturn live
  rw [← assembled_onStubs P C num A hturn live]
  apply cycles_close p (C.stubMark P) hc C.stubMate (p * C.outsidePairing P)
  · intro s
    apply congrArg p
    change C.outsidePairing P (C.exteriorMark P (C.ends.symm s)) =
      C.exteriorMark P (C.ends.symm (C.stubMate s))
    rw [C.outsidePairing_mark]
    simp [stubMate]
  · intro x hx
    change p (C.outsidePairing P x) = p x
    apply congrArg p
    apply C.outsidePairing_off_mark
    rintro ⟨q,rfl⟩
    exact hx ⟨C.ends q, by simp [stubMark]⟩

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementContour
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The internal connectivity test of a record, on its numbered vertices. -/
abbrev InternallyConnected :=
  (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Connected

/-- Advance by one numbered port, wrapping around that vertex. -/
def contourTurn : Perm R.Dart := Equiv.sigmaCongrRight fun v => finRotate (R.typeAt v).degree.val

theorem contourTurn_sameCycle (x y : R.Dart) : R.contourTurn.SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · exact fun h => sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm R.Vertex))
      (j := Sigma.fst) (fun _ => rfl) h)
  · rcases x with ⟨v, a⟩
    rintro rfl
    exact semiconj_perm_sameCycle (j := Sigma.mk _) (fun _ => rfl) (rotate_sameCycle a _)

/-- The vertex index precedes the slot index when comparing numbered darts. -/
abbrev dartOrder : LinearOrder R.Dart := inferInstanceAs (LinearOrder (Lex R.Dart))

/-- Each internal wire occurs once, represented by its outgoing dart. -/
def contourPairs : List (R.Dart × R.Dart) :=
  let darts := (Finset.univ : Finset (Lex R.Dart)).filter fun x =>
    R.opposite (ofLex x) ≠ ofLex x ∧ (ofLex x).side = false
  (darts.sort (· ≤ ·)).map fun x => (ofLex x, R.opposite (ofLex x))

@[simp] theorem mem_contourPairs {x y : R.Dart} : (x,y) ∈ R.contourPairs ↔
    R.opposite x ≠ x ∧ x.side = false ∧ R.opposite x = y := by
  unfold contourPairs
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨e, ⟨hne, hside⟩, rfl, rfl⟩
    exact ⟨hne, hside, rfl⟩
  · rintro ⟨h, hd, rfl⟩
    exact ⟨toLex x, ⟨h, hd⟩, rfl, rfl⟩

/-- The retained internal wires, in deterministic record order. -/
def contourForest : List (R.Dart × R.Dart) :=
  forestEdges (SameCycle.setoid R.contourTurn) R.contourPairs

/-- The positive boundary walk crosses a retained wire and then turns at the vertex. -/
def contourPerm : Perm R.Dart := R.contourTurn * swaps R.contourForest

theorem joins_wire {D : Type*} (s : Setoid D) (l : List (D × D)) {x y : D}
    (h : (x, y) ∈ l) : joins s l x y := by
  induction l generalizing s with
  | nil => simp at h
  | cons ab l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_joins (glue s x y) l (glue_pair s x y)
    · exact ih _ h

/-- Each component of the graph of all internal wires is a single orbit
for the contour of the retained forest, before imposing connectivity. -/
theorem contourPerm_orbits : SameCycle.setoid R.contourPerm =
    joins (SameCycle.setoid R.contourTurn) R.contourPairs := by
  let s := SameCycle.setoid R.contourTurn
  let l := R.contourPairs
  apply setoid_eq_of_card_eq
  · rw [← forestEdges_joins s l]
    exact sameCycle_joins le_rfl _
  · have hCycle := forestEdges_cycles R.contourTurn s le_rfl l
    have hCard := forestEdges_card s l
    rw [cycles_eq_card_classes, cycles_eq_card_classes] at hCycle
    change (Nat.card (Quotient (joins s l)) : ℤ) + (forestEdges s l).length =
      Nat.card (Quotient (SameCycle.setoid R.contourTurn)) at hCard
    change (Nat.card (Quotient (SameCycle.setoid R.contourPerm)) : ℤ) =
      Nat.card (Quotient (SameCycle.setoid R.contourTurn)) - (forestEdges s l).length at hCycle
    change Nat.card (Quotient (SameCycle.setoid R.contourPerm)) = Nat.card (Quotient (joins s l))
    omega

/-- The entire numbered dart set of a connected record is covered by one orbit. -/
theorem contourPerm_sameCycle (hc : R.InternallyConnected) (x y : R.Dart) :
    R.contourPerm.SameCycle x y := by
  let s := joins (SameCycle.setoid R.contourTurn) R.contourPairs
  have vertex {x y : R.Dart} (h : x.1 = y.1) : s x y :=
    le_joins _ _ ((R.contourTurn_sameCycle x y).2 h)
  have wire (e : R.Wire) : s e.val (R.opposite e.val) :=
    joins_wire _ _ ((mem_contourPairs R).2 ⟨e.property.1, e.property.2, rfl⟩)
  have adj {v w : R.Vertex} (h : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Adj v w) :
      ∃ a b : R.Dart, a.1 = v ∧ b.1 = w ∧ s a b := by
    obtain ⟨_, e, h | h⟩ := h
    · exact ⟨e.val, R.opposite e.val, h.1, h.2, wire e⟩
    · exact ⟨R.opposite e.val, e.val, h.2, h.1, s.symm (wire e)⟩
  have walk {v w : R.Vertex} (p : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Walk v w) :
      ∀ a b : R.Dart, a.1 = v → b.1 = w → s a b := by
    induction p with
    | nil => exact fun a b h h' => vertex (h.trans h'.symm)
    | cons h p ih =>
      intro a b ha hb
      obtain ⟨u,u',hu,hu',hwire⟩ := adj h
      exact s.trans (vertex (ha.trans hu.symm)) (s.trans hwire (ih u' b hu' hb))
  change SameCycle.setoid R.contourPerm x y
  rw [contourPerm_orbits]
  exact walk (hc.preconnected x.1 y.1).some x y rfl rfl

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementContourForest
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The forest involution of a numbered patch record

Each retained band pairs two numbered ports of an actual internal wire.
Its two ports contribute one to the drop in the number of vertex cycles.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

theorem opposite_sq : R.opposite * R.opposite = 1 :=
  Equiv.ext R.involutive

theorem paired_of_mem_contourForest (ab : R.Dart × R.Dart) (h : ab ∈ R.contourForest) :
    R.opposite ab.1 = ab.2 :=
  ((R.mem_contourPairs).mp ((forestEdges_sublist _ _).subset h)).2.2

/-- The forest crosses a recorded internal wire or fixes the dart. -/
theorem contourForest_sub (x : R.Dart) :
    swaps R.contourForest x = x ∨ swaps R.contourForest x = R.opposite x :=
  PlanarSurgery.swaps_paired_sub R.opposite R.opposite_sq _ R.paired_of_mem_contourForest x

/-- The boundary port names are fixed by the forest involution. -/
@[simp] theorem contourForest_stub (x : R.Stub) : swaps R.contourForest x.val = x.val :=
  (R.contourForest_sub x.val).elim id (fun h => h.trans x.property)

/-- Crossing a retained band twice returns to the original numbered port. -/
theorem contourForest_sq : swaps R.contourForest * swaps R.contourForest = 1 :=
  PlanarSurgery.swaps_paired_sq R.opposite R.opposite_sq _ R.paired_of_mem_contourForest

/-- Every merger of two vertex cycles accounts for both ports of one retained band. -/
theorem contourForest_cycle_cost :
    2 * (cycles R.contourTurn - cycles R.contourPerm) = ((swaps R.contourForest).support.card : ℤ) := by
  have hs := PlanarSurgery.forest_support_card_of_sq R.contourTurn R.contourPairs R.contourForest_sq
  have hc := forestEdges_cycles R.contourTurn (SameCycle.setoid R.contourTurn) le_rfl R.contourPairs
  change (swaps R.contourForest).support.card = 2 * R.contourForest.length at hs
  change cycles R.contourPerm = cycles R.contourTurn - R.contourForest.length at hc
  omega

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordContourReturnForest
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The record contour on the assembled piece's port names

Reading a port name identifies the internal wire pairing with the opposite
in the record. Relabeling the vertex and forest permutations therefore gives
the same boundary walk and cycle cost in the assembly coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The recorded port rotation in internal wire and stub coordinates. -/
def pieceContourTurn : Perm ((R.toPiece.Edge × Bool) ⊕ R.Stub) :=
  R.endEquiv.symm.permCongr R.contourTurn

/-- The retained internal wire pairing in the piece coordinates. -/
def pieceForest : Perm ((R.toPiece.Edge × Bool) ⊕ R.Stub) :=
  R.endEquiv.symm.permCongr (swaps R.contourForest)

@[simp] theorem endEquiv_pieceContourTurn (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (R.pieceContourTurn x) = R.contourTurn (R.endEquiv x) :=
  R.endEquiv.apply_symm_apply _

@[simp] theorem endEquiv_pieceForest (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (R.pieceForest x) = swaps R.contourForest (R.endEquiv x) :=
  R.endEquiv.apply_symm_apply _

@[simp] theorem endEquiv_pieceContour (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv ((R.pieceContourTurn * R.pieceForest) x) = R.contourPerm (R.endEquiv x) := by
  simp only [mul_apply, endEquiv_pieceContourTurn, endEquiv_pieceForest, contourPerm]

theorem endEquiv_insideMate (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.endEquiv (Equiv.sumCongr PortGraph.cross (Equiv.refl _) x) = R.opposite (R.endEquiv x) := by
  rcases x with ⟨e,(_|_)⟩ | s
  · rfl
  · exact (R.involutive e.val).symm
  · exact s.property.symm

/-- In a family of assembled records, the right-hand alternative is the action
of `StubPairing.insideMate` for this occurrence. -/
theorem pieceForest_sub (x : (R.toPiece.Edge × Bool) ⊕ R.Stub) :
    R.pieceForest x = x ∨ R.pieceForest x = Equiv.sumCongr PortGraph.cross (Equiv.refl _) x := by
  rcases R.contourForest_sub (R.endEquiv x) with h | h
  · exact Or.inl (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans h))
  · exact Or.inr (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans
      (h.trans (R.endEquiv_insideMate x).symm)))

/-- The relabeling identifies the support with the same set of numbered ports. -/
theorem pieceForest_support_card :
    R.pieceForest.support.card = (swaps R.contourForest).support.card := by
  apply Finset.card_bij' (fun x _ => R.endEquiv x) (fun y _ => R.endEquiv.symm y)
  · intro x hx
    exact mem_support.mpr (fun h => mem_support.mp hx
      (R.endEquiv.injective ((R.endEquiv_pieceForest x).trans h)))
  · intro y hy
    refine mem_support.mpr (fun h => mem_support.mp hy ?_)
    simpa only [endEquiv_pieceForest, apply_symm_apply] using congrArg R.endEquiv h
  · exact fun x _ => R.endEquiv.symm_apply_apply x
  · exact fun y _ => R.endEquiv.apply_symm_apply y

/-- Merging vertex cycles into the piece contours costs half the forest support. -/
theorem pieceForest_cycle_cost :
    2 * (cycles R.pieceContourTurn - cycles (R.pieceContourTurn * R.pieceForest)) =
      (R.pieceForest.support.card : ℤ) := by
  rw [cycles_equiv _ _ R.endEquiv R.endEquiv_pieceContourTurn,
    cycles_equiv _ _ R.endEquiv R.endEquiv_pieceContour, R.pieceForest_support_card]
  exact R.contourForest_cycle_cost

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementContourWord
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Boundary words of numbered patch records

The positive boundary word starts at the lexicographically first stub. A closed
patch starts at its first dart, and a patch with no darts has the empty word.
Reading the fixed darts in traversal order numbers the stubs for replacement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The positive orbit based at a dart, including singleton orbits. -/
def contourFrom (x : R.Dart) : List R.Dart :=
  if R.contourPerm x = x then [x] else R.contourPerm.toList x

theorem contourFrom_isBoundary (x : R.Dart) : IsBoundary R.contourPerm (R.contourFrom x) := by
  unfold contourFrom
  split_ifs with hx
  · refine ⟨by simp, ?_⟩
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    simpa using hx
  · refine ⟨nodup_toList _ _, ?_⟩
    intro y hy
    rw [formPerm_toList, cycleOf_apply, ite_eq_left (mem_toList_iff.mp hy).1]

@[simp] theorem contourFrom_head (x : R.Dart) : (R.contourFrom x).head? = some x := by
  unfold contourFrom
  split_ifs with h
  · rfl
  · have hx := mem_support.mpr h
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (length_toList_pos_of_mem_support _ _ hx),
      toList_getElem_zero _ _ hx]

theorem mem_contourFrom (hc : R.InternallyConnected) (x y : R.Dart) : y ∈ R.contourFrom x :=
  (R.contourFrom_isBoundary x).mem_of_sameCycle
    (List.mem_of_mem_head? (by simp)) (R.contourPerm_sameCycle hc x y)

/-- The least stub in the recorded order of vertex and slot numbers. -/
def contourAnchor (h : Nonempty R.Stub) : R.Stub :=
  letI := R.dartOrder
  Finset.univ.min' (@Finset.univ_nonempty R.Stub _ h)

/-- Start at the least stub, or at the least dart if every dart is paired. -/
def contourWord : List R.Dart :=
  letI := R.dartOrder
  if hs : Nonempty R.Stub then R.contourFrom (R.contourAnchor hs).val
  else if hd : Nonempty R.Dart then R.contourFrom (Finset.univ.min' (@Finset.univ_nonempty _ _ hd))
  else []

theorem contourWord_isBoundary : IsBoundary R.contourPerm R.contourWord := by
  unfold contourWord
  split_ifs
  · exact R.contourFrom_isBoundary _
  · exact R.contourFrom_isBoundary _
  · exact ⟨by simp, by simp⟩

theorem mem_contourWord (hc : R.InternallyConnected) (x : R.Dart) : x ∈ R.contourWord := by
  unfold contourWord
  split_ifs with hs hd
  · exact R.mem_contourFrom hc _ _
  · exact R.mem_contourFrom hc _ _
  · exact (hd ⟨x⟩).elim

/-- Retain exactly the stubs, in the order they occur in the boundary word. -/
def contourStubWord : List R.Stub :=
  (R.contourWord.filter fun x => decide (R.opposite x = x)).attachWith _
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)

theorem contourStubWord_values : R.contourStubWord.map Subtype.val =
    R.contourWord.filter (fun x => decide (R.opposite x = x)) := by
  simp [contourStubWord]

theorem contourStubWord_nodup : R.contourStubWord.Nodup := by
  apply List.Nodup.of_map Subtype.val
  rw [R.contourStubWord_values]
  exact R.contourWord_isBoundary.nodup.filter _

theorem mem_contourStubWord (hc : R.InternallyConnected) (s : R.Stub) : s ∈ R.contourStubWord := by
  rw [contourStubWord, List.mem_attachWith, List.mem_filter]
  exact ⟨R.mem_contourWord hc _, decide_eq_true s.property⟩

def contourWordEquiv (hc : R.InternallyConnected) : Fin R.contourStubWord.length ≃ R.Stub :=
  List.Nodup.getEquivOfForallMemList _ R.contourStubWord_nodup (R.mem_contourStubWord hc)

theorem length_contourStubWord (hc : R.InternallyConnected) :
    R.contourStubWord.length = Fintype.card R.Stub := by
  simpa using Fintype.card_congr (R.contourWordEquiv hc)

/-- Number the stubs of a connected record in positive boundary order. -/
def contourStubEquiv (hc : R.InternallyConnected) : Fin (Fintype.card R.Stub) ≃ R.Stub :=
  (finCongr (R.length_contourStubWord hc).symm).trans (R.contourWordEquiv hc)

theorem contourStubWord_eq_ofFn (hc : R.InternallyConnected) :
    R.contourStubWord = List.ofFn (R.contourStubEquiv hc) :=
  (List.ofFn_get _).symm.trans (List.ofFn_congr (R.length_contourStubWord hc) _)

/-- When the last stub is designated as the output, its predecessors are the
polygon sites, in boundary order. -/
theorem contourStubWord_eq_prefix_append_last (hc : R.InternallyConnected) {n : ℕ}
    (hcard : Fintype.card R.Stub = n + 1) :
    R.contourStubWord =
      List.ofFn (fun i : Fin n => R.contourStubEquiv hc (i.castSucc.cast hcard.symm)) ++
        [R.contourStubEquiv hc ((Fin.last n).cast hcard.symm)] := by
  rw [R.contourStubWord_eq_ofFn hc, List.ofFn_congr hcard, List.ofFn_succ', List.concat_eq_append]

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordContourReturn
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # First return of a numbered record in assembly coordinates

An assembly dart records its wire end or its stub name. Transporting the old
contour along that identification preserves its orientation. The literal first
return on the right summand is the cycle on the recorded list of stub names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

open PlanarSurgery
variable {K : ℕ} (R : PatchShape K)

theorem pieceContour_step (x : R.Dart) :
    R.endEquiv.symm (R.contourPerm x) = (R.pieceContourTurn * R.pieceForest) (R.endEquiv.symm x) := by
  simp [pieceContourTurn, pieceForest, contourPerm, Equiv.permCongr_apply, mul_apply]

/-- The assembled piece still has a single contour, with closing ports identified by name. -/
theorem pieceContour_sameCycle (hc : R.InternallyConnected) (x y : (R.Wire × Bool) ⊕ R.Stub) :
    (R.pieceContourTurn * R.pieceForest).SameCycle x y := by
  obtain ⟨a, rfl⟩ := R.endEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := R.endEquiv.symm.surjective y
  exact semiconj_perm_sameCycle R.pieceContour_step (R.contourPerm_sameCycle hc a b)

theorem read_endEquiv (x : R.Dart) :
    ((R.endEquiv.symm x).getRight?).map Subtype.val = Option.guard (fun x => decide (R.opposite x = x)) x := by
  obtain ⟨z, rfl⟩ := R.endEquiv.surjective x
  rw [Equiv.symm_apply_apply]
  rcases z with ⟨e, (_ | _)⟩ | s
  · change none = Option.guard _ e.val
    simp [Option.guard, e.property.1]
  · change none = Option.guard _ (R.opposite e.val)
    have hne : R.opposite (R.opposite e.val) ≠ R.opposite e.val := by
      rw [R.involutive]
      exact e.property.1.symm
    simp [Option.guard, hne]
  · change some s.val = Option.guard _ s.val
    simp [Option.guard, s.property]

/-- Dropping the wire summand from the transported contour recovers the recorded names. -/
theorem pieceContour_read_word :
    (R.contourWord.map R.endEquiv.symm).filterMap Sum.getRight? = R.contourStubWord := by
  apply List.map_injective_iff.2 Subtype.val_injective
  rw [R.contourStubWord_values, List.filterMap_map, List.map_filterMap, ← List.filterMap_eq_filter]
  apply congrArg (fun f => List.filterMap f R.contourWord)
  funext x
  exact R.read_endEquiv x

/-- The positive first return on named stubs in the old assembled piece is
exactly the cyclic permutation of the canonical filtered word. -/
theorem pieceContour_onStubs (hc : R.InternallyConnected)
    (cover : Covers (R.pieceContourTurn * R.pieceForest) Function.Embedding.inr) :
    onStubs (R.pieceContourTurn * R.pieceForest) Function.Embedding.inr cover = R.contourStubWord.formPerm := by
  have h := R.contourWord_isBoundary.map _ R.endEquiv.symm.injective R.pieceContour_step
  have hr : Function.IsPartialInv (Sum.inr : R.Stub → (R.Wire × Bool) ⊕ R.Stub) Sum.getRight? := by
    intro s d
    exact Sum.getRight?_eq_some_iff.trans eq_comm
  have h' := onStubs_boundary_of_read _ Function.Embedding.inr cover _ hr h
  have hword := Eq.mp (congrArg (IsBoundary (onStubs _ _ cover)) R.pieceContour_read_word) h'
  exact Equiv.ext fun s => hword.turn _ (R.mem_contourStubWord hc s)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_OldAssemblyForest
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The forest and stub order of the reconstructed old map

The rotation of the old numbered map agrees with the rotation read in each
record. Its forest consists of the wires retained by the recorded Kruskal
order. Thus its returns to the stubs use the recorded positive boundary word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
    (connected : ∀ j, (R j).shape.InternallyConnected)

/-- Disk contours obtained from the sorted old records and their internal wires. -/
def diskData : StubPairing.PieceDiskData (pieces R) where
  turn j := (R j).shape.pieceContourTurn
  forest j := (R j).shape.pieceForest
  subpair j := (R j).shape.pieceForest_sub
  oneBoundary j := (R j).shape.pieceContour_sameCycle (connected j)
  cost j := by
    have h := (R j).shape.pieceForest_cycle_cost
    simp only [HyperbolicObstruction.PictureSwitch.cycles_eq_card_classes] at h ⊢
    convert! h using 1
    all_goals try with_reducible_and_instances rfl
    congr 3
    exact Subsingleton.elim _ _

theorem diskData_stubTurn (live : ∀ j, Nonempty (R j).shape.Stub) (j : J) :
    (diskData R connected).stubTurn (pieces R) live j = (R j).shape.contourStubWord.formPerm :=
  (R j).shape.pieceContour_onStubs (connected j) _

variable (C : StubPairing (fun j => (R j).shape.Stub)) [Fintype J]
    (r : vertices R) (hc : (graph R C).ConnectedFrom r)

/-- The reconstructed old map uses these same local rotations, including at
the original ends of cut wires. -/
theorem diskData_asMap_turn (x : C.Edge (pieces R) × Bool) :
    C.dartEquiv (pieces R) ((asMap R C r hc).num.turn x) =
      Equiv.sigmaCongrRight (diskData R connected).turn (C.dartEquiv (pieces R) x) :=
  dartEquiv_asMap_turn R C r hc x

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarAssemblyForest
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euler counts for an assembly of patch forests

A turn and a forest step preserve the occurrence coordinate. Their cycle
counts and the number of moved forest darts therefore sum over the pieces.
Each connected disk contour has one cycle in its occurrence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} [Fintype J] [∀ i, Fintype (S i)]
    (C : StubPairing S) (P : ∀ i, OpenPiece (S i))
    (num : (C.assemble P).Numbering) (t f : ∀ i, Perm (PieceDart P i))
    (ht : ∀ x, C.dartEquiv P (num.turn x) = Equiv.sigmaCongrRight t (C.dartEquiv P x))

include ht in
/-- Each local tree contraction decreases its vertex count once per band.
The global forest accounts for exactly that many pairs of moved darts. -/
theorem assembly_forest_cost
    (hcost : ∀ i, 2 * (cycles (t i) - cycles (t i * f i)) = ((f i).support.card : ℤ)) :
    2 * (cycles num.turn - cycles (num.turn * C.liftPiecePerm P f)) =
      ((C.liftPiecePerm P f).support.card : ℤ) := by
  have h₁ : cycles num.turn = ∑ i, cycles (t i) := by
    simpa only [cycles_eq_card_classes] using cycles_of_piecePerm (C.dartEquiv P) num.turn t ht
  have h₂ : cycles (num.turn * C.liftPiecePerm P f) = ∑ i, cycles (t i * f i) := by
    simpa only [cycles_eq_card_classes] using cycles_of_piecePerm (C.dartEquiv P)
      (num.turn * C.liftPiecePerm P f) _ (C.dartEquiv_turnAfterForest P num t f ht)
  have h₃ : (C.liftPiecePerm P f).support.card = ∑ i, (f i).support.card := by
    convert! support_card_of_piecePerm (C.dartEquiv P) (C.liftPiecePerm P f) f
      (C.dartEquiv_liftPiecePerm P f) using 1
    all_goals try with_reducible_and_instances rfl
  rw [h₁,h₂,h₃,Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hcost i

variable (orbit : ∀ i (a b : PieceDart P i), (t i * f i).SameCycle a b)

include ht orbit in
omit [∀ i, Fintype (S i)] in
/-- The cycles after the forest step are exactly the occurrence fibers. -/
theorem assembly_forest_orbit (x y : C.Edge P × Bool) :
    (num.turn * C.liftPiecePerm P f).SameCycle x y ↔ (C.dartEquiv P x).1 = (C.dartEquiv P y).1 :=
  sameCycle_iff_piece (C.dartEquiv P) _ _ (C.dartEquiv_turnAfterForest P num t f ht) orbit x y

include ht orbit in
omit [∀ i, Fintype (S i)] in
/-- When every occurrence has a stub, no occurrence disappears from the
count of disk contours. -/
theorem assembly_forest_cycles (stubs : ∀ i, Nonempty (S i)) :
    cycles (num.turn * C.liftPiecePerm P f) = Fintype.card J := by
  apply cycles_of_classifier _ (fun x => (C.dartEquiv P x).1) (C.assembly_forest_orbit P num t f ht orbit)
  intro i
  exact ⟨C.stubMark P ⟨i,(stubs i).some⟩, congrArg Sigma.fst (C.dartEquiv_stubMark P _)⟩

include ht orbit in
/-- Euler's equation for a spherical assembly with the selected internal
forest and the original pairing of exterior stubs. -/
theorem assembly_forest_euler
    (sub : ∀ i d, f i d = d ∨ f i d = insideMate P i d)
    (hcost : ∀ i, 2 * (cycles (t i) - cycles (t i*f i)) = ((f i).support.card : ℤ))
    (hs : num.rotation.picture.GenusZero) :
    cycles (num.turn * C.liftPiecePerm P f) +
      cycles ((num.turn * C.liftPiecePerm P f) * C.outsidePairing P) -
      ((C.outsidePairing P).support.card : ℤ)/2 =
      2 * (Nat.card (Quotient num.rotation.picture.components) : ℤ) := by
  let M := num.rotation.picture
  have hv : M.vertex = num.turn := num.rotation.picture_vertex
  have cost := C.assembly_forest_cost P num t f ht hcost
  rw [← hv] at cost ⊢
  apply PlanarSurgery.forest_euler_of_fibers M (fun x => (C.dartEquiv P x).1)
    (C.liftPiecePerm P f) (C.outsidePairing P) (C.liftPiecePerm_subpairing P f sub) _ _
    (C.outsidePairing_apply P) _ (by omega) hs
  · intro x
    rw [hv,ht]
    rfl
  · intro x
    rw [C.dartEquiv_liftPiecePerm]
    rfl
  · rw [hv]
    exact C.assembly_forest_orbit P num t f ht orbit

include ht in
/-- When the pieces themselves are trees, the equality on contours is
equivalent to sphericity of the glued numbered map. -/
theorem assembly_inside_euler_iff
    (hcost : ∀ i, 2 * (cycles (t i) - cycles (t i * insideMate P i)) = ((insideMate P i).support.card : ℤ)) :
    (cycles (num.turn * C.liftPiecePerm P (insideMate P)) +
      cycles ((num.turn * C.liftPiecePerm P (insideMate P)) * C.outsidePairing P) -
      ((C.outsidePairing P).support.card : ℤ)/2 =
      2 * (Nat.card (Quotient num.rotation.picture.components) : ℤ)) ↔ num.rotation.picture.GenusZero := by
  let M := num.rotation.picture
  have hv : M.vertex = num.turn := num.rotation.picture_vertex
  have cost := C.assembly_forest_cost P num t (insideMate P) ht hcost
  rw [← hv] at cost ⊢
  apply PlanarSurgery.forest_euler_iff_of_full M _ _
    (C.liftPiecePerm_subpairing P _ fun _ _ => Or.inr rfl) _ (C.inside_mul_outsidePairing P) (by omega)
  rintro ⟨e | e,b⟩
  · left
    apply (C.dartEquiv P).injective
    rw [C.dartEquiv_liftPiecePerm]
    rfl
  · exact Or.inr rfl

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarSingleOccurrence
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sphericity of a single replacement disk

There are no exterior wires when the assembly has just one occurrence. Its
tree contour is both the contracted vertex and its only face if any darts
exist. With no darts all terms of the picture Euler equation vanish.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} [Fintype J] [∀ i, Fintype (S i)]

theorem singleOccurrence_spherical [Subsingleton J] (C : StubPairing S) (P : ∀ i, OpenPiece (S i))
    (num : (C.assemble P).Numbering) (A : PieceDiskData P)
    (ht : ∀ x, C.dartEquiv P (num.turn x) = Equiv.sigmaCongrRight A.turn (C.dartEquiv P x))
    (r : Vertex P) (hc : (C.assemble P).ConnectedFrom r) (full : A.forest = insideMate P) :
    num.rotation.picture.GenusZero := by
  cases isEmpty_or_nonempty (C.Edge P) with
  | inl h => simp [PictureMap.GenusZero, PictureMap.euler, cycles_eq_card_classes]
  | inr h =>
    have hout : C.outsidePairing P = 1 := by
      apply Equiv.ext
      intro x
      exact (C.outsidePairing_apply P x).trans (ite_eq_left (Subsingleton.elim _ _))
    have orbits := C.assembly_forest_orbit P num A.turn A.forest ht A.oneBoundary
    rw [full] at orbits
    let p := num.turn * C.liftPiecePerm P (insideMate P)
    have horbit (x y : C.Edge P × Bool) : p.SameCycle x y := (orbits x y).mpr (Subsingleton.elim _ _)
    have hcycles : cycles p = 1 := by
      simpa only [Fintype.card_unit, Nat.cast_one] using cycles_of_classifier p (fun _ => ())
        (fun x y => ⟨fun _ => rfl, fun _ => horbit x y⟩) (fun _ => ⟨(h.some,false),rfl⟩)
    have hcomponent := num.rotation.picture_component_card (PlanarPatch.underlying_connected_of_connectedFrom _ _ hc)
    apply (C.assembly_inside_euler_iff P num A.turn ht (full ▸ A.cost)).mp
    change cycles p + cycles (p * C.outsidePairing P) - _ = _
    rw [hout, mul_one, hcycles, hcomponent]
    simp

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarAssemblySpherical
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sphericity of a replacement glued along the same external wires

On the common stub set the vertex count is the number of occurrences, every
external wire contributes one edge, and the face permutation crosses a wire
then takes the next stub on the local tree boundary. Equality of those cyclic
orders identifies the Euler count of the two assembled numbered maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.StubPairing

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch PlanarSurgery

universe u
variable {J : Type u} {S : J → Type u} [Fintype J] [∀ i, Fintype (S i)]
    (C : StubPairing S) (P Q : ∀ i, OpenPiece (S i))
    (n : (C.assemble P).Numbering) (m : (C.assemble Q).Numbering)
    (A : PieceDiskData P) (B : PieceDiskData Q)
    (ht : ∀ x, C.dartEquiv P (n.turn x) = Equiv.sigmaCongrRight A.turn (C.dartEquiv P x))
    (hu : ∀ x, C.dartEquiv Q (m.turn x) = Equiv.sigmaCongrRight B.turn (C.dartEquiv Q x))

omit [∀ i, Fintype (S i)] in
/-- The component of every nonempty connected numbered assembly is intrinsic
to the incidence graph. -/
theorem one_component [Nonempty C.Wire] (r : Vertex P) (h : (C.assemble P).ConnectedFrom r) :
    Nat.card (Quotient n.rotation.picture.components) = 1 := by
  let : Nonempty (C.Edge P) := ⟨Sum.inl (Classical.arbitrary C.Wire)⟩
  exact n.rotation.picture_component_card (PlanarPatch.underlying_connected_of_connectedFrom _ r h)

include ht hu in
theorem spherical_replacement_of_live (live : ∀ i, Nonempty (S i)) (r : Vertex P) (s : Vertex Q)
    (hr : (C.assemble P).ConnectedFrom r) (hs : (C.assemble Q).ConnectedFrom s)
    (full : B.forest = insideMate Q)
    (matchTurn : ∀ i, A.stubTurn P live i = B.stubTurn Q live i)
    (hG : n.rotation.picture.GenusZero) : m.rotation.picture.GenusZero := by
  let : Nonempty C.Wire := ⟨(C.ends.symm ⟨r.1,(live r.1).some⟩).1⟩
  have old := C.assembly_forest_euler P n A.turn A.forest ht A.oneBoundary A.subpair A.cost hG
  have c₁ := C.assembly_forest_cycles P n A.turn A.forest ht A.oneBoundary live
  have c₂ := C.assembly_forest_cycles Q m B.turn B.forest hu B.oneBoundary live
  have f₁ := closedFaceCount P C n A ht live
  have f₂ := closedFaceCount Q C m B hu live
  have ho := C.one_component P n r hr
  have hn := C.one_component Q m s hs
  have cost := B.cost
  rw [full] at cost
  apply (C.assembly_inside_euler_iff Q m B.turn hu cost).mp
  rw [← full, c₂, C.outsidePairing_support_card, hn]
  rw [c₁, C.outsidePairing_support_card, ho] at old
  change _ + cycles (C.turnAfterForest P n A.forest * C.outsidePairing P) - _ = _ at old
  change _ + cycles (C.turnAfterForest Q m B.forest * C.outsidePairing Q) - _ = _
  rw [f₁, funext matchTurn] at old
  rwa [f₂]

include ht hu in
/-- Replacing every connected patch by a disk tree with the specified cyclic
stub order preserves sphericity of the assembled map, including zero stubs. -/
theorem spherical_replacement (r : Vertex P) (s : Vertex Q)
    (hr : (C.assemble P).ConnectedFrom r) (hs : (C.assemble Q).ConnectedFrom s)
    (represented : ∀ i, Nonempty (P i).Vertex) (full : B.forest = insideMate Q)
    (matchTurn : ∀ (live : ∀ i, Nonempty (S i)) i, A.stubTurn P live i = B.stubTurn Q live i)
    (hG : n.rotation.picture.GenusZero) : m.rotation.picture.GenusZero := by
  cases subsingleton_or_nontrivial J with
  | inl h => exact C.singleOccurrence_spherical Q m B hu s hs full
  | inr h =>
    have live := C.nonempty_stub (C.occurrence_connected P hr represented)
    exact C.spherical_replacement_of_live P Q n m A B ht hu live r s hr hs full (matchTurn live) hG

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementSmallShape
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1 _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numbered replacement ports and the single-role template

The tag in a catalogue port determines one replacement. Within that
replacement the port is exactly one of the internal incidences or one of
the attached old stubs. For a one-vertex replacement only the stubs occur.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementTemplate

/-- Internal ports and attached stubs, with the catalogue tag omitted. -/
abbrev LocalPort (t : ReplacementTemplate) (v : t.Role) :=
  t.graph.Port v ⊕ {s : t.Stub // t.attach s = v}

variable {J : Type*} (T : J → ReplacementTemplate)

/-- Reinserting the catalogue tag in a port of one replacement. -/
def tagPort (j : J) (v : (T j).Role) : LocalPort (T j) v → RolePort T ⟨j,v⟩
  | .inl p => ⟨.inl (⟨j,p.val.1⟩,p.val.2), congrArg (Sigma.mk j) p.property⟩
  | .inr s => ⟨.inr ⟨j,s.val⟩, congrArg (Sigma.mk j) s.property⟩

theorem tagPort_bijective (j : J) (v : (T j).Role) : Function.Bijective (tagPort T j v) := by
  constructor
  · rintro (p|s) (q|t) h
    · have e := Sum.inl.inj (congrArg Subtype.val h)
      have hw := (Sigma.mk.inj_iff.mp (congrArg Prod.fst e)).2.eq
      have hb := congrArg (fun z : (Σ j, (T j).Wire) × Bool => z.2) e
      exact congrArg Sum.inl (Subtype.ext (Prod.ext hw hb))
    · have hh := congrArg Subtype.val h
      contradiction
    · have hh := congrArg Subtype.val h
      contradiction
    · exact congrArg Sum.inr (Subtype.ext (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val h))).2.eq)
  · rintro ⟨(⟨⟨k,e⟩,b⟩ | ⟨k,s⟩), h⟩
    · obtain rfl : k = j := congrArg Sigma.fst h
      exact ⟨.inl ⟨(e,b),(Sigma.mk.inj_iff.mp h).2.eq⟩,rfl⟩
    · obtain rfl : k = j := congrArg Sigma.fst h
      exact ⟨.inr ⟨s,(Sigma.mk.inj_iff.mp h).2.eq⟩,rfl⟩

/-- The interface between a catalogue coefficient and a table on one template. -/
def localPortEquiv (a : Σ j, (T j).Role) : RolePort T a ≃ LocalPort (T a.1) a.2 :=
  (Equiv.ofBijective (tagPort T a.1 a.2) (tagPort_bijective T a.1 a.2)).symm

@[simp] theorem localPortEquiv_symm_apply (j : J) (v : (T j).Role) (p : LocalPort (T j) v) :
    (localPortEquiv T ⟨j,v⟩).symm p = tagPort T j v p := rfl

/-- Combine the fixed local numberings of a mixed catalogue into the
port-number lookup used by the replacement decoder. -/
def catalogueNumbering (slot : (a : Σ j, (T j).Role) → LocalPort (T a.1) a.2 ↪ Fin 4) :
    Numbering T := fun a => (localPortEquiv T a).toEmbedding.trans (slot a)

variable {B : Type} (direction : B → Bool)

def singleGraph : PortGraph Unit Empty := ⟨Empty.elim, Empty.elim⟩

def singleTree : RootedTreeData singleGraph () where
  edge := {
    toFun v := (v.property (Subsingleton.elim _ _)).elim
    invFun := Empty.elim
    left_inv v := (v.property (Subsingleton.elim _ _)).elim
    right_inv e := nomatch e }
  side _ := false
  at_child v := (v.property (Subsingleton.elim _ _)).elim
  depth _ := 0
  toward_root v := (v.property (Subsingleton.elim _ _)).elim

/-- The direct term of a patch with at most three stubs. Its only role
holds the entire open tensor and every stub retains its old polarity. -/
def singleRole : ReplacementTemplate.{0,0,0} where
  Role := Unit
  Wire := Empty
  Stub := B
  graph := singleGraph
  root := ()
  tree := singleTree
  attach _ := ()
  direction := direction

instance instFintypeRoleSingleRole : Fintype (singleRole direction).Role := inferInstanceAs (Fintype Unit)
instance instFintypeWireSingleRole : Fintype (singleRole direction).Wire := inferInstanceAs (Fintype Empty)
instance instFintypeStubSingleRole [Fintype B] : Fintype (singleRole direction).Stub := inferInstanceAs (Fintype B)

@[simp] theorem single_direction (s : B) : (singleRole direction).direction s = direction s := rfl

theorem single_role_count {b : ℕ} (hb : b ≤ 3) :
    Fintype.card (singleRole direction).Role = max 1 (b-2) := by
  change Fintype.card Unit = _
  rw [Fintype.card_unit]
  omega

/-- Every incident port of the single role is one specified exterior stub. -/
def singlePortEquiv (v : Unit) : LocalPort (singleRole direction) v ≃ B where
  toFun
    | .inl p => nomatch p.val.1
    | .inr s => s.val
  invFun s := .inr ⟨s,show () = v from Subsingleton.elim _ _⟩
  left_inv
    | .inl p => nomatch p.val.1
    | .inr _ => rfl
  right_inv _ := rfl

/-- Number the stub ports in their prescribed linear order. -/
def singleNumbering {b : ℕ} (order : B ≃ Fin b) (v : Unit) :
    LocalPort (singleRole direction) v ≃ Fin b := (singlePortEquiv direction v).trans order

@[simp] theorem singleNumbering_stub {b : ℕ} (order : B ≃ Fin b) (v : Unit)
    (s : {s : B // (singleRole direction).attach s = v}) :
    singleNumbering direction order v (.inr s) = order s.val := rfl

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TrivalentNumberedTurn
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.instFintypeEntry _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest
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
variable (O : OpenPiece S)

abbrev Ports (v : O.Vertex) := O.graph.Port v ⊕ {s // O.attach s = v}

/-- Gather the ports by owner in an open piece. -/
def localDarts : (Σ v, O.Ports v) ≃ ((O.Edge × Bool) ⊕ S) :=
  StubPairing.piecePorts (fun _ : PUnit.{u+1} => O) .unit

/-- A cycle through the numbered ports at each vertex of one open piece. -/
def slotTurn {n : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v)) : Perm ((O.Edge × Bool) ⊕ S) :=
  O.localDarts.permCongr (Equiv.sigmaCongrRight fun v => (num v).symm.permCongr (finRotate _))

theorem slotTurn_port {n : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v))
    (v : O.Vertex) (p : O.Ports v) :
    O.slotTurn num (O.localDarts ⟨v,p⟩) = O.localDarts ⟨v,(num v).symm (finRotate _ (num v p))⟩ := by
  simp [slotTurn]

/-- Replacing a slot count by an equal natural number preserves the turn. -/
theorem slotTurn_finCongr {n m : O.Vertex → ℕ} (num : ∀ v, O.Ports v ≃ Fin (n v))
    (hm : ∀ v, n v = m v) :
    O.slotTurn (fun v => (num v).trans (finCongr (hm v))) = O.slotTurn num := by
  ext a
  obtain ⟨⟨v,p⟩,rfl⟩ := O.localDarts.surjective a
  simp only [slotTurn_port, Equiv.trans_apply, Equiv.symm_trans_apply, rotate_cast]

end OpenPiece

/-- The assembly's occurrence rotation is the rotation of the single numbered piece. -/
theorem StubPairing.pieceTurn_eq_slotTurn {J : Type u} {T : J → Type u} [∀ j, Fintype (T j)]
    (P : ∀ j, OpenPiece (T j)) (num : StubPairing.PieceNumbering P) (j : J) :
    StubPairing.pieceTurn P num j = (P j).slotTurn (num j) := by
  have he : StubPairing.piecePorts P j = (P j).localDarts := by
    ext ⟨v,p⟩
    cases p <;> rfl
  unfold StubPairing.pieceTurn OpenPiece.slotTurn
  rw [he]

end PortGraph

namespace PlanarPatch.TrivalentTree

open PortGraph

variable {K V : Type*} {S : Type} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)
    (h : [] ∈ t.branchAddresses) (e : t.Stub ≃ S)

/-- The literal trivalent incidence piece with its boundary given original names. -/
def namedPiece : OpenPiece S where
  Vertex := t.Role
  Edge := t.InternalWire
  graph := t.internalGraph
  attach := t.attach h ∘ e.symm

theorem namedPiece_localDarts (v : t.Role) (p : (t.namedPiece h e).Ports v) :
    (t.namedPiece h e).localDarts ⟨v,p⟩ = t.nameEnds e ((t.namedDartEquiv h e.symm v) p).val := by
  cases p with
  | inl p => rfl
  | inr p =>
    change Sum.inr p.val = Sum.inr (e (e.symm p.val))
    rw [e.apply_symm_apply]

/-- Turning to the successor of the numbered slot in the assembly is the
positive turn in the trivalent tree's named contour. -/
theorem slotTurn_eq_namedTurn :
    (t.namedPiece h e).slotTurn (t.namedSlotEquiv h e.symm) = t.namedTurn h e := by
  ext a
  obtain ⟨⟨v,p⟩,rfl⟩ := (t.namedPiece h e).localDarts.surjective a
  obtain ⟨i,rfl⟩ := (t.namedSlotEquiv h e.symm v).symm.surjective p
  let n : (v : (t.namedPiece h e).Vertex) → (t.namedPiece h e).Ports v ≃ Fin 3 :=
    t.namedSlotEquiv h e.symm
  change (t.namedPiece h e).slotTurn n ((t.namedPiece h e).localDarts ⟨v, (n v).symm i⟩) =
    t.namedTurn h e ((t.namedPiece h e).localDarts ⟨v, (n v).symm i⟩)
  rw [(t.namedPiece h e).slotTurn_port n v ((n v).symm i), Equiv.apply_symm_apply]
  rw [t.namedPiece_localDarts h e v ((n v).symm (finRotate _ i)),
    t.namedPiece_localDarts h e v ((n v).symm i), ← nameEnds_turn]
  exact congrArg (t.nameEnds e) (t.positiveTurn_namedSlot h e.symm v i).symm

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordContourSmallReturn
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Boundary of the one-role replacement

Every dart of a direct term is an old named stub. Its vertex ports are numbered
in contour order, so one turn already reaches the next stub in the old word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape
open ReplacementTemplate PlanarSurgery

variable {K : ℕ} (R : PatchShape K)

/-- The direct term turns through the named stubs in their old contour order. -/
def singleTurn : Perm ((Empty × Bool) ⊕ R.Stub) :=
  Equiv.sumCongr (.refl _) R.contourStubWord.formPerm

/-- Cross all internal wires in the one-role term. -/
def singleMate : Perm ((Empty × Bool) ⊕ R.Stub) :=
  Equiv.sumCongr PortGraph.cross (.refl _)

@[simp] theorem singleMate_eq_one : R.singleMate = 1 := by
  apply Equiv.ext
  rintro (⟨e,_⟩ | s)
  · exact e.elim
  · rfl

theorem contourStubWord_successor (hc : R.InternallyConnected)
    (i : Fin (Fintype.card R.Stub)) :
    R.contourStubWord.formPerm (R.contourStubEquiv hc i) =
      R.contourStubEquiv hc (finRotate _ i) := by
  rw [R.contourStubWord_eq_ofFn hc, List.ofFn_eq_map,
    formPerm_map_apply _ (R.contourStubEquiv hc).injective,
    ← (finRange_boundary _).turn i (List.mem_finRange i)]

/-- The single role's actual local port numbering gives the stated boundary turn. -/
theorem singleTurn_numbered (hc : R.InternallyConnected) :
    ((singleRole (fun s : R.Stub => s.val.side)).piece).slotTurn
      (singleNumbering _ (R.contourStubEquiv hc).symm) = R.singleTurn := by
  let O := (singleRole (fun s : R.Stub => s.val.side)).piece
  let num : (v : O.Vertex) → O.Ports v ≃ Fin (Fintype.card R.Stub) :=
    singleNumbering (fun s : R.Stub => s.val.side) (R.contourStubEquiv hc).symm
  apply Equiv.ext
  intro d
  obtain ⟨⟨v,p⟩,rfl⟩ := O.localDarts.surjective d
  obtain ⟨i,rfl⟩ := (num v).symm.surjective p
  change O.slotTurn num (O.localDarts ⟨v,(num v).symm i⟩) = _
  rw [OpenPiece.slotTurn_port, Equiv.apply_symm_apply]
  exact congrArg Sum.inr (R.contourStubWord_successor hc i).symm

/-- The contour has one orbit whenever there are any darts. -/
theorem singleContour_sameCycle (hc : R.InternallyConnected) (x y : (Empty × Bool) ⊕ R.Stub) :
    (R.singleTurn * R.singleMate).SameCycle x y := by
  rw [singleMate_eq_one, mul_one]
  rcases x with ⟨e,_⟩ | x
  · exact e.elim
  rcases y with ⟨e,_⟩ | y
  · exact e.elim
  have hb : IsBoundary R.contourStubWord.formPerm R.contourStubWord :=
    ⟨R.contourStubWord_nodup, fun _ _ => rfl⟩
  exact semiconj_perm_sameCycle (j := Sum.inr) (fun _ => rfl)
    (hb.sameCycle (R.mem_contourStubWord hc x) (R.mem_contourStubWord hc y))

/-- The empty forest removes no vertex cycles and has no moved darts. -/
theorem singleContour_cost :
    2 * (cycles R.singleTurn - cycles (R.singleTurn * R.singleMate)) =
      (R.singleMate.support.card : ℤ) := by simp

/-- The first positive return word at a direct term agrees with the record. -/
theorem singleContour_onStubs
    (cover : Covers (R.singleTurn * R.singleMate) (.inr : R.Stub ↪ (Empty × Bool) ⊕ R.Stub)) :
    onStubs _ _ cover = R.contourStubWord.formPerm := by
  apply Equiv.ext
  intro s
  exact firstStub_mark _ _ cover (R.contourStubWord.formPerm s)

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementSmall
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

/-- The coefficient on the numbered ports at the single role. -/
def singleCoefficient [Zero R] (U : (B → Fin q) → R) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) : R :=
  padStubs U (fun b => a ((singlePortEquiv direction v).symm b))

/-- The same coefficient with separate arguments for internal and boundary ports,
as required by open contraction. -/
def singleTable [Zero R] (U : (B → Fin q) → R) :
    (singleRole direction).graph.StubTable (singleRole direction).attach (Fin D) R :=
  fun v a s => singleCoefficient direction U v (Sum.elim a s)

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementOrder
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourFrom_head _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.mem_contourPairs _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.singleMate_eq_one _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.occurrenceGraph_vertex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numbered old patch inputs and the stub names in polygon order -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchShape

open UniformDecorations

variable {K : ℕ} (R : PatchShape K)

abbrev LocalPorts (v : R.Vertex) := R.toPiece.graph.Port v ⊕ {s : R.Stub // R.toPiece.attach s = v}

/-- Each numbered old port is either an internal paired port or its named boundary stub. -/
def slotEquiv (v : R.Vertex) : R.LocalPorts v ≃ Fin (R.typeAt v).degree.val := by
  let owner (u : (R.Wire × Bool) ⊕ R.Stub) := u.elim (fun p => R.toPiece.graph.vertex p.1 p.2) R.toPiece.attach
  let f : R.LocalPorts v ≃ {u // owner u = v} := (Equiv.subtypeSum (p:=fun u => owner u = v)).symm
  let g : {u // owner u = v} ≃ {p : R.Dart // p.1 = v} := R.endEquiv.subtypeEquiv (by
    rintro (⟨e,b⟩ | s)
    · cases b <;> rfl
    · rfl)
  exact (f.trans g).trans
    { toFun := fun ⟨⟨u,i⟩,h⟩ => Fin.cast (congrArg (fun j => (R.typeAt j).degree.val) h) i
      invFun := fun i => ⟨⟨v,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨u,i⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }

/-- Read a literal address in the old shared tables from the two parts of a
local state. Repeated occurrences of the same address use the same variable. -/
def oldAddress {w : ℕ} (v : R.Vertex) (x : R.toPiece.graph.Port v → Bits w)
    (y : {s // R.toPiece.attach s = v} → Bits w) : Address w :=
  ⟨R.typeAt v, Sum.elim x y ∘ (R.slotEquiv v).symm⟩

@[simp] theorem slotEquiv_internal_val {v : R.Vertex} (p : R.toPiece.graph.Port v) :
    (R.slotEquiv v (.inl p)).val = (R.read (.inl p.val)).2.val := by rfl

@[simp] theorem slotEquiv_stub_val {v : R.Vertex} (p : {s // R.toPiece.attach s = v}) :
    (R.slotEquiv v (.inr p)).val = p.val.val.2.val := by rfl

/-- Restrict shared old tables to the ports and boundary stubs saved in this record. -/
def oldTable {A : Type*} {w : ℕ} (U : Tables A w) :
    R.toPiece.graph.StubTable R.toPiece.attach (Bits w) A :=
  fun v a s => let j := R.oldAddress v a s; U j.1 j.2

def oldValue {A : Type*} [CommSemiring A] {w : ℕ} (U : Tables A w) (x : R.Stub → Bits w) : A :=
  R.toPiece.graph.openValue R.toPiece.attach (R.oldTable U) x

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementTerm
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

variable {K : ℕ} (R : PatchShape K) (hc : R.InternallyConnected)

def contourSlots {b : ℕ} (h : Fintype.card R.Stub = b+1) : R.Stub ≃ Fin (b+1) :=
  (R.contourStubEquiv hc).symm.trans (finCongr h)

/-- One genuine term selected by patch replacement. The direct term has one
role. The large term carries the actual pruned ordered tensor tree. -/
inductive RecordTerm (w : ℕ) (F : Type) [Field F]
  | direct (small : Fintype.card R.Stub ≤ 3)
  | pruned {b : ℕ} (total : Fintype.card R.Stub = b+1) (large : 3 ≤ b)
      (t : TrivalentTree (MvPolynomial (Address w) F) (fun _ : R.Stub => 2^w) (2^w))
      (labels : t.labels = (List.finRange b).map (fun i => (R.contourSlots hc total).symm i.castSucc))
      (bound : t.Bounded (2^(8*w)))
      (count : t.vertices + 2 = Fintype.card R.Stub)
      (cost : t.FormulaBound (2^(entryExponent K*(w+1))))

variable {R hc} {w : ℕ} {F : Type} [Field F]

/-- Read the direct or tree contraction on a legal tuple of original-width stubs. -/
def RecordTerm.value (u : R.RecordTerm hc w F) (x : R.Stub → Bits w) : MvPolynomial (Address w) F :=
  match u with
  | .direct _ => R.oldValue (fun θ y => MvPolynomial.X ⟨θ,y⟩) x
  | .pruned total _ t _ _ _ _ => t.eval x (x ((R.contourSlots hc total).symm (Fin.last _)))

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementTemplate
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.bounded_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchAt_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_leftRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rightRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_rootRole _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_left _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_right _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.branchRoleEquiv_symm_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.labels_map _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.leftRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rightRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.rootRole_val _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentTree.vertices_map _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.singleMate_eq_one _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numbered replacement templates for the terms of a patch record

Every term has the same old stub type and polarities. The direct term has
one role with the stubs numbered in boundary order. In a pruned term the
old stub names identify its output and input leaves, and the output, left,
and right positions of each branch determine its three port numbers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchShape.RecordTerm

open PlanarPatch UniformDecorations ReplacementTemplate

variable {K w : ℕ} {F : Type} [Field F] {R : PatchShape K} {hc : R.InternallyConnected}

section Pruned

variable {b : ℕ} (total : Fintype.card R.Stub = b+1)
  (large : 3 ≤ b)
  (t : TrivalentTree (MvPolynomial (Address w) F) (fun _ : R.Stub => 2^w) (2^w))
  (labels : t.labels = (List.finRange b).map (fun i => (R.contourSlots hc total).symm i.castSucc))

include labels large in
/-- A large term has at least two input leaves, hence its top is a branch. -/
theorem rootMem : [] ∈ t.branchAddresses := by
  apply t.root_mem_of_two_labels
  rw [labels, List.length_map, List.length_finRange]
  omega

include labels in
/-- Moving the final contour position to the front gives exactly the tree's
output followed by its ordered input labels. -/
theorem stubNames_complete :
    let out := (R.contourSlots hc total).symm (Fin.last b)
    (out :: t.labels).Nodup ∧ ∀ s, s ∈ out :: t.labels := by
  let e := R.contourSlots hc total
  change (e.symm (Fin.last b) :: t.labels).Nodup ∧ ∀ s, s ∈ e.symm (Fin.last b) :: t.labels
  rw [labels]
  constructor
  · apply List.nodup_cons.mpr
    refine ⟨?_, (List.nodup_finRange b).map (e.symm.injective.comp (Fin.castSucc_injective b))⟩
    rintro h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    exact Fin.castSucc_ne_last i (e.symm.injective hi)
  · intro s
    obtain ⟨i,rfl⟩ := e.symm.surjective s
    induction i using Fin.lastCases with
    | last => exact .head _
    | cast i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

/-- Read the tree stub bearing the given old stub name. -/
def stubEquiv : R.Stub ≃ t.Stub :=
  (t.stubNames ((R.contourSlots hc total).symm (Fin.last b))
    (stubNames_complete total t labels).1 (stubNames_complete total t labels).2).symm

@[simp] theorem stubEquiv_symm_output :
    (stubEquiv total t labels).symm none = (R.contourSlots hc total).symm (Fin.last b) := rfl

@[simp] theorem stubEquiv_symm_input (p : t.Leaf) :
    (stubEquiv total t labels).symm (some p) = t.leafName p := rfl

include labels in
/-- The move from last output to first output is a cyclic rotation of the
stub word, hence preserves its successor permutation. -/
theorem formPerm_labels :
    ((R.contourSlots hc total).symm (Fin.last b) :: t.labels).formPerm =
      R.contourStubWord.formPerm := by
  let out := (R.contourSlots hc total).symm (Fin.last b)
  have hw : R.contourStubWord = t.labels ++ [out] := by
    rw [labels, ← List.ofFn_eq_map]
    exact R.contourStubWord_eq_prefix_append_last hc total
  rw [hw]
  simpa [List.rotate_cons_succ] using
    (List.formPerm_rotate_one (out :: t.labels) (stubNames_complete total t labels).1).symm

end Pruned

variable (u : R.RecordTerm hc w F)

/-- The actual internal graph and the attachment of each old stub. -/
def piece : OpenPiece R.Stub :=
  match u with
  | .direct _ => (singleRole (fun s : R.Stub => s.val.side)).piece
  | .pruned total large t labels _ _ _ =>
    { Vertex := t.Role, Edge := t.InternalWire, graph := t.internalGraph,
      attach := t.attach (rootMem total large t labels) ∘ stubEquiv total t labels }

/-- The root role of the replacement tree. -/
def rootRole : u.piece.Vertex :=
  match u with
  | .direct _ => ()
  | .pruned total large t labels _ _ _ => ⟨[],rootMem total large t labels⟩

/-- Rooted internal wiring selected by the term. -/
def tree : RootedTreeData u.piece.graph u.rootRole :=
  match u with
  | .direct _ => (singleRole (fun s : R.Stub => s.val.side)).tree
  | .pruned total large t labels _ _ _ => t.rootedTreeData (rootMem total large t labels)

/-- The catalogue template retains the exact same old stub type and directions
on both branches of patch replacement. -/
def template : ReplacementTemplate.{0,0,0} where
  Role := u.piece.Vertex
  Wire := u.piece.Edge
  Stub := R.Stub
  graph := u.piece.graph
  root := u.rootRole
  tree := u.tree
  attach := u.piece.attach
  direction s := s.val.side

instance instFintypeRoleTemplate : Fintype u.template.Role := u.piece.vertexFintype
instance instFintypeWireTemplate : Fintype u.template.Wire := u.piece.edgeFintype
instance instFintypeStubTemplate : Fintype u.template.Stub := inferInstanceAs (Fintype R.Stub)

@[simp] theorem template_direction (s : R.Stub) : u.template.direction s = s.val.side := rfl

/-- The common degree of the roles of this term. -/
def arity : ℕ :=
  match u with
  | .direct _ => Fintype.card R.Stub
  | .pruned .. => 3

theorem arity_le_three : u.arity ≤ 3 := by
  cases u with
  | direct h => exact h
  | pruned => exact le_rfl

/-- Old contour order at a direct role, and output, left, right at a tree role. -/
def slotEquiv : (v : u.template.Role) → LocalPort u.template v ≃ Fin u.arity :=
  match u with
  | .direct _ => singleNumbering (fun s : R.Stub => s.val.side) (R.contourStubEquiv hc).symm
  | .pruned total large t labels _ _ _ =>
    t.namedSlotEquiv (rootMem total large t labels) (stubEquiv total t labels)

/-- The same numbering with the cardinality convention used to assemble a map. -/
def numbering (v : u.piece.Vertex) :
    LocalPort u.template v ≃ Fin (Fintype.card (LocalPort u.template v)) :=
  (u.slotEquiv v).trans (finCongr ((Fintype.card_congr (u.slotEquiv v)).trans (Fintype.card_fin _)).symm)

/-- The consecutive numbers at a role as slots in the four-position catalogue. -/
def slot (v : u.template.Role) : LocalPort u.template v ↪ Fin 4 :=
  (u.slotEquiv v).toEmbedding.trans (Fin.castLEEmb (u.arity_le_three.trans (by decide)))

/-- A replacement term with `b` stubs has exactly `max 1 (b-2)` vertices. -/
theorem roles_eq : Fintype.card u.template.Role = max 1 (Fintype.card R.Stub - 2) := by
  cases u with
  | direct h => exact single_role_count (fun s : R.Stub => s.val.side) h
  | pruned total large t labels bound count cost =>
    change Fintype.card t.Role = _
    rw [t.card_role]
    omega

theorem roles_le : Fintype.card u.template.Role ≤ max 1 (Fintype.card R.Stub) := by
  rw [u.roles_eq]
  omega

end PortGraph.PatchShape.RecordTerm

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementCoefficient
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Padded local tables on the tree selected by a patch record -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchShape.RecordTerm

open PlanarPatch UniformDecorations ReplacementTemplate

variable {K w : ℕ} {F : Type} [Field F] {R : PatchShape K} {hc : R.InternallyConnected}
  (u : R.RecordTerm hc w F)

/-- The same old address has the same formal variable in every record. -/
abbrev worldTable (F : Type) [Field F] (w : ℕ) : Tables (MvPolynomial (Address w) F) w :=
  fun θ a => MvPolynomial.X ⟨θ,a⟩

/-- Actual ternary coefficients, or the direct patch table, with all indices
in the new common alphabet. Each stub still uses the original width. -/
def localTable : u.piece.graph.StubTable u.piece.attach (Bits (8*w)) (MvPolynomial (Address w) F) :=
  match u with
  | .direct _ => singleTable (fun s : R.Stub => s.val.side) (R.oldValue (worldTable F w))
  | .pruned total large t hl _ _ _ => t.namedTable (rootMem total large t hl)
      (2^(8*w)) (2^w) (stubEquiv total t hl)

end PortGraph.PatchShape.RecordTerm

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementChoiceFamily
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Term choices on isomorphism classes of certified maps -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices.System

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (Term : Checked N K ε → Type u)
  {A B : MapRep N}

def moveChoices (f : A.map.Iso B.map)
    (a : ∀ j, Term (C.checked A j)) (j : C.Occ B) : Term (C.checked B j) :=
  cast (congrArg Term (C.checked_iso f ((C.occEquiv f).symm j)))
    (a ((C.occEquiv f).symm j))

/-- Each occurrence chooses one term from the catalogue for its checked record. -/
def family : DecoratedMaps.Family N where
  Label M := ∀ j, Term (C.checked M j)
  move f :=
    { toFun := C.moveChoices Term f
      invFun := C.moveChoices Term f.symm
      left_inv a := by funext j; simp only [moveChoices, cast_cast]; rfl
      right_inv a := by funext j; simp only [moveChoices, cast_cast]; rfl }
  move_refl A a := by funext j; rfl
  move_trans f g a := by
    funext j
    change C.moveChoices Term (f.trans g) a j = C.moveChoices Term g (C.moveChoices Term f a) j
    simp only [moveChoices, cast_cast]
    rfl

instance instFintypeLabelFamily (M : MapRep N) [∀ R, Fintype (Term R)] : Fintype ((C.family Term).Label M) :=
  inferInstanceAs (Fintype (∀ j, Term (C.checked M j)))

/-- The transported choice is the same term at the corresponding occurrence. -/
theorem family_move_apply (f : A.map.Iso B.map) (a : (C.family Term).Label A) (j : C.Occ A) :
    HEq ((C.family Term).move f a (C.occEquiv f j)) (a j) :=
  cast_heq _ _

/-- The checked record and its chosen term are preserved as a dependent pair. -/
theorem family_move_sigma (f : A.map.Iso B.map) (a : (C.family Term).Label A) (j : C.Occ A) :
    (⟨C.checked B (C.occEquiv f j), (C.family Term).move f a (C.occEquiv f j)⟩ : Σ R, Term R) =
      ⟨C.checked A j, a j⟩ :=
  Sigma.ext (C.checked_iso f j).symm (C.family_move_apply Term f a j)

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementPatchIds
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the canonical old patches after expansion

Labels in a copied old record give all its vertices one patch identifier.
Different records might initially advertise the same identifier. On the
assembled graph, every boundary edge changes identifier. A walk inside a
certified identifier class must therefore stay in one occurrence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} (C : StubPairing S) (P : ∀ j, OpenPiece (S j))
  {I : Type*} (patchId : J → I)
  (crossId : ∀ e, patchId (C.ends (e,false)).1 ≠ patchId (C.ends (e,true)).1)

include crossId in
theorem same_occurrence_on_edge {x y : Vertex P}
    (h : (PlanarPatch.underlying (C.assemble P).tail (C.assemble P).head).Adj x y)
    (hid : patchId x.1 = patchId y.1) : x.1 = y.1 := by
  obtain ⟨_, e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · rcases e with e | ⟨j,d⟩
    · exact (crossId e hid).elim
    · rfl
  · rcases e with e | ⟨j,d⟩
    · exact (crossId e hid.symm).elim
    · rfl

variable [Fintype J]

/-- The certified class containing a given old vertex. -/
def idFiber (report : Vertex P → I) (v : Vertex P) : Finset (Vertex P) :=
  Finset.univ.filter fun w => report w = report v

variable (report : Vertex P → I) (saved : ∀ v, report v = patchId v.1)
  (connected : ∀ v, PlanarPatch.Connected (C.assemble P).tail (C.assemble P).head (idFiber P report v))

include saved crossId connected in
/-- Connectedness of an identifier class and the unequal-identifier check
on exterior edges force two vertices of that class into the same occurrence. -/
theorem same_occurrence_iff (v w : Vertex P) : report v = report w ↔ v.1 = w.1 := by
  constructor
  · intro h
    let B := idFiber P report v
    let G := (PlanarPatch.underlying (C.assemble P).tail (C.assemble P).head).induce (B : Set (Vertex P))
    have mem (x : B) : report x.val = report v := (Finset.mem_filter.mp x.property).2
    have localEq {a b : B} (edge : G.Adj a b) : a.val.1 = b.val.1 := by
      apply same_occurrence_on_edge C P patchId crossId edge
      exact ((saved a.val).symm.trans (mem a)).trans ((mem b).symm.trans (saved b.val))
    let a : B := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let b : B := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩⟩
    have walk : G.Reachable a b := (connected v).preconnected a b
    rw [SimpleGraph.reachable_eq_reflTransGen] at walk
    have same {x y : B} (p : Relation.ReflTransGen G.Adj x y) : x.val.1 = y.val.1 := by
      induction p with
      | refl => rfl
      | tail _ e ih => exact ih.trans (localEq e)
    exact same walk
  · intro h
    rw [saved, saved, h]

include saved crossId connected in
/-- An actual vertex in each old record lets us conclude global injectivity
of the occurrence identifiers. -/
theorem patchId_injective (nonempty : ∀ j, Nonempty (P j).Vertex) : Function.Injective patchId := by
  intro i j h
  let v : Vertex P := ⟨i,(nonempty i).some⟩
  let w : Vertex P := ⟨j,(nonempty j).some⟩
  exact (same_occurrence_iff C P patchId crossId report saved connected v w).mp
    ((saved v).trans (h.trans (saved w).symm))

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementRecordRecovery
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.template_direction _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.singleMate_eq_one _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Re-extraction recovers the literal patch record

After expanding any collection of patch records, sorting by the certified
names in each occurrence returns exactly the saved list. Every numbered
internal pair and every distinguished stub is recovered.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
  (C : StubPairing (fun j => (R j).shape.Stub))

/-- The actual ambient dart of a recorded slot in an expanded occurrence. -/
def ambient (j : J) (p : (R j).shape.Dart) : C.Edge (pieces R) × Bool :=
  (namedDarts R C).symm ⟨⟨j,p.1⟩,p.2⟩

theorem ambient_owner (j : J) (p : (R j).shape.Dart) :
    (graph R C).vertex (ambient R C j p).1 (ambient R C j p).2 = ⟨j,p.1⟩ :=
  (namedDarts_owner R C _).symm.trans (congrArg Sigma.fst ((namedDarts R C).apply_symm_apply _))

theorem ambient_internal (j : J) (e : (R j).shape.Wire) (b : Bool) :
    ambient R C j ((R j).shape.read (.inl (e,b))) = (Sum.inr ⟨j,e⟩,b) := by
  apply (namedDarts R C).symm_apply_eq.mpr
  cases b <;> rfl

theorem ambient_stub (j : J) (s : (R j).shape.Stub) :
    ambient R C j s.val = (Sum.inl (C.ends.symm ⟨j,s⟩).1,(C.ends.symm ⟨j,s⟩).2) := by
  apply (namedDarts R C).symm_apply_eq.mpr
  let f (q : Σ i, (R i).shape.Stub) :
      Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val :=
    ⟨⟨q.1,q.2.val.1⟩,q.2.val.2⟩
  exact congrArg f (C.ends.apply_symm_apply ⟨j,s⟩).symm

theorem ambient_pair (j : J) (p : (R j).shape.Dart) (h : (R j).shape.opposite p ≠ p) :
    ambient R C j ((R j).shape.opposite p) = cross (ambient R C j p) := by
  obtain ⟨(⟨e,(_|_)⟩|s),rfl⟩ := (R j).shape.read_bijective.surjective p
  · exact (ambient_internal R C j e true).trans (congrArg cross (ambient_internal R C j e false)).symm
  · change ambient R C j ((R j).shape.opposite ((R j).shape.opposite e.val)) = _
    rw [(R j).shape.involutive]
    exact (ambient_internal R C j e false).trans (congrArg cross (ambient_internal R C j e true)).symm
  · exact False.elim (h s.property)

theorem ambient_stub_exits (j : J) (p : (R j).shape.Dart) (h : (R j).shape.opposite p = p) :
    ((graph R C).vertex (ambient R C j p).1 (!(ambient R C j p).2)).1 ≠ j := by
  let s : (R j).shape.Stub := ⟨p,h⟩
  have he := congrArg Sigma.fst (C.ends.apply_symm_apply ⟨j,s⟩)
  have hx (e : C.Wire) (b : Bool) : (C.ends (e,!b)).1 ≠ (C.ends (e,b)).1 := by
    cases b with
    | false => exact (C.cross e).symm
    | true => exact C.cross e
  have ha := ambient_stub R C j s
  change ambient R C j p = _ at ha
  rw [ha]
  let q := C.ends.symm ⟨j,s⟩
  change ((C.assemble (pieces R)).vertex (.inl q.1) (!q.2)).1 ≠ j
  rw [StubPairing.vertex_exterior]
  exact fun h' => hx q.1 q.2 (h'.trans he.symm)

variable [Fintype J]

/-- The vertices in one expanded occurrence, as an actual finite subset. -/
def occurrence (j : J) : Finset (vertices R) := Finset.univ.filter (fun v => v.1 = j)

@[simp] theorem mem_occurrence (j : J) (v : vertices R) : v ∈ occurrence R j ↔ v.1 = j := by
  simp [occurrence]

def occurrenceEquiv (j : J) : (R j).shape.Vertex ≃ ↥(occurrence R j) where
  toFun i := ⟨⟨j,i⟩,(mem_occurrence R j _).mpr rfl⟩
  invFun v := (mem_occurrence R j _).mp v.property ▸ v.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,v⟩,h⟩
    obtain rfl : i = j := (mem_occurrence R j _).mp h
    rfl

theorem occurrence_card (j : J) : (occurrence R j).card = (R j).shape.size.val := by
  simpa only [Fintype.card_coe, PatchShape.Vertex, Fintype.card_fin] using
    (Fintype.card_congr (occurrenceEquiv R j)).symm

theorem occurrence_nonempty (j : J) : (occurrence R j).Nonempty := Finset.card_pos.mp
  ((R j).shape.positive.trans_eq (occurrence_card R j).symm)

theorem occurrence_small (j : J) : (occurrence R j).card ≤ K :=
  (occurrence_card R j).trans_le (Nat.le_of_lt_succ (R j).shape.size.isLt)

variable (orient : ∀ (e : C.Wire) (b : Bool), (C.ends (e,b)).2.val.side = b)
  (r : vertices R) (hc : (graph R C).ConnectedFrom r)
  (hr : ∀ v : vertices R, ((R v.1).shape.typeAt v.2).root = decide (v = r))

include orient hr in
/-- The reverse construction followed by canonical extraction recovers each
record, including its full certificate fields, internal edge pairs, and stubs. -/
theorem extract_asMap (name : vertices R ↪ ℕ) (j : J)
    (sorted : StrictMono (fun i : (R j).shape.Vertex => name ⟨j,i⟩)) :
    extract (asMap R C r hc) (labels R) (occurrence R j) name
      (occurrence_nonempty R j) (occurrence_small R j) = R j := by
  apply extract_presented _ _ _ _ _ _ _ (occurrenceEquiv R j) sorted
    (fun i => asMap_typeAt R C orient r hc hr ⟨j,i⟩) (fun _ => rfl)
    (ambient R C j) (ambient_owner R C j)
  · intro p
    refine (asMap_portNumber R C r hc _ _).trans ?_
    exact congrArg (fun q => q.2.val) ((namedDarts R C).apply_symm_apply ⟨⟨j,p.1⟩,p.2⟩)
  · intro p h
    exact fun hin => ambient_stub_exits R C j p h ((mem_occurrence R j _).mp hin)
  · exact ambient_pair R C j

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementRecoverChoices
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.template_direction _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourFrom_head _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.mem_contourPairs _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.singleMate_eq_one _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.component_vertex_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the choices of a certified representative

After the saved records have been expanded, the old verifier gives each
vertex its canonical label. Each copy of a record then indexes exactly one
canonical patch, and the sorted checked record at that patch recovers every
saved field. The chosen replacement term can thus be read on the ordinary
finite representative of the expanded map.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices

open MapLabels

namespace Checked

variable {N K : ℕ} {ε : ℝ} (R : Checked N K ε)

/-- The common identifier in the record, read at its first vertex. -/
def patchId : ℕ := patchName (R.val.label ⟨0, R.val.shape.positive⟩)

theorem patchName_eq (i : R.val.shape.Vertex) : patchName (R.val.label i) = R.patchId :=
  R.property.commonPatch _ _

end Checked

namespace System

universe u
variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {J : Type}
  (R : J → Checked N K ε)

abbrev records (j : J) := (R j).val

/-- Precise occurrence, label and record equalities for the recovered
representative, expressed on the original vertices before relabelling. -/
structure Recovered (H : MapRep N) (fV : PatchRecord.vertices (records R) → Fin H.vertexCount.val) where
  occ : J ≃ C.Occ H
  part : ∀ v, C.part H (fV v) = occ v.1
  checked : ∀ j, C.checked H (occ j) = R j
  label : ∀ v, PatchRecord.labels (records R) v = C.label H (fV v)

namespace Recovered

variable {C R} {H : MapRep N} {fV} (d : C.Recovered R H fV)

include d in
theorem name (v) : vertexName (PatchRecord.labels (records R) v) = C.name H (fV v) :=
  congrArg vertexName (d.label v)

/-- Install the actual saved term at every occurrence of the recovered map. -/
def choices (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) : (C.family Term).Label H :=
  fun k => cast (congrArg Term (by rw [← d.checked, d.occ.apply_symm_apply])) (t (d.occ.symm k))

theorem choices_sigma (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) (j : J) :
    (⟨C.checked H (d.occ j), d.choices Term t (d.occ j)⟩ : Σ Q, Term Q) = ⟨R j,t j⟩ := by
  apply Sigma.ext (d.checked j)
  exact (cast_heq _ _).trans (by rw [d.occ.symm_apply_apply])

end Recovered

variable [Fintype J] (P : StubPairing (fun j => (R j).val.shape.Stub))
  (r : PatchRecord.vertices (records R)) (hc : (PatchRecord.graph (records R) P).ConnectedFrom r)

abbrev oldMap := PatchRecord.asMap (records R) P r hc

variable (orient : ∀ e b, (P.ends (e,b)).2.val.side = b)
  (types : ∀ v, (oldMap R P r hc).typeAt v = (R v.1).val.shape.typeAt v.2)
  (pass : (tests N K ε).Pass (oldMap R P r hc) (PatchRecord.labels (records R)))
  (boundary : ∀ e, (R (P.ends (e,false)).1).patchId ≠ (R (P.ends (e,true)).1).patchId)

set_option maxHeartbeats 1600000 in
include orient types pass boundary in
/-- Re-reading the certified map on any isomorphic representative identifies
all of the decoded occurrences and their checked old records. -/
def recover (H : MapRep N) (f : (oldMap R P r hc).Iso H.map) : C.Recovered R H f.vertex := by
  let z := PatchRecord.labels (records R)
  let M := oldMap R P r hc
  have hz (v) : z v = C.label H (f.vertex v) := C.label_iso_of_pass H f z pass v
  have saved (v : PatchRecord.vertices (records R)) : patchName (z v) = (R v.1).patchId :=
    (R v.1).patchName_eq v.2
  have witness (j : J) : Nonempty (PatchRecord.pieces (records R) j).Vertex :=
    ⟨⟨0, (R j).val.shape.positive⟩⟩
  have checks := C.partition_checks M z pass
  have inj : Function.Injective (fun j => (R j).patchId) :=
    P.patchId_injective (PatchRecord.pieces (records R)) _ boundary _ saved (fun v => by
      have fiber : StubPairing.idFiber (PatchRecord.pieces (records R)) (fun x => patchName (z x)) v =
          RootedMap.patchFiber (fun x => patchName (z x)) v := by
        ext x
        simp [StubPairing.idFiber, RootedMap.patchFiber]
      rw [fiber]
      exact (checks.2.1 v).1) witness
  let chooseOcc (j : J) := C.part H (f.vertex ⟨j,(witness j).some⟩)
  have id_eq (v : PatchRecord.vertices (records R)) :
      (C.part H (f.vertex v)).val = (R v.1).patchId := (congrArg patchName (hz v).symm).trans (saved v)
  have choose_id (j : J) : (chooseOcc j).val = (R j).patchId := id_eq ⟨j,_⟩
  have part (v : PatchRecord.vertices (records R)) : C.part H (f.vertex v) = chooseOcc v.1 :=
    Subtype.ext ((id_eq v).trans (choose_id v.1).symm)
  let occ := Equiv.ofBijective chooseOcc <| by
    constructor
    · intro j k h
      exact inj (((choose_id j).symm.trans (congrArg Subtype.val h)).trans (choose_id k))
    · intro k
      obtain ⟨w,rfl⟩ := C.part_surjective H k
      obtain ⟨v,rfl⟩ := f.vertex.surjective w
      exact ⟨v.1, (part v).symm⟩
  refine ⟨occ,part,?_,hz⟩
  intro j
  apply Subtype.ext
  let nm : PatchRecord.vertices (records R) ↪ ℕ := ⟨fun v => vertexName (z v),checks.1⟩
  have flags (v : PatchRecord.vertices (records R)) :
      ((R v.1).val.shape.typeAt v.2).root = decide (v = r) := congrArg MapType.root (types v).symm
  have orig := PatchRecord.extract_asMap (records R) P orient r hc flags nm j (R j).property.sorted
  have block (v) : v ∈ PatchRecord.occurrence (records R) j ↔ f.vertex v ∈ C.block H (occ j) := by
    rw [PatchRecord.mem_occurrence, C.mem_block, part v]
    exact occ.injective.eq_iff.symm
  have he := PatchRecord.extract_iso f block nm (C.name H) (fun v => congrArg vertexName (hz v))
    z _ hz (PatchRecord.occurrence_nonempty _ j) (PatchRecord.occurrence_small _ j) (C.nonempty H _) (C.bounded H _)
  exact he.symm.trans orig

include orient types pass boundary in
/-- The old verifier supplies the cap and sphericity needed to put the actual
expanded map into the finite class sum. -/
def recoverToRep :
    let M := oldMap R P r hc
    let hm := C.member M _ pass
    C.Recovered R (M.toRep hm.1 hm.2) (M.toRepIso hm.1 hm.2).vertex :=
  C.recover R P r hc orient types pass boundary _ _

end System
end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementCatalogue
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shared template catalogue, root flags and table entries of one round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph

open UniformDecorations ReplacementTemplate

/-- Lists of numbered replacement terms attached to connected, bounded record shapes.
The indexing retains every summand even when its entries coincide with another one. -/
structure ShapeCatalogue (F : Type) [Field F] (K w c : ℕ) where
  length (R : PatchShape K) (hc : R.InternallyConnected) : ℕ
  term (R : PatchShape K) (hc : R.InternallyConnected) :
    Fin (length R hc) → R.RecordTerm hc w F
  length_le (R : PatchShape K) (hc : R.InternallyConnected) : length R hc ≤ 2^(w+c)
  sum_value (R : PatchShape K) (hc : R.InternallyConnected) (x : R.Stub → Bits w) :
    R.oldValue (PatchShape.RecordTerm.worldTable F w) x = ∑ i, (term R hc i).value x

namespace ShapeCatalogue

open ReplacementChoices
variable {F : Type} [Field F] {K w c N : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)

abbrev Index (r : Checked N K ε) := Fin (C.length r.val.shape r.property.connected)
abbrev Tag (N : ℕ) (ε : ℝ) := (r : Checked N K ε) × C.Index r

abbrev selected (j : C.Tag N ε) := C.term j.1.val.shape j.1.property.connected j.2
abbrev templates (j : C.Tag N ε) := (C.selected j).template

def roleSlot (a : RoleLabel (C.templates (N:=N) (ε:=ε))) :=
  (localPortEquiv C.templates a).toEmbedding.trans ((C.selected a.1).slot a.2)

/-- Only the copy of a template's root role can carry the old patch's root flag. -/
def marked (a : RoleLabel (C.templates (N:=N) (ε:=ε))) : Prop :=
  a.2 = (C.templates a.1).root ∧ ∃ v, (a.1.1.val.shape.typeAt v).root = true

/-- The old record predicates have already been checked in the dependent tag type.
External pairs test the original numbered stubs and their complete certificates. -/
def rules (N : ℕ) (ε : ℝ) : LocalRules (I:=ℕ) (C.templates (N:=N) (ε:=ε)) where
  slot := C.roleSlot
  patchId j := j.1.patchId
  oldEdge := PatchRecord.stubTest (fun j : C.Tag N ε => j.1.val) (MapLabels.tests N K ε)
  recordOK _ := True
  marked := C.marked

/-- Read the named ternary or direct table on the ports of one catalogue role. -/
def coefficient (a : RoleLabel (C.templates (N:=N) (ε:=ε))) (x : RolePort C.templates a → Bits (8*w)) :
    MvPolynomial (Address w) F :=
  let e := (localPortEquiv C.templates a).symm
  (C.selected a.1).localTable a.2 (fun p => x (e (.inl p))) (fun s => x (e (.inr s)))

end ShapeCatalogue
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementForwardMap
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rooted numbered map of a forward replacement

Number each assembled port by its position at its template role. The
local-to-global port equivalence preserves both internal darts and named
stubs. Consequently the forward decoration passes exactly the tests used
to read role tables, and its numbers are the numbers used by reconstruction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate.Forward

universe u
variable {O J I : Type u} {T : J → ReplacementTemplate.{u,u,u}}
    [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] [∀ j, Fintype (T j).Stub]
    (tag : O ↪ J) (C : StubPairing (fun i => (T (tag i)).Stub))

/-- The consecutive numbering selected on every catalogue term, before
choosing the occurrences in a map. -/
abbrev PortOrder (T : J → ReplacementTemplate.{u,u,u})
    [∀ j, Fintype (T j).Wire] [∀ j, Fintype (T j).Stub] :=
  ∀ j (v : (T j).Role), LocalPort (T j) v ≃ Fin (Fintype.card (LocalPort (T j) v))

variable (num3 : PortOrder T) (degree : ∀ j v, Fintype.card (LocalPort (T j) v) ≤ 3)

/-- The four-slot lookup generated by the catalogue's consecutive numbers. -/
def slotOfOrders : Numbering T :=
  catalogueNumbering T fun a => (num3 a.1 a.2).toEmbedding.trans
    (Fin.castLEEmb ((degree a.1 a.2).trans (by decide : 3 ≤ 4)))

/-- Use the catalogue port orders in each selected occurrence. -/
def pieceNumbering : StubPairing.PieceNumbering (pieces (T := T) tag) :=
  fun i v => num3 (tag i) v

omit [∀ j, Fintype (T j).Stub] in
/-- Reading an actual port with the decoder's end names gives its internal
dart or named stub in the piece's local port equivalence. -/
theorem localPortEquiv_portRole (i : O) (v : (T (tag i)).Role) (p : (graph tag C).Port ⟨i,v⟩) :
    localPortEquiv T ⟨tag i,v⟩ (portRole tag C ⟨i,v⟩ p) =
      C.portEquiv (pieces (T := T) tag) i v p := by
  let P := pieces (T := T) tag
  let name : (Σ i, StubPairing.PieceDart P i) → End T
    | ⟨i,.inl (e,b)⟩ => .inl (⟨tag i,e⟩,b)
    | ⟨i,.inr s⟩ => .inr ⟨tag i,s⟩
  have hn (q : C.Edge P × Bool) : namedEnd tag C q = name (C.dartEquiv P q) := by
    rcases q with ⟨e | ⟨j,d⟩,b⟩ <;> rfl
  have readLocal (a : LocalPort (T (tag i)) v) :
      name ⟨i,StubPairing.piecePorts P i ⟨v,a⟩⟩ = (tagPort T (tag i) v a).val := by
    cases a <;> rfl
  have he : portRole tag C ⟨i,v⟩ p =
      (localPortEquiv T ⟨tag i,v⟩).symm (C.portEquiv P i v p) := by
    apply Subtype.ext
    exact (hn p.val).trans ((congrArg name (C.dartEquiv_port P i v p)).trans (readLocal _))
  exact (congrArg (localPortEquiv T ⟨tag i,v⟩) he).trans ((localPortEquiv T ⟨tag i,v⟩).apply_symm_apply _)

/-- The catalogue assembly rotation, using the incidence coordinates. -/
abbrev assemblyRotation [Fintype O] :=
  (C.assembleNumbering (pieces (T := T) tag) (pieceNumbering tag num3)).rotation

variable [Fintype O] [dec : DecidableEq (StubPairing.Vertex (pieces (T := T) tag))]
    (root : StubPairing.Vertex (pieces (T := T) tag))
    (reach : C.occurrenceGraph.ConnectedFrom root.1)

/-- The root is the marked role of the old root occurrence. The tree
structure of each catalogue term supplies its internal connectivity. -/
def asMap : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (C.Edge (pieces tag)) where
  graph := graph tag C
  root := root
  num := fun ⟨i,v⟩ => ((C.portEquiv (pieces tag) i v).trans (num3 (tag i) v)).trans
    (finCongr (Fintype.card_congr (C.portEquiv (pieces tag) i v)).symm)
  degree := fun ⟨i,v⟩ => (Fintype.card_congr (C.portEquiv (pieces tag) i v)).le.trans
    ((degree (tag i) v).trans (by decide))
  connected := C.assemble_connected (pieces tag) root.2 reach
    (fun i => ⟨(T (tag i)).root,(T (tag i)).tree.connected⟩)

local notation "M" => asMap tag C num3 degree root reach
local notation "L" => label (T := T) tag
local notation "slots" => slotOfOrders num3 degree

/-- The turn permutation is the one used by the assembly sphericity theorem,
independently of the implementation of vertex equality. -/
theorem asMap_turn : (M).num.turn = (assemblyRotation tag C num3).turn := by
  let fixed : DecidableEq (StubPairing.Vertex (pieces (T := T) tag)) :=
    @Sigma.instDecidableEqSigma O (fun i => (pieces (T := T) tag i).Vertex)
      (fun _ _ => Classical.propDecidable _) (fun _ _ _ => Classical.propDecidable _)
  obtain rfl : dec = fixed := Subsingleton.elim _ _
  rfl

theorem asMap_spherical [DecidableEq (C.Edge (pieces (T := T) tag))] (h : (assemblyRotation tag C num3).picture.GenusZero) :
    (M).Spherical := by
  have he : (M).num.rotation = assemblyRotation tag C num3 := by
    cases hrot : (M).num.rotation with
    | mk a ha =>
      cases hold : assemblyRotation tag C num3 with
      | mk b hb =>
        have ht := asMap_turn tag C num3 degree root reach
        change (M).num.rotation.turn = _ at ht
        rw [hrot,hold] at ht
        cases ht
        rfl
  change (M).num.rotation.picture.GenusZero
  rw [he]
  exact h

theorem asMap_slot_val (v : StubPairing.Vertex (pieces (T := T) tag)) (p : (graph tag C).Port v) :
    ((M).num v p).val = (slots _ (portRole tag C v p)).val := by
  obtain ⟨i,v⟩ := v
  change ((num3 (tag i) v) (C.portEquiv (pieces (T := T) tag) i v p)).val =
    ((num3 (tag i) v) (localPortEquiv T ⟨tag i,v⟩ (portRole tag C ⟨i,v⟩ p))).val
  exact congrArg (fun x : LocalPort (T (tag i)) v => (num3 (tag i) v x).val)
    (localPortEquiv_portRole tag C i v p).symm

theorem actualSlots_asMap : actualSlots (M) = numbering tag C slots := by
  funext v
  apply Function.Embedding.ext
  intro p
  exact Fin.ext (asMap_slot_val tag C num3 degree root reach v p)

/-- Both sides of every wire use the number of the actual named template end. -/
theorem asMap_portNumber (e : C.Edge (pieces (T := T) tag)) (b : Bool) :
    (M).portNumber e b = (endNumber slots (namedEnd tag C (e,b))).val := by
  let p : (graph tag C).Port ((graph tag C).vertex e b) := ⟨(e,b),rfl⟩
  have number {a : RoleLabel T} (u : RolePort T a) : slots a u = endNumber slots u.val := by
    obtain ⟨u,rfl⟩ := u
    rfl
  exact (asMap_slot_val tag C num3 degree root reach _ p).trans
    (congrArg Fin.val (number (portRole tag C _ p)))

/-- The concrete smaller map with its forward assignment of roles passes
the same vertex, root and paired-wire tests used by the uniform tables. -/
theorem asMap_accepts (R : LocalRules (I := I) T) (hslot : R.slot = slots)
    (records : ∀ i, R.recordOK (tag i)) (mark : ∀ v, R.marked (L v) ↔ v = root)
    (orient : ∀ e b, (T (tag (C.ends (e,b)).1)).direction (C.ends (e,b)).2 = b)
    (distinct : Function.Injective (R.patchId ∘ tag))
    (old : ∀ e : C.Wire, R.oldEdge (liftTag tag _ (C.ends (e,false))) (liftTag tag _ (C.ends (e,true)))) :
    R.Accepts (M) L := by
  refine ⟨fun v => records v.1,mark,?_⟩
  have eqNum : actualSlots (M) = numbering tag C R.slot := by rw [hslot,actualSlots_asMap]
  change ∃ hv : ∀ v, VertexTest T (actualSlots (M)) R.slot L v,
    ∀ e, PairTest R.patchId R.oldEdge (readEnd hv e false) (readEnd hv e true)
  rw [eqNum]
  exact ⟨vertexTests tag C R.slot orient,edgeTests tag C R.slot orient R.patchId R.oldEdge distinct old⟩

end PortGraph.ReplacementTemplate.Forward

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementCatalogueSlots
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Agreement of the forward and local port tests on the record catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate

variable {F : Type} [Field F] {K w c N : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)

/-- Consecutive port numbers at each role of the chosen tree term. -/
def portOrder : Forward.PortOrder (C.templates (N:=N) (ε:=ε)) :=
  fun j v => (C.selected j).numbering v

theorem degree (j : C.Tag N ε) (v : (C.templates j).Role) :
    Fintype.card (LocalPort (C.templates j) v) ≤ 3 :=
  ((Fintype.card_congr ((C.selected j).slotEquiv v)).trans (Fintype.card_fin _)).le.trans
    (C.selected j).arity_le_three

/-- The role encoder and the locally checked four-slot lookup use identical
numbers for every incidence, including each end of a parallel edge or loop. -/
theorem rules_slot :
    (C.rules N ε).slot = Forward.slotOfOrders (T:=C.templates) C.portOrder C.degree := by
  funext a
  apply Function.Embedding.ext
  intro p
  apply Fin.ext
  rfl

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementDisk
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The disk certificate of each actual replacement term

The local rotation comes from the template's numbered ports and the forest
uses every internal edge of the selected tree. The first return to named
stubs is precisely the old record's contour in either branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
set_option maxHeartbeats 400000
namespace PortGraph.PatchShape.RecordTerm

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch PlanarSurgery
open PlanarPatch UniformDecorations ReplacementTemplate

variable {K w : ℕ} {F : Type} [Field F] {R : PatchShape K} {hc : R.InternallyConnected}
  (u : R.RecordTerm hc w F)

abbrev Dart := (u.piece.Edge × Bool) ⊕ R.Stub

/-- Rotation at the numbered ports of the actual selected term. -/
def turn : Perm u.Dart := u.piece.slotTurn u.slotEquiv

/-- All internal wires of the replacement tree are retained in its disk. -/
def mate : Perm u.Dart := Equiv.sumCongr PortGraph.cross (Equiv.refl _)

theorem turn_direct (small : Fintype.card R.Stub ≤ 3) :
    (direct (hc := hc) (w := w) (F := F) small).turn = R.singleTurn := R.singleTurn_numbered hc

theorem turn_pruned {b : ℕ} (total : Fintype.card R.Stub = b+1) (large : 3 ≤ b)
    (t : TrivalentTree (MvPolynomial (UniformDecorations.Address w) F) (fun _ : R.Stub => 2^w) (2^w))
    (labels : t.labels = (List.finRange b).map (fun i => (R.contourSlots hc total).symm i.castSucc))
    (bd n c) :
    (pruned total large t labels bd n c).turn =
      t.namedTurn (rootMem total large t labels) (stubEquiv total t labels).symm :=
  t.slotTurn_eq_namedTurn (rootMem total large t labels) (stubEquiv total t labels).symm

/-- Cutting through every internal edge leaves just one boundary cycle. -/
theorem contour_sameCycle (a b : u.Dart) : (u.turn * u.mate).SameCycle a b := by
  cases u with
  | direct small =>
    rw [turn_direct]
    exact R.singleContour_sameCycle hc a b
  | pruned total large t labels bd n c =>
    rw [turn_pruned]
    exact t.sameCycle_namedContour _ _ a b

theorem transportCost {A : Type*} {d₁ d₂ : DecidableEq A} {f₁ f₂ : Fintype A}
    {p q : Perm A}
    (h : 2 * (@cycles A d₁ f₁ p - @cycles A d₁ f₁ (p*q)) = ((@_root_.Equiv.Perm.support A d₁ f₁ q).card : ℤ)) :
    2 * (@cycles A d₂ f₂ p - @cycles A d₂ f₂ (p*q)) = ((@_root_.Equiv.Perm.support A d₂ f₂ q).card : ℤ) := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  obtain rfl : f₁ = f₂ := Subsingleton.elim _ _
  exact h

/-- Euler cost of the full replacement tree, counting both ends of each wire. -/
theorem contour_cost :
    2 * (cycles u.turn - cycles (u.turn * u.mate)) = (u.mate.support.card : ℤ) := by
  cases u with
  | direct small =>
    rw [turn_direct]
    exact transportCost R.singleContour_cost
  | pruned total large t labels bd n c =>
    rw [turn_pruned]
    exact transportCost (t.namedForest_euler (rootMem total large t labels) (stubEquiv total t labels).symm)

/-- Deleting the internal darts from the disk boundary keeps exactly the
canonical cyclic word of the old patch. -/
theorem contour_onStubs (cover : Covers (u.turn * u.mate) (.inr : R.Stub ↪ u.Dart)) :
    onStubs _ _ cover = R.contourStubWord.formPerm := by
  cases u with
  | direct small =>
    revert cover
    rw [turn_direct]
    intro cover
    exact R.singleContour_onStubs cover
  | pruned total large t labels bd n c =>
    revert cover
    rw [turn_pruned]
    intro cover
    exact (t.onStubs_namedContour (rootMem total large t labels) _
      (stubNames_complete total t labels).1 (stubNames_complete total t labels).2).trans
        (formPerm_labels total t labels)

section Family

variable {J : Type} {S : J → PatchShape K} {conn : ∀ j, (S j).InternallyConnected}
  (U : ∀ j, (S j).RecordTerm (conn j) w F)

/-- A mixed family of genuine replacement terms has the assembled disk certificate. -/
def pieceDiskData : StubPairing.PieceDiskData (fun j => (U j).piece) where
  turn j := (U j).turn
  forest j := (U j).mate
  subpair _ _ := Or.inr rfl
  oneBoundary j := (U j).contour_sameCycle
  cost j := transportCost (U j).contour_cost

/-- The certificate's local turn agrees with the actual piece numbering. -/
theorem pieceTurn_eq (j : J) :
    StubPairing.pieceTurn (fun j => (U j).piece) (fun j => (U j).numbering) j =
      (pieceDiskData U).turn j :=
  (StubPairing.pieceTurn_eq_slotTurn (fun i => (U i).piece) (fun i => (U i).numbering) j).trans
    ((U j).piece.slotTurn_finCongr (U j).slotEquiv _)

/-- Returning to a live patch's boundary recovers the old record order. -/
theorem pieceDiskData_stubTurn (live : ∀ j, Nonempty (S j).Stub) (j : J) :
    (pieceDiskData U).stubTurn _ live j = (S j).contourStubWord.formPerm :=
  (U j).contour_onStubs _

end Family
end PortGraph.PatchShape.RecordTerm

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementAcceptedRep
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoices.System.instFintypeLabelFamily _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.template_direction _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.localPortEquiv_symm_apply _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.single_direction _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An accepted replacement on its finite representative -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate.LocalRules
open UniformDecorations
variable {J I B V E : Type} {T : J → ReplacementTemplate.{0,0,0}} (R : LocalRules (I := I) T)
    {s h N : ℕ} (code : RoleLabel T ↪ Bits h) [CommSemiring B]
    (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → B)
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (cap : Fintype.card V ≤ N) (hs : M.Spherical)
    (z : V → RoleLabel T) (hz : R.Accepts M z)

/-- Give the vertices and edges of the accepted replacement consecutive
integer names, carrying its uniquely determined role assignment along. -/
def acceptedRep : (R.acceptedFamily code coefficient N).Rep :=
  let f := M.toRepIso cap hs
  ⟨M.toRep cap hs, z ∘ f.vertex.symm,
    (R.accepts_iso code M coefficient f z _ (fun v => congrArg z (f.vertex.symm_apply_apply v))).mp hz⟩

@[simp] theorem acceptedRep_role (v : V) :
    (R.acceptedRep code coefficient M cap hs z hz).2.val ((M.toRepIso cap hs).vertex v) = z v :=
  congrArg z ((M.toRepIso cap hs).vertex.symm_apply_apply v)

/-- Replacing the finite presentation of an accepted labelled map gives the
same class. -/
theorem acceptedRep_iso {W D : Type} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (H : RootedMap W D) (capH : Fintype.card W ≤ N) (sH : H.Spherical)
    (y : W → RoleLabel T) (hy : R.Accepts H y)
    (f : M.Iso H) (h : ∀ v, y (f.vertex v) = z v) :
    (R.acceptedFamily code coefficient N).IsIso (R.acceptedRep code coefficient M cap hs z hz)
      (R.acceptedRep code coefficient H capH sH y hy) := by
  let fM := M.toRepIso cap hs
  let fH := H.toRepIso capH sH
  let iso := (fM.symm.trans f).trans fH
  refine ⟨iso, Subtype.ext ?_⟩
  funext v
  obtain ⟨v,rfl⟩ := iso.vertex.surjective v
  change (z ∘ fM.vertex.symm) (iso.vertex.symm (iso.vertex v)) = (y ∘ fH.vertex.symm) (iso.vertex v)
  rw [iso.vertex.symm_apply_apply]
  change z (fM.vertex.symm v) = y (fH.vertex.symm (fH.vertex (f.vertex (fM.vertex.symm v))))
  rw [fH.vertex.symm_apply_apply, h]

end PortGraph.ReplacementTemplate.LocalRules

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementReconstruction
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The reconstructed assembly of a passing decorated map

The decoded occurrences, paired stubs, and chosen trees determine an actual
closed graph. Its vertices, edges and their numbered ends agree with the
decorated input. The same pairing can now be used to expand the occurrences
to their recorded old patches.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.ReplacementTemplate

open scoped Classical

variable {V E J I : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
    {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
    {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
    (hv : ∀ v, VertexTest T num slot z v)
    (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

/-- Occurrences carrying equal record identifiers cannot be joined by a cut
wire. Hence the decoded ends form a pairing between distinct occurrences. -/
def decodedPairing [Fintype E] : StubPairing (fun c : Copies (T := T) z ↦ (T c.1).Stub) where
  Wire := OutsideEdge hv
  ends := endsEquiv hv he
  cross e h := (stub_tests hv he e).1 (congrArg (fun c ↦ patchId c.1) h)

variable [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

/-- The prescribed component of an individual replacement occurrence. -/
def treePiece (c : Copies (T := T) z) : OpenPiece (T c.1).Stub where
  Vertex := (T c.1).Role
  Edge := (T c.1).Wire
  graph := (T c.1).graph
  attach := (T c.1).attach

variable [Fintype E]

/-- Reassemble all of the actual edges of the accepted smaller map: cut wires
are kept, and each internal edge is addressed by its occurrence and role. -/
def decodedEdge : E ≃ (decodedPairing hv he).Edge (treePiece (T := T) (z := z)) :=
  (edgePartition hv).symm.trans ((Equiv.refl _).sumCongr (wireEquiv hv he))

theorem decoded_incidence (e : E) (b : Bool) :
    vertexEquiv hv he (H.vertex e b) =
      ((decodedPairing hv he).assemble treePiece).vertex (decodedEdge hv he e) b := by
  obtain ⟨(q | q),rfl⟩ := (edgePartition hv).surjective e
  · have h : decodedEdge hv he (edgePartition hv (.inl q)) = Sum.inl q := by
      exact congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he))
        ((edgePartition hv).symm_apply_apply (.inl q))
    rw [h]
    exact (stub_incidence hv he q b).trans
      ((decodedPairing hv he).vertex_exterior treePiece q b).symm
  · have h : decodedEdge hv he (edgePartition hv (.inr q)) = Sum.inr (wireEquiv hv he q) := by
      exact congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he))
        ((edgePartition hv).symm_apply_apply (.inr q))
    rw [h]
    obtain h := wire_incidence hv he q b
    generalize hq : wireEquiv hv he q = x at *
    obtain ⟨c,d⟩ := x
    exact h.trans ((decodedPairing hv he).vertex_internal treePiece c d b).symm

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
theorem all_external_old_tests (e : (decodedPairing hv he).Wire) :
    oldEdge ⟨((decodedPairing hv he).ends (e,false)).1.1,((decodedPairing hv he).ends (e,false)).2⟩
      ⟨((decodedPairing hv he).ends (e,true)).1.1,((decodedPairing hv he).ends (e,true)).2⟩ :=
  (stub_tests hv he e).2

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementOldRoot
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchRecord.mem_occurrence _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.template_direction _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourFrom_head _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.mem_contourPairs _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.singleMate_eq_one _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedEquiv_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.localPortEquiv_symm_apply _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.singleNumbering_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.single_direction _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closeStubs_vertex_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inl _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.closedCorners_inr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Root and connectivity of the expanded old map

The unique mark on the smaller map identifies a single decoded tree occurrence.
In that copy, the saved old root flags identify one vertex. Connectivity of the
smaller map projects to the decoded occurrence graph and lifts through the
connected old records.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

namespace StubPairing

/-- Change only the local names of the boundary stubs. This allows the decoder
and the old record to present the very same stubs by equivalent finite types. -/
def renameStubs {C : Type} {S D : C → Type} (p : StubPairing S) (stub : ∀ c, S c ≃ D c) :
    StubPairing D where
  Wire := p.Wire
  ends := p.ends.trans (Equiv.sigmaCongrRight stub)
  cross := p.cross

end StubPairing

namespace ReplacementTemplate

variable {V E J I : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
    {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
    {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
    (hv : ∀ v, VertexTest T num slot z v)
    (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

section Connectivity
variable [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

/-- The accepted smaller map connects all decoded occurrences. -/
theorem decoded_occurrences_connected (r : V) (hconn : H.ConnectedFrom r) :
    (decodedPairing hv he).occurrenceGraph.ConnectedFrom (vertexEquiv hv he r).1 := by
  apply (decodedPairing hv he).occurrence_connected (treePiece (T := T) (z := z)) _
    (fun c => ⟨(T c.1).root⟩)
  intro y
  obtain ⟨v,rfl⟩ := (vertexEquiv hv he).surjective y
  apply Relation.ReflTransGen.lift (vertexEquiv hv he) _ _ _ (hconn v)
  rintro a b ⟨e,k,rfl,rfl⟩
  exact ⟨decodedEdge hv he e,k,(decoded_incidence hv he e k).symm,(decoded_incidence hv he e (!k)).symm⟩

end Connectivity

variable {A : Type} {K : ℕ} (record : J → PatchRecord K A)

/-- At every copy of a record containing an old root, precisely its designated
tree role carries the new root flag. A record without an old root marks no role. -/
def recordMark (chosen : ∀ j, (T j).Role) (a : Σ j, (T j).Role) : Prop :=
  (∃ i, ((record a.1).shape.typeAt i).root = true) ∧ a.2 = chosen a.1

abbrev oldRecords (c : Copies (T := T) z) := record c.1

/-- The boundary pairing for expansion, with the original stub names. -/
def recordPairing [Fintype E] (stub : ∀ j, (T j).Stub ≃ (record j).shape.Stub) :
    StubPairing (fun c : Copies (T := T) z => (oldRecords record c).shape.Stub) :=
  (decodedPairing hv he).renameStubs (fun c => stub c.1)

theorem connectedFrom_of_underlying {W D : Type*} (G : PortGraph W D)
    (h : (PlanarPatch.underlying G.tail G.head).Connected) (w : W) : G.ConnectedFrom w := by
  intro u
  have walk := (SimpleGraph.reachable_iff_reflTransGen w u).mp (h.preconnected w u)
  induction walk with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨_, e, ⟨ht,hh⟩ | ⟨hh,ht⟩⟩ := hadj
    · exact ih.tail ⟨e,false,ht,hh⟩
    · exact ih.tail ⟨e,true,ht,hh⟩

variable (chosen : ∀ j, (T j).Role) (r : V)
  (checked : ∀ v, recordMark record chosen (z v) ↔ v = r)

include checked in
theorem marked_iff_at_decoded (x : (c : Copies (T := T) z) × (T c.1).Role) :
    recordMark record chosen ⟨x.1.1,x.2⟩ ↔ x = vertexEquiv hv he r := by
  obtain ⟨v,rfl⟩ := (vertexEquiv hv he).surjective x
  rw [vertexEquiv_role, checked, (vertexEquiv hv he).injective.eq_iff]

variable {L : Type*} {readName : A → ℕ} {id : A → L}
    {vertex : MapType → A → Prop} {edge : Fin 4 → Fin 4 → A → A → Prop}
    (valid : ∀ c : Copies (T := T) z, (record c.1).Valid readName id vertex edge)

include checked valid in
/-- The old root is recovered from the type test of the smaller root and the
at-most-one-root test on each old record. Its occurrence is the occurrence
of the smaller root, a fact used when lifting paths. -/
theorem exists_old_root :
    ∃ old : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
      old.1 = (vertexEquiv hv he r).1 ∧
      ∀ v : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
        ((record v.1.1).shape.typeAt v.2).root = true ↔ v = old := by
  let a := vertexEquiv hv he r
  have mark := (marked_iff_at_decoded hv he record chosen r checked a).mpr rfl
  obtain ⟨i, hi⟩ := mark.1
  refine ⟨⟨a.1,i⟩,rfl,?_⟩
  rintro ⟨c,k⟩
  refine ⟨fun hk => ?_, fun h => ?_⟩
  · have marked : recordMark record chosen ⟨c.1,chosen c.1⟩ := ⟨⟨k,hk⟩,rfl⟩
    have equal := (marked_iff_at_decoded hv he record chosen r checked ⟨c,chosen c.1⟩).mp marked
    obtain rfl : c = a.1 := congrArg Sigma.fst equal
    exact congrArg (Sigma.mk a.1) ((valid a.1).uniqueRoot k i hk hi)
  · exact h.symm ▸ hi

local instance (priority := high) instDecidableEqCopies : DecidableEq (Copies (T := T) z) := Classical.decEq _

variable (stub : ∀ j, (T j).Stub ≃ (record j).shape.Stub)

variable [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

include checked valid in
/-- The decoded old graph has exactly one choice of root consistent with all
of the saved root flags, and all its vertices are connected to that root.
These are the two hypotheses consumed by `PatchRecord.asMap` and its type
and certificate checks. -/
theorem unique_old_root_connected (hconn : H.ConnectedFrom r) :
    ∃! old : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
      ((recordPairing hv he record stub).assemble (fun c => (record c.1).toPiece)).ConnectedFrom old ∧
      ∀ v : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
        ((record v.1.1).shape.typeAt v.2).root = decide (v = old) := by
  obtain ⟨⟨c,i⟩,hc,flag⟩ := exists_old_root hv he record chosen r checked valid
  let C := recordPairing hv he record stub
  change c = (vertexEquiv hv he r).1 at hc
  have hocc : C.occurrenceGraph.ConnectedFrom c := by
    rw [hc]
    exact decoded_occurrences_connected hv he r hconn
  have pieces (c : Copies (T := T) z) : ∃ v, (record c.1).toPiece.graph.ConnectedFrom v :=
    ⟨⟨0,(record c.1).shape.positive⟩,connectedFrom_of_underlying _ (valid c).connected _⟩
  refine ⟨⟨c,i⟩, ⟨C.assemble_connected _ i hocc pieces, fun v => ?_⟩, ?_⟩
  · exact Bool.eq_iff_iff.mpr ((flag v).trans decide_eq_true_iff.symm)
  · intro old hold
    apply (flag old).mp
    simp [hold.2 old]

/-- Replace the tree template stub name by the corresponding old recorded name. -/
def recordedStub (s : Σ j, (T j).Stub) : Σ j, (record j).shape.Stub :=
  ⟨s.1,stub s.1 s.2⟩

include checked in
/-- Expanding an accepted smaller map yields a rooted old map passing the saved
map-label verifier. The hypotheses relating the catalogue stubs to the old
ones are local direction and old edge tests. -/
theorem exists_passing_old_map [Fintype (Copies (T := T) z)]
    (hconn : H.ConnectedFrom r) (tests : MapLabelTests A)
    (oldValid : ∀ c : Copies (T := T) z, (record c.1).Valid readName id tests.vertex tests.edge)
    (directed : ∀ j (s : (T j).Stub), (stub j s).val.side = (T j).direction s)
    (oldCheck : ∀ a b, oldEdge a b →
      PatchRecord.stubTest record tests (recordedStub record stub a) (recordedStub record stub b)) :
    let R := oldRecords (z := z) record
    let C := recordPairing hv he record stub
    ∃ (old : PatchRecord.vertices R) (conn : (PatchRecord.graph R C).ConnectedFrom old),
      tests.Pass (PatchRecord.asMap R C old conn) (PatchRecord.labels R) ∧
        ∀ v, (PatchRecord.asMap R C old conn).typeAt v = (R v.1).shape.typeAt v.2 := by
  let R := oldRecords (z := z) record
  let C := recordPairing hv he record stub
  obtain ⟨old, ⟨conn, hr⟩, _⟩ :=
    unique_old_root_connected hv he record chosen r checked oldValid stub hconn
  have orient (e : C.Wire) (b : Bool) : (C.ends (e,b)).2.val.side = b := by
    let s := endsEquiv hv he (e,b)
    exact (directed s.1.1 s.2).trans (stub_direction hv he e b)
  refine ⟨old,conn,PatchRecord.asMap_pass R C orient old conn hr tests readName id oldValid ?_,
    PatchRecord.asMap_typeAt R C orient old conn hr⟩
  intro e
  exact oldCheck _ _ (all_external_old_tests hv he e)

end ReplacementTemplate
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementDecodedChoices
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the chosen old terms from the smaller map

The local root, port, and edge checks on the decorated replacement recover
a passing old map. Its occurrence coordinates assign each advertised term
to the corresponding canonical patch of the old representative.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open ReplacementChoices MapLabels

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε)
  {I : Type} (R : I → Checked N K ε) [Fintype I]
  (P : StubPairing (fun i => (R i).val.shape.Stub))

local notation "records" => (Subtype.val ∘ R)

/-- Data recovered on the old expansion, in the original occurrence coordinates. -/
structure DecodedChoices where
  root : PatchRecord.vertices records
  connected : (PatchRecord.graph records P).ConnectedFrom root
  types : ∀ v, (PatchRecord.asMap records P root connected).typeAt v = (R v.1).val.shape.typeAt v.2
  pass : (tests N K ε).Pass (PatchRecord.asMap records P root connected) (PatchRecord.labels records)
  recovered :
    let M := PatchRecord.asMap records P root connected
    let hm := C.member M _ pass
    C.Recovered R (M.toRep hm.1 hm.2) (M.toRepIso hm.1 hm.2).vertex

namespace DecodedChoices

variable {C R P} (d : DecodedChoices C R P)

/-- The finite representative of the decoded old map. -/
def toRep : MapRep N :=
  let M := PatchRecord.asMap records P d.root d.connected
  let hm := C.member M _ d.pass
  M.toRep hm.1 hm.2

/-- The old representative with the particular term chosen in each smaller tree. -/
def decorated (Term : Checked N K ε → Type u) (t : ∀ i, Term (R i)) : (C.family Term).Rep :=
  ⟨d.toRep, d.recovered.choices Term t⟩

/-- Reading a term on the representative recovers its advertised catalogue entry. -/
theorem decorated_sigma (Term : Checked N K ε → Type u) (t : ∀ i, Term (R i)) (i : I) :
    (⟨C.checked d.toRep (d.recovered.occ i), (d.decorated Term t).2 (d.recovered.occ i)⟩ :
      Σ Q, Term Q) = ⟨R i,t i⟩ :=
  d.recovered.choices_sigma Term t i

end DecodedChoices

section Decoder

variable {V E J : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
  {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
  (tagRecord : J → Checked N K ε) {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T num slot z v)
  (he : ∀ e, PairTest (fun j => (tagRecord j).patchId) oldEdge (readEnd hv e false) (readEnd hv e true))
  [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] [Fintype (Copies (T := T) z)]
  (chosen : ∀ j, (T j).Role) (r : V)
  (rootCheck : ∀ v, recordMark (fun j => (tagRecord j).val) chosen (z v) ↔ v = r)
  (stub : ∀ j, (T j).Stub ≃ (tagRecord j).val.shape.Stub)
  (directed : ∀ j s, (stub j s).val.side = (T j).direction s)
  (oldCheck : ∀ a b, oldEdge a b → PatchRecord.stubTest (fun j => (tagRecord j).val) (tests N K ε)
    (recordedStub _ stub a) (recordedStub _ stub b))

include rootCheck directed oldCheck in
/-- The accepted smaller map determines an old map and the correspondence
between its canonical records and the advertised records on decoded tree copies. -/
def decodedChoices (conn : H.ConnectedFrom r) :
    DecodedChoices C (fun c : Copies (T := T) z => tagRecord c.1)
      (recordPairing hv he (fun j => (tagRecord j).val) stub) := by
  apply Classical.choice
  let Q := fun c : Copies (T := T) z => tagRecord c.1
  let P := recordPairing hv he (fun j => (tagRecord j).val) stub
  obtain ⟨old,hconn,pass,types⟩ := exists_passing_old_map hv he (fun j => (tagRecord j).val)
    chosen r rootCheck stub conn (tests N K ε) (fun c => (tagRecord c.1).property) directed oldCheck
  have orient (e : P.Wire) (b : Bool) : (P.ends (e,b)).2.val.side = b :=
    (directed _ _).trans (stub_direction hv he e b)
  have boundary (e : P.Wire) : (Q (P.ends (e,false)).1).patchId ≠ (Q (P.ends (e,true)).1).patchId :=
    (stub_tests hv he e).1
  exact ⟨⟨old,hconn,types,pass,C.recoverToRep Q P old hconn orient types pass boundary⟩⟩

end Decoder

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementAssemblyIso
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relabelling occurrences in a paired assembly

Bijections of occurrences, their internal vertices and wires, and the exterior
wires induce a single bijection of the assembled graphs whenever they carry
the stub pairings to one another.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PortGraph.StubPairing

universe u
variable {J L : Type u} {S : J → Type u} {D : L → Type u}
  {C : StubPairing S} {C' : StubPairing D} {P : ∀ j, OpenPiece (S j)} {Q : ∀ j, OpenPiece (D j)}

/-- Incidence-preserving coordinate changes on all constituent sets,
including the actual pairing of named, oriented boundary stubs. -/
structure AssemblyIso (C : StubPairing S) (C' : StubPairing D)
    (P : ∀ j, OpenPiece (S j)) (Q : ∀ j, OpenPiece (D j)) where
  occ : J ≃ L
  vertex : ∀ j, (P j).Vertex ≃ (Q (occ j)).Vertex
  wire : ∀ j, (P j).Edge ≃ (Q (occ j)).Edge
  stub : ∀ j, S j ≃ D (occ j)
  outsideWire : C.Wire ≃ C'.Wire
  incidence : ∀ j e b, vertex j ((P j).graph.vertex e b) = (Q (occ j)).graph.vertex (wire j e) b
  attach : ∀ j s, vertex j ((P j).attach s) = (Q (occ j)).attach (stub j s)
  ends : ∀ e b, (Equiv.sigmaCongr occ stub) (C.ends (e,b)) = C'.ends (outsideWire e,b)

namespace AssemblyIso
variable (f : AssemblyIso C C' P Q)

def vertices : Vertex P ≃ Vertex Q := Equiv.sigmaCongr f.occ f.vertex

def edges : C.Edge P ≃ C'.Edge Q := f.outsideWire.sumCongr (Equiv.sigmaCongr f.occ f.wire)

theorem map_incidence (e : C.Edge P) (b : Bool) :
    f.vertices ((C.assemble P).vertex e b) = (C'.assemble Q).vertex (f.edges e) b := by
  rcases e with e | ⟨j,e⟩
  · change _ = (C'.assemble Q).vertex (.inl (f.outsideWire e)) b
    rw [vertex_exterior, vertex_exterior]
    let land (u : Σ j, D j) : Vertex Q := ⟨u.1,(Q u.1).attach u.2⟩
    exact (congrArg (Sigma.mk (f.occ (C.ends (e,b)).1)) (f.attach _ _)).trans
      (congrArg land (f.ends e b))
  · change _ = (C'.assemble Q).vertex (.inr ⟨f.occ j,f.wire j e⟩) b
    rw [vertex_internal,vertex_internal]
    exact congrArg (Sigma.mk _) (f.incidence j e b)

variable [Fintype J] [Fintype L] [DecidableEq (Vertex P)] [DecidableEq (Vertex Q)]

/-- A relabelling of all the assembly data preserves the rooted map as soon
as the marked root and the port numbers of corresponding ends agree. -/
def rootedIso (M : RootedMap (Vertex P) (C.Edge P)) (H : RootedMap (Vertex Q) (C'.Edge Q))
    (src : M.graph = C.assemble P) (dst : H.graph = C'.assemble Q)
    (root : f.vertices M.root = H.root)
    (number : ∀ e b, M.portNumber e b = H.portNumber (f.edges e) b) : M.Iso H :=
  ⟨f.vertices,f.edges,fun e b => by rw [src,dst]; exact f.map_incidence e b,root,number⟩

end AssemblyIso
end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementExtraction
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

namespace Partition
variable (P : Partition V J K) (M : RootedMap V E) (z : V → A) (name : V ↪ ℕ)
include P

abbrev record (j : J) := extract M z (P.block j) name (P.nonempty j) (P.bounded j)

/-- The occurrence and its sorted vertex number give every original vertex
exactly once. -/
def oldVertex : vertices (P.record M z name) ≃ V :=
  Equiv.ofBijective (fun q => P.vertexAt name q.1 q.2) <| by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      change P.vertexAt name i u = P.vertexAt name j v at h
      obtain rfl : i = j := ((P.owns name i u).symm.trans (congrArg P.part h)).trans (P.owns name j v)
      exact congrArg (Sigma.mk i) ((P.vertexAt name i).injective h)
    · intro v
      obtain ⟨i,hi⟩ := (P.slot_range name (P.part v) v).mpr rfl
      exact ⟨⟨_,i⟩,hi⟩

abbrev oldDart (j : J) (p : (P.record M z name j).shape.Dart) : E × Bool :=
  actual M (P.vertexAt name j) p

theorem owner_dart (j : J) (p : (P.record M z name j).shape.Dart) :
    P.part (M.graph.vertex (P.oldDart M z name j p).1 (P.oldDart M z name j p).2) = j :=
  (congrArg P.part (actual_owner M _ p)).trans (P.owns name j p.1)

theorem isStub (j : J) (p : (P.record M z name j).shape.Dart) :
    (P.record M z name j).shape.opposite p = p ↔
    P.part (M.graph.vertex (P.oldDart M z name j p).1 (!(P.oldDart M z name j p).2)) ≠ j :=
  (extract_stub_iff M z (P.block j) name _ _ p).trans (not_congr (P.mem_block j _))

omit P [Fintype V] [Fintype E] [DecidableEq V] in
theorem cross_of_side (G : PortGraph V E) (p : V → J) (j : J) (q : E × Bool)
    (h : p (G.vertex q.1 (!q.2)) ≠ j) (ho : p (G.vertex q.1 q.2) = j) :
    p (G.tail q.1) ≠ p (G.head q.1) := by
  obtain ⟨e,(_|_)⟩ := q
  · exact fun eq => h (eq.symm.trans ho)
  · exact fun eq => h (eq.trans ho)

/-- Reading the two endpoints of the named cut edges amounts exactly to
listing all fixed ports of all canonical records. -/
def cutDarts : (Σ j, (P.record M z name j).shape.Stub) ≃ M.graph.CrossEdge P.part × Bool :=
  Equiv.ofBijective (fun ⟨j,s⟩ =>
    let q := P.oldDart M z name j s.val
    have h := (P.isStub M z name j s.val).mp s.property
    have ho := P.owner_dart M z name j s.val
    (⟨q.1,by
      exact cross_of_side M.graph P.part j q h ho⟩, q.2)) <| by
    constructor
    · rintro ⟨j,s⟩ ⟨k,t⟩ h
      have hd : P.oldDart M z name j s.val = P.oldDart M z name k t.val :=
        Prod.ext (congrArg (fun d => d.1.val) h) (congrArg (fun d : M.graph.CrossEdge P.part × Bool => d.2) h)
      obtain rfl : j = k := ((P.owner_dart M z name j s.val).symm.trans
        (congrArg (fun q : E × Bool => P.part (M.graph.vertex q.1 q.2)) hd)).trans (P.owner_dart M z name k t.val)
      exact congrArg (Sigma.mk j) (Subtype.ext (actual_injective M _ hd))
    · rintro ⟨e,b⟩
      let j := P.part (M.graph.vertex e.val b)
      obtain ⟨p,hp⟩ := (actual_range M (P.vertexAt name j) (e.val,b)).mpr ((P.slot_range name _ _).mpr rfl)
      have hs : (P.record M z name j).shape.opposite p = p := by
        apply (P.isStub M z name j p).mpr
        change P.part (M.graph.vertex (actual M _ p).1 (!(actual M _ p).2)) ≠ j
        rw [hp]
        cases b
        · exact e.property.symm
        · exact e.property
      exact ⟨⟨j,p,hs⟩,Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (congrArg (fun d : E × Bool => d.2) hp)⟩

theorem cutDarts_read (j : J) (s : (P.record M z name j).shape.Stub) :
    ((P.cutDarts M z name ⟨j,s⟩).1.val,(P.cutDarts M z name ⟨j,s⟩).2) = P.oldDart M z name j s.val := rfl

theorem stubDart (q : M.graph.CrossEdge P.part × Bool) :
    P.oldDart M z name ((P.cutDarts M z name).symm q).1 ((P.cutDarts M z name).symm q).2.val =
      (q.1.val,q.2) :=
  (P.cutDarts_read M z name _ _).symm.trans
    (congrArg (fun d : M.graph.CrossEdge P.part × Bool => (d.1.val,d.2)) ((P.cutDarts M z name).apply_symm_apply q))

/-- Pair the actual old stubs along their original wires. -/
def pairing : StubPairing (fun j => (P.record M z name j).shape.Stub) where
  Wire := M.graph.CrossEdge P.part
  ends := (P.cutDarts M z name).symm
  cross e h := e.property <| by
    have ho (b : Bool) : P.part (M.graph.vertex e.val b) = ((P.cutDarts M z name).symm (e,b)).1 :=
      (congrArg (fun q : E × Bool => P.part (M.graph.vertex q.1 q.2)) (P.stubDart M z name (e,b))).symm.trans
        (P.owner_dart M z name _ _)
    exact ((ho false).trans h).trans (ho true).symm

theorem orient (e : (P.pairing M z name).Wire) (b : Bool) : ((P.pairing M z name).ends (e,b)).2.val.side = b :=
  congrArg Prod.snd (P.stubDart M z name (e,b))

/-- A record wire is exactly one internal old wire. -/
def wireEquiv (j : J) : (P.record M z name j).shape.Wire ≃ M.graph.PatchInternal P.part j :=
  Equiv.ofBijective (fun w =>
    let f := P.vertexAt name j
    let i := (Finset.card_pos.mpr (P.nonempty j))
    let h (b : Bool) := (congrArg P.part (wire_incidence M f z i (P.bounded j) w b)).trans (P.owns name j _)
    ⟨originalEdge M f z i (P.bounded j) w, h false, h true⟩) <| by
    constructor
    · intro u v h
      have hh := congrArg Subtype.val h
      change originalEdge M (P.vertexAt name j) z _ _ u = originalEdge M _ z _ _ v at hh
      apply Subtype.ext
      apply actual_injective M (P.vertexAt name j)
      exact (wire_darts M _ z _ _ u false).trans (by rw [hh]; exact (wire_darts M _ z _ _ v false).symm)
    · rintro ⟨e,ht,hh⟩
      obtain ⟨w,hw,_⟩ := existsUnique_wire M (P.vertexAt name j) z (Finset.card_pos.mpr (P.nonempty j))
        (P.bounded j) e ((P.slot_range name j _).mpr ht) ((P.slot_range name j _).mpr hh)
      exact ⟨w, Subtype.ext hw⟩

/-- After replacing each record's original internal edge names and each
cut wire by its actual old wire, all edges of the original map occur once. -/
def oldEdge : (P.pairing M z name).Edge (pieces (P.record M z name)) ≃ E :=
  ((Equiv.refl _).sumCongr (Equiv.sigmaCongrRight (P.wireEquiv M z name))).trans
    (M.graph.originalEdgeEquiv P.part)

/-- Reading a dart through its old vertex and slot returns its original
wire and side. -/
theorem read_wire (e : (P.pairing M z name).Edge (pieces (P.record M z name))) (b : Bool) :
    let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
    P.oldDart M z name d.1.1 ⟨d.1.2,d.2⟩ = (P.oldEdge M z name e,b) := by
  rcases e with e | ⟨i,u⟩
  · exact P.stubDart M z name (e,b)
  · exact wire_darts M (P.vertexAt name i) z _ _ u b

theorem old_incidence (e : (P.pairing M z name).Edge (pieces (P.record M z name))) (b : Bool) :
    P.oldVertex M z name ((graph (P.record M z name) (P.pairing M z name)).vertex e b) =
      M.graph.vertex (P.oldEdge M z name e) b := by
  let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
  rw [← namedDarts_owner (P.record M z name) (P.pairing M z name) (e,b)]
  exact (actual_owner M (P.vertexAt name d.1.1) ⟨d.1.2,d.2⟩).symm.trans
    (congrArg (fun q : E × Bool => M.graph.vertex q.1 q.2) (P.read_wire M z name e b))

variable [Fintype J]

def root := (P.oldVertex M z name).symm M.root

omit [Fintype J] in
theorem connected : (graph (P.record M z name) (P.pairing M z name)).ConnectedFrom (P.root M z name) := by
  let f := P.oldVertex M z name
  let g := P.oldEdge M z name
  intro v
  rw [← f.symm_apply_apply v]
  apply Relation.ReflTransGen.lift f.symm _ _ _ (M.connected _)
  rintro x y ⟨e,b,rfl,rfl⟩
  have hv (b : Bool) : f.symm (M.graph.vertex e b) =
      (graph (P.record M z name) (P.pairing M z name)).vertex (g.symm e) b := by
    apply f.injective
    rw [f.apply_symm_apply, P.old_incidence]
    exact congrArg (M.graph.vertex · b) (g.apply_symm_apply e).symm
  exact ⟨g.symm e,b,(hv b).symm,(hv (!b)).symm⟩

/-- Gluing all canonical old records recovers the original rooted, oriented,
port-numbered map. -/
def oldIso :
    (asMap (P.record M z name) (P.pairing M z name) (P.root M z name) (P.connected M z name)).Iso M where
  vertex := P.oldVertex M z name
  edge := P.oldEdge M z name
  incidence := P.old_incidence M z name
  root := (P.oldVertex M z name).apply_symm_apply _
  number e b := by
    let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
    have hd := P.read_wire M z name e b
    have hs := actual_slot M (P.vertexAt name d.1.1) ⟨d.1.2,d.2⟩
    rw [asMap_portNumber]
    exact hs.symm.trans (congrArg (fun q : E × Bool => M.portNumber q.1 q.2) hd)

end Partition
end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementPairRecovery
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Re-extraction preserves the exterior wire pairing

For an expansion indexed by its decoded occurrences, each cut end remains
the same sorted old slot, and re-extraction keeps the same two ends of every
exterior wire. This verifies equality of the pairing used by a second forward
replacement, after transporting stubs along the literal record equalities.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord

variable {A J : Type} {K : ℕ} (R : J → PatchRecord K A) [Fintype J]
  (C : StubPairing (fun j => (R j).shape.Stub))

/-- Every expanded occurrence is exactly one recovered old block. -/
def occurrencePartition : Partition (vertices R) J K where
  part := Sigma.fst
  block := occurrence R
  mem_block := mem_occurrence R
  nonempty := occurrence_nonempty R
  bounded := occurrence_small R

variable (r : vertices R) (hc : (graph R C).ConnectedFrom r) (name : vertices R ↪ ℕ)

/-- Renaming a stub by a literal equality of canonical records. -/
def castStub {U T : PatchRecord K A} (h : U = T) : U.shape.Stub ≃ T.shape.Stub :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Stub) h)

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementOldIso
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_input _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.stubEquiv_symm_output _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.template_direction _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourFrom_head _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.mem_contourPairs _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.singleMate_eq_one _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reindexing an assembly of old records

An occurrence bijection carrying the saved records and paired boundary stubs
induces an isomorphism of the expanded numbered maps. The local vertex
coordinates, labels, and numbered ports are preserved.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {A J L : Type} {K : ℕ}

def castVertex {U V : PatchRecord K A} (h : U = V) : U.shape.Vertex ≃ V.shape.Vertex :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Vertex) h)

def castWire {U V : PatchRecord K A} (h : U = V) : U.shape.Wire ≃ V.shape.Wire :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Wire) h)

/-- Reindexing data for occurrences and for the surviving exterior wires. -/
structure Reindexing (R : J → PatchRecord K A) (S : L → PatchRecord K A)
    (P : StubPairing (fun j => (R j).shape.Stub)) (Q : StubPairing (fun i => (S i).shape.Stub)) where
  occ : J ≃ L
  saved : ∀ j, R j = S (occ j)
  wire : P.Wire ≃ Q.Wire
  ends : ∀ e b, Equiv.sigmaCongr occ (fun j => castStub (saved j)) (P.ends (e,b)) = Q.ends (wire e,b)

namespace Reindexing

variable {R : J → PatchRecord K A} {S : L → PatchRecord K A}
  {P : StubPairing (fun j => (R j).shape.Stub)} {Q : StubPairing (fun i => (S i).shape.Stub)}
  (d : Reindexing R S P Q)

theorem cast_incidence {U V : PatchRecord K A} (h : U = V) (e : U.shape.Wire) (b : Bool) :
    castVertex h (U.toPiece.graph.vertex e b) = V.toPiece.graph.vertex (castWire h e) b := by
  subst V
  rfl

theorem cast_attach {U V : PatchRecord K A} (h : U = V) (s : U.shape.Stub) :
    castVertex h (U.toPiece.attach s) = V.toPiece.attach (castStub h s) := by subst V; rfl

/-- The occurrence change of coordinates on all vertices, wires and stubs. -/
def assembly : StubPairing.AssemblyIso P Q (pieces R) (pieces S) where
  occ := d.occ
  vertex j := castVertex (d.saved j)
  wire j := castWire (d.saved j)
  stub j := castStub (d.saved j)
  outsideWire := d.wire
  incidence j := cast_incidence (d.saved j)
  attach j := cast_attach (d.saved j)
  ends := d.ends

theorem vertex_type (v : vertices R) :
    (R v.1).shape.typeAt v.2 = (S (d.assembly.vertices v).1).shape.typeAt (d.assembly.vertices v).2 := by
  have aux {U V : PatchRecord K A} (h : U = V) (i : U.shape.Vertex) :
      U.shape.typeAt i = V.shape.typeAt (castVertex h i) := by subst V; rfl
  exact aux (d.saved v.1) v.2

theorem port_slot (e : P.Edge (pieces R)) (b : Bool) :
    (namedDarts R P (e,b)).2.val = (namedDarts S Q (d.assembly.edges e,b)).2.val := by
  rcases e with e | ⟨j,e⟩
  · have slot {U V : PatchRecord K A} (h : U = V) (s : U.shape.Stub) :
        s.val.2.val = (castStub h s).val.2.val := by subst V; rfl
    let number (t : Σ i, (S i).shape.Stub) := t.2.val.2.val
    exact (slot (d.saved _) (P.ends (e,b)).2).trans (congrArg number (d.ends e b))
  · have slot {U V : PatchRecord K A} (h : U = V) (x : U.shape.Wire) :
        (U.shape.read (.inl (x,b))).2.val = (V.shape.read (.inl (castWire h x,b))).2.val := by subst V; rfl
    exact slot (d.saved j) e

variable [Fintype J] [Fintype L] (r : vertices R) (s : vertices S)
  (conn : (graph R P).ConnectedFrom r) (conn' : (graph S Q).ConnectedFrom s)

/-- Agreement between saved and actual types identifies the two marked roots. -/
theorem root_of_types
    (types : ∀ v, (asMap R P r conn).typeAt v = (R v.1).shape.typeAt v.2)
    (types' : ∀ v, (asMap S Q s conn').typeAt v = (S v.1).shape.typeAt v.2) :
    d.assembly.vertices r = s := by
  have h := congrArg MapType.root (((types r).trans (d.vertex_type r)).trans (types' _).symm)
  change decide (r = r) = decide (d.assembly.vertices r = s) at h
  simpa using h.symm

/-- A change of occurrence names and exterior wire names yields an actual
rooted, oriented, port-number-preserving isomorphism of the old maps. -/
def iso (root : d.assembly.vertices r = s) :
    (asMap R P r conn).Iso (asMap S Q s conn') :=
  d.assembly.rootedIso _ _ rfl rfl root fun e b =>
    ((asMap_portNumber R P r conn e b).trans (d.port_slot e b)).trans
      (asMap_portNumber S Q s conn' _ b).symm

end Reindexing
end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementRecoveredIso
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Comparing the recovered old decorated maps

The patch identifier is a field of the checked record. Thus matching the saved
record also matches its unique occurrence on the recovered representative.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M H : MapRep N}

theorem checked_patchId (j : C.Occ M) : (C.checked M j).patchId = j.val :=
  C.record_patch M j _

theorem checked_injective : Function.Injective (C.checked M) := by
  intro j k h
  apply Subtype.ext
  exact ((C.checked_patchId j).symm.trans (congrArg Checked.patchId h)).trans (C.checked_patchId k)

/-- Equality of the transported record-term pairs at every occurrence suffices
for equality of the entire transported choice assignment. -/
theorem choice_iso_of_sigma (Term : Checked N K ε → Type u) (f : M.map.Iso H.map)
    (a : (C.family Term).Label M) (b : (C.family Term).Label H)
    (same : ∀ j, (⟨C.checked H (C.occEquiv f j), b (C.occEquiv f j)⟩ : Σ Q, Term Q) =
      ⟨C.checked M j, a j⟩) :
    (C.family Term).IsIso ⟨M,a⟩ ⟨H,b⟩ := by
  refine ⟨f,funext fun k => ?_⟩
  obtain ⟨j,rfl⟩ := (C.occEquiv f).surjective k
  exact (Sigma.mk.inj_iff.mp ((C.family_move_sigma Term f a j).trans (same j).symm)).2.eq

namespace Recovered

variable {C} {J : Type} {R : J → Checked N K ε} {fV}
  (d : C.Recovered R M fV) (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j))

/-- The decoded choices agree with a given old summand as soon as the bare
maps are isomorphic and every saved term matches its advertised occurrence. -/
theorem isIso_of_terms (f : M.map.Iso H.map) (a : (C.family Term).Label H)
    (occ : J → C.Occ H)
    (terms : ∀ j, (⟨C.checked H (occ j), a (occ j)⟩ : Σ Q, Term Q) = ⟨R j,t j⟩) :
    (C.family Term).IsIso ⟨M,d.choices Term t⟩ ⟨H,a⟩ := by
  apply C.choice_iso_of_sigma Term f
  intro k
  obtain ⟨j,rfl⟩ := d.occ.surjective k
  have he : C.occEquiv f (d.occ j) = occ j := C.checked_injective
    (((C.checked_iso f _).symm.trans (d.checked j)).trans (congrArg Sigma.fst (terms j)).symm)
  rw [he]
  exact (terms j).trans (d.choices_sigma Term t j).symm

end Recovered
end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementDecoderIso
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transporting the decoder along an isomorphism of passing smaller maps

A role and its port number determine the named end at every dart. Hence an
isomorphism of the smaller decorated maps identifies the exterior edges.
The old verifier makes the saved record on each copy unique. Consequently
the named paired stubs match, and gluing the recovered records gives
isomorphic old maps with the same term choices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open ReplacementChoices
universe u
variable {J V E W D : Type} {T : J → ReplacementTemplate.{0,0,0}}
  {G : PortGraph V E} {G' : PortGraph W D} {num : G.FourPortNumbering} {num' : G'.FourPortNumbering}
  {z : V → RoleLabel T} {z' : W → RoleLabel T}

/-- Coordinate change of the numbered smaller graphs carrying their role labels. -/
structure DecoderIso (num : G.FourPortNumbering) (num' : G'.FourPortNumbering)
    (z : V → RoleLabel T) (z' : W → RoleLabel T) where
  vertex : V ≃ W
  edge : E ≃ D
  incidence : ∀ e b, vertex (G.vertex e b) = G'.vertex (edge e) b
  slot : ∀ e b, num _ ⟨(e,b),rfl⟩ = num' _ ⟨(edge e,b),rfl⟩
  role : ∀ v, z v = z' (vertex v)

namespace DecoderIso

def ofIso [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype D] [DecidableEq W]
    {H : RootedMap V E} {H' : RootedMap W D} (f : H.Iso H') (same : ∀ v, z v = z' (f.vertex v)) :
    DecoderIso (actualSlots H) (actualSlots H') z z' :=
  ⟨f.vertex,f.edge,f.incidence,fun e b => Fin.ext (f.number e b),same⟩

variable (F : DecoderIso num num' z z') {slots : Numbering T}
  (hv : ∀ v, VertexTest T num slots z v) (hv' : ∀ v, VertexTest T num' slots z' v)

theorem namedEnd_ext {a b : End T} (h : owner T a = owner T b)
    (hn : endNumber slots a = endNumber slots b) : a = b := by
  have eqnum {w : RoleLabel T} (p : End T) (hp : owner T p = w) :
      slots w ⟨p,hp⟩ = endNumber slots p := by subst w; rfl
  exact congrArg Subtype.val ((slots _).injective ((eqnum a h).trans hn))

theorem readEnd_eq (e : E) (b : Bool) : readEnd hv e b = readEnd hv' (F.edge e) b := by
  apply namedEnd_ext
    ((owner_readEnd hv e b).trans (((F.role _).trans (congrArg z' (F.incidence e b))).trans
      (owner_readEnd hv' _ b).symm))
  exact (number_readEnd hv e b).trans ((F.slot e b).trans (number_readEnd hv' _ b).symm)

def exterior : OutsideEdge hv ≃ OutsideEdge hv' :=
  F.edge.subtypeEquiv (fun e => by simp only [← F.readEnd_eq hv hv' e false])

/-- Root-role vertices give the occurrence equivalence independently of the
particular proofs that the tests pass. -/
def copies : Copies z ≃ Copies z' :=
  Equiv.sigmaCongrRight fun j => F.vertex.subtypeEquiv (fun v => by rw [F.role v])

variable {N K : ℕ} {ε : ℝ} {C : System N K ε} {R : J → Checked N K ε}
  {old : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (he : ∀ e, PairTest (fun j => (R j).patchId) old (readEnd hv e false) (readEnd hv e true))
  (he' : ∀ e, PairTest (fun j => (R j).patchId) old (readEnd hv' e false) (readEnd hv' e true))
  [Fintype E] [Fintype D] [Fintype (Copies z)] [Fintype (Copies z')]
  (stub : ∀ j, (T j).Stub ≃ (R j).val.shape.Stub)


/-- On a decoded old map, two occurrences cannot advertise the same tag. -/
def copyTag (d : DecodedChoices C (fun c : Copies z' => R c.1) (recordPairing hv' he' (Subtype.val ∘ R) stub)) : Copies z' ↪ J :=
  ⟨Sigma.fst, fun {a b} h => d.recovered.occ.injective (C.checked_injective
    (((d.recovered.checked a).trans (congrArg R h)).trans (d.recovered.checked b).symm))⟩

variable (d' : DecodedChoices C (fun c : Copies z' => R c.1) (recordPairing hv' he' (Subtype.val ∘ R) stub))

/-- The boundary matching of the two actual old expansions is carried to the
same paired recorded stubs by the bijection of exterior edges. -/
def reindex : PatchRecord.Reindexing (fun c : Copies z => (R c.1).val)
    (fun c : Copies z' => (R c.1).val) (recordPairing hv he (Subtype.val ∘ R) stub) (recordPairing hv' he' (Subtype.val ∘ R) stub) where
  occ := F.copies
  saved _ := rfl
  wire := F.exterior hv hv'
  ends e b := by
    let tag := copyTag hv' he' stub d'
    apply (Forward.liftTag tag (fun j => (R j).val.shape.Stub)).injective
    let fam (s : Σ j, (T j).Stub) : Σ j, (R j).val.shape.Stub := ⟨s.1,stub s.1 s.2⟩
    have h := (readEnd_stub hv he e b).symm.trans ((F.readEnd_eq hv hv' e.val b).trans
      (readEnd_stub hv' he' (F.exterior hv hv' e) b))
    exact congrArg fam (Sum.inr.inj h)

variable (d : DecodedChoices C (fun c : Copies z => R c.1) (recordPairing hv he (Subtype.val ∘ R) stub))

local instance (priority := high) instDecidableEqCopies {X : Type} {y : X → RoleLabel T} : DecidableEq (Copies y) := Classical.decEq _

def oldIso : d.toRep.map.Iso d'.toRep.map :=
  let q := F.reindex hv hv' he he' stub d'
  let m := PatchRecord.asMap _ _ d.root d.connected
  let m' := PatchRecord.asMap _ _ d'.root d'.connected
  let mem := C.member m _ d.pass
  let mem' := C.member m' _ d'.pass
  ((m.toRepIso mem.1 mem.2).symm.trans (q.iso _ _ _ _ (q.root_of_types _ _ _ _ d.types d'.types))).trans
    (m'.toRepIso mem'.1 mem'.2)

include F in
/-- The reverse construction respects isomorphism of smaller decorated maps,
including changes of presentation to finite integer names. -/
theorem decorated_iso (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) :
    (C.family Term).IsIso (d.decorated Term (fun c => t c.1)) (d'.decorated Term (fun c => t c.1)) :=
  d.recovered.isIso_of_terms Term _ (F.oldIso hv hv' he he' stub d' d) _
    (fun c => d'.recovered.occ (F.copies c)) (fun c => d'.decorated_sigma Term (fun k => t k.1) (F.copies c))

end DecoderIso
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementReverse
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The reverse map for the checked replacement catalogue

Every passing assignment of catalogue roles gives a certified old
representative and its term indices. This operation descends to isomorphism
classes of the smaller rooted maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (sys : System N K ε)

section Map
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
  (z : V → RoleLabel (C.templates (N:=N) (ε:=ε))) (ok : (C.rules N ε).Accepts M z)

/-- The decoded expansion for an actual passing smaller map, including its
old root, old verifier, and saved records in canonical order. -/
def decode :
    DecodedChoices sys (fun d : Copies z => d.1.1)
      (recordPairing ok.2.2.choose ok.2.2.choose_spec (fun j => j.1.val) (fun _ => Equiv.refl _)) := by
  apply decodedChoices sys (fun j : C.Tag N ε => j.1) ok.2.2.choose ok.2.2.choose_spec
    (fun j => (C.templates j).root) M.root _ (fun _ => Equiv.refl _) (fun _ _ => rfl)
    (fun _ _ h => h) M.connected
  intro v
  exact and_comm.trans (ok.2.1 v)

end Map

/-- Decode a representative in the smaller role-decorated family into an old
summand with a term position attached to each canonical occurrence. -/
def reverse {h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h) {S : ℕ}
    (q : ((C.rules N ε).acceptedFamily code C.coefficient S).Rep) :
    (sys.family C.Index).Rep :=
  (C.decode sys q.1.map q.2.val q.2.property).decorated C.Index (fun d => d.1.2)

section Naturality
variable {V E W D : Type} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W] {M : RootedMap V E} {H : RootedMap W D}
  {z : V → RoleLabel (C.templates (N:=N) (ε:=ε))} {z' : W → RoleLabel C.templates}

/-- Relabelling a passing smaller map preserves the old decorated summand
that the catalogue decodes. -/
theorem decode_iso (f : M.Iso H) (same : ∀ v, z v = z' (f.vertex v))
    (ok : (C.rules N ε).Accepts M z) (ok' : (C.rules N ε).Accepts H z') :
    (sys.family C.Index).IsIso ((C.decode sys M z ok).decorated C.Index (fun d => d.1.2))
      ((C.decode sys H z' ok').decorated C.Index (fun d => d.1.2)) :=
  (DecoderIso.ofIso f same).decorated_iso ok.2.2.choose ok'.2.2.choose ok.2.2.choose_spec ok'.2.2.choose_spec
    (fun _ => Equiv.refl _) (C.decode sys H z' ok') (C.decode sys M z ok) C.Index Sigma.snd

/-- Passing to consecutive integer names before decoding gives the same
decorated old summand. -/
theorem reverse_acceptedRep [DecidableEq E] {S h : ℕ}
    (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    (cap : Fintype.card V ≤ S) (hs : M.Spherical) (ok : (C.rules N ε).Accepts M z) :
    (sys.family C.Index).IsIso
      (C.reverse sys code ((C.rules N ε).acceptedRep code C.coefficient M cap hs z ok))
      ((C.decode sys M z ok).decorated C.Index (fun d => d.1.2)) := by
  let q := (C.rules N ε).acceptedRep code C.coefficient M cap hs z ok
  apply DecoratedMaps.Family.IsIso.symm (sys.family C.Index)
  exact C.decode_iso sys (M.toRepIso cap hs)
    (fun v => ((C.rules N ε).acceptedRep_role code C.coefficient M cap hs z ok v).symm) ok q.2.property

end Naturality

theorem reverse_respects {h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    {S : ℕ} (p q : ((C.rules N ε).acceptedFamily code C.coefficient S).Rep)
    (pq : ((C.rules N ε).acceptedFamily code C.coefficient S).IsIso p q) :
    (sys.family C.Index).IsIso (C.reverse sys code p) (C.reverse sys code q) := by
  obtain ⟨f,hf⟩ := pq
  apply C.decode_iso sys f _ p.2.property q.2.property
  intro v
  have h := congrFun (congrArg Subtype.val hf) (f.vertex v)
  change (p.2.val ∘ f.vertex.symm) (f.vertex v) = q.2.val (f.vertex v) at h
  simpa using h

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementChoicePartition
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pairing the canonical record occurrences of an old map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open scoped BigOperators Classical
open UniformDecorations PatchRecord

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

/-- The partition used by the old certificate, with the occurrences indexed
by their reported integer identifiers. -/
def partition : Partition (Fin M.vertexCount.val) (C.Occ M) K :=
  ⟨C.part M, C.block M, C.mem_block M, C.nonempty M, C.bounded M⟩

/-- Pair the checked records along the original cut edges of the old map. -/
abbrev pairing : StubPairing (fun j => (C.record M j).shape.Stub) :=
  (C.partition M).pairing M.map (C.label M) (C.name M)

variable {w : ℕ} {B : Type} [CommSemiring B]
    (Term : Checked N K ε → Type) (val : (R : Checked N K ε) → Term R → (R.val.shape.Stub → Bits w) → B)

/-- The selected open tensors, still contracted over the old-width exterior
variables. Different list indices contribute separately. -/
def choiceValue (choice : (C.family Term).Label M) : B :=
  ∑ x : (C.pairing M).Wire → Bits w, ∏ j,
    val (C.checked M j) (choice j) (fun s => x (((C.pairing M).ends.symm ⟨j,s⟩).1))

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementChoiceTag
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Forward occurrence tags and their boundary pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph

namespace ReplacementChoices.System

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (Term : Checked N K ε → Type)
  {H : MapRep N} (t : (C.family Term).Label H)

/-- A concrete forward tag is the checked record and its chosen term index.
The identifier in every full old label distinguishes occurrences. -/
def choiceTag : C.Occ H ↪ Σ R, Term R where
  toFun j := ⟨C.checked H j,t j⟩
  inj' := by
    intro i j h
    apply Subtype.ext
    exact ((C.record_patch H i _).symm.trans (congrArg (fun a : Σ Q, Term Q => a.1.patchId) h)).trans
      (C.record_patch H j _)

variable (T : (Σ R, Term R) → ReplacementTemplate.{0,0,0})
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub)

/-- The concrete old pairing on the template stubs. Only the per-template
stub equivalence is applied; the wire set and its direction remain literal. -/
def choicePairing : StubPairing (fun j => (T (C.choiceTag Term t j)).Stub) :=
  (C.pairing H).renameStubs (fun j => (stub (C.choiceTag Term t j)).symm)

end ReplacementChoices.System

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementLeftRoundTrip
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding a forward replacement recovers the chosen old summand

The forward occurrence and exterior-wire bijections identify the re-expanded
old record assembly with the one extracted from the original map. Each
recovered record carries the same term index as its original occurrence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices.System

open ReplacementTemplate

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M : MapRep N}
  (Term : Checked N K ε → Type) (choice : (C.family Term).Label M)
  (T : (Σ R, Term R) → ReplacementTemplate.{0,0,0})
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub) (slot : ReplacementTemplate.Numbering T)

local notation "tag" => C.choiceTag Term choice
local notation "newPair" => C.choicePairing Term choice T stub
local notation "roles" => Forward.label (T := T) tag
local notation "copies" => Copies (T := T) roles

variable (orient : ∀ (e : (C.choicePairing Term choice T stub).Wire) (b : Bool),
  (T (C.choiceTag Term choice ((C.choicePairing Term choice T stub).ends (e,b)).1)).direction ((C.choicePairing Term choice T stub).ends (e,b)).2 = b)
  (old : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop)
  (old_pass : ∀ e : (C.choicePairing Term choice T stub).Wire,
    old (Forward.liftTag (C.choiceTag Term choice) _ ((C.choicePairing Term choice T stub).ends (e,false))) (Forward.liftTag (C.choiceTag Term choice) _ ((C.choicePairing Term choice T stub).ends (e,true))))

theorem distinct_choiceTag :
    Function.Injective ((fun j : Σ R, Term R => j.1.patchId) ∘ tag) := by
  intro j k h
  exact Subtype.ext (((C.checked_patchId j).symm.trans h).trans (C.checked_patchId k))

local notation "validV" => Forward.vertexTests tag newPair slot orient
local notation "validE" => Forward.edgeTests tag newPair slot orient (Checked.patchId ∘ Sigma.fst) old
  (distinct_choiceTag C Term choice) old_pass
abbrev forwardDecodedPair := recordPairing validV validE (fun j => Subtype.val (Sigma.fst j)) stub

local notation "decodedPair" => forwardDecodedPair C Term choice T stub slot orient old old_pass

/-- The actual boundary pairing of the old expansion agrees with that of the
original certified map, including the two conversions through the template stubs. -/
def forwardOldReindex :
    PatchRecord.Reindexing (C.record M) (fun c : copies => c.1.1.val) (C.pairing M) decodedPair where
  occ := Forward.occurrences tag
  saved _ := rfl
  wire := Forward.exterior tag newPair slot orient
  ends e b := by
    let convertEnds := Equiv.sigmaCongrRight (fun c : copies => stub c.1)
    have h := Forward.ends_roundTrip tag newPair slot orient (Checked.patchId ∘ Sigma.fst) old
      (distinct_choiceTag C Term choice) old_pass e b
    refine Eq.trans ?_ (congrArg convertEnds h).symm
    let s := (C.pairing M).ends (e,b)
    change (⟨Forward.occurrences tag s.1,s.2⟩ : Σ c : copies, c.1.1.val.shape.Stub) =
      ⟨Forward.occurrences tag s.1,stub (tag s.1) ((stub (tag s.1)).symm s.2)⟩
    exact congrArg (Sigma.mk (Forward.occurrences (T := T) tag s.1)) ((stub (tag s.1)).apply_symm_apply s.2).symm

variable [Fintype (Copies (T := T) (Forward.label (T := T) (C.choiceTag Term choice)))]

/-- Decoding the forward role assignment gives the original decorated old
map up to rooted numbered isomorphism, with the same term at every occurrence. -/
theorem forward_left_roundTrip
    (d : DecodedChoices C (fun c : copies => c.1.1) decodedPair) :
    (C.family Term).IsIso (d.decorated Term (fun c => c.1.2)) ⟨M,choice⟩ := by
  let : DecidableEq (C.Occ M) := Classical.decEq _
  let : DecidableEq copies := Classical.decEq _
  let a := C.forwardOldReindex Term choice T stub slot orient old old_pass
  let p := C.partition M
  let glue := p.oldIso M.map (C.label M) (C.name M)
  let r := p.root M.map (C.label M) (C.name M)
  let conn := p.connected M.map (C.label M) (C.name M)
  have types (v : PatchRecord.vertices (C.record M)) :
      (PatchRecord.asMap (C.record M) (C.pairing M) r conn).typeAt v = (C.record M v.1).shape.typeAt v.2 :=
    UniformDecorations.typeAt_iso glue v
  let root := a.root_of_types r d.root conn d.connected types d.types
  let assembled := a.iso r d.root conn d.connected root
  let expMap := PatchRecord.asMap (fun c : copies => c.1.1.val) decodedPair d.root d.connected
  let hm := C.member expMap _ d.pass
  let f := ((expMap.toRepIso hm.1 hm.2).symm.trans assembled.symm).trans glue
  apply d.recovered.isIso_of_terms Term (fun c => c.1.2) f choice
    (Forward.occurrences (T := T) tag).symm
  intro c
  obtain ⟨j,rfl⟩ := (Forward.occurrences (T := T) tag).surjective c
  rfl

include orient old_pass in
/-- The same round trip for any presentation of the forward slot numbering
and any witnesses of its local checks. -/
theorem forward_left_roundTrip_of_slots
    (num : (Forward.graph tag newPair).FourPortNumbering)
    (hnum : num = Forward.numbering tag newPair slot)
    (hv : ∀ v, VertexTest T num slot roles v)
    (he : ∀ e, PairTest (Checked.patchId ∘ Sigma.fst) old (readEnd hv e false) (readEnd hv e true))
    (d : DecodedChoices C (fun c : copies => c.1.1)
      (recordPairing hv he (fun j => Subtype.val (Sigma.fst j)) stub)) :
    (C.family Term).IsIso (d.decorated Term (fun c => c.1.2)) ⟨M,choice⟩ := by
  subst num
  exact C.forward_left_roundTrip Term choice T stub slot orient old old_pass d

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementSpherical
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The spherical map obtained from a choice of actual replacement terms

The common interpatch wires retain both of their ends. Direct patches and
pruned triangulation trees use their prescribed local numbering. The chosen role
in the occurrence of the old root witnesses connectivity of the replacement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

open Equiv
open StubPairing

variable {J F A : Type} [Field F] [Fintype J] {K w : ℕ} (R : J → PatchRecord K A)
    (conn : ∀ i, (R i).shape.InternallyConnected) (C : StubPairing fun i => (R i).shape.Stub)
    (U : ∀ i, (R i).shape.RecordTerm (conn i) w F)
    (r : vertices R) (hr : (graph R C).ConnectedFrom r)

omit [Fintype J] in
theorem piece_inhabited (i : J) : Nonempty ((pieces R i).Vertex) :=
  ⟨⟨0,(R i).shape.positive⟩⟩

/-- Every choice of the direct or pruned term in each old record produces
a spherical map with its actual assembled numbering. -/
theorem replacement_spherical (hs : (asMap R C r hr).Spherical) :
    (C.assembleNumbering (fun i => (U i).piece)
      (fun i => (U i).numbering)).rotation.picture.GenusZero := by
  let P := pieces R
  let Q := fun i => (U i).piece
  let num := C.assembleNumbering Q (fun i => (U i).numbering)
  let s : Vertex Q := ⟨r.1,(U r.1).rootRole⟩
  have hocc := C.occurrence_connected (pieces R) hr (piece_inhabited R)
  have hconn : (C.assemble Q).ConnectedFrom s :=
    C.assemble_connected Q ((U r.1).rootRole) hocc (fun i => ⟨(U i).rootRole, (U i).tree.connected⟩)
  let B := PatchShape.RecordTerm.pieceDiskData U
  have ht (x : C.Edge Q × Bool) : C.dartEquiv Q (num.turn x) =
      Equiv.sigmaCongrRight B.turn (C.dartEquiv Q x) := by
    have hlocal : pieceTurn Q (fun i => (U i).numbering) = B.turn :=
      funext (PatchShape.RecordTerm.pieceTurn_eq U)
    exact (C.dartEquiv_assemble_turn Q (fun i => (U i).numbering) x).trans
      (congrArg (fun t : ∀ i, Equiv.Perm (PieceDart Q i) => Equiv.sigmaCongrRight t (C.dartEquiv Q x)) hlocal)
  apply C.spherical_replacement P Q (asMap R C r hr).num num (diskData R conn) B
    (diskData_asMap_turn R conn C r hr) ht r s hr hconn (piece_inhabited R) rfl _ hs
  intro live i
  exact (diskData_stubTurn R conn live i).trans
    (PatchShape.RecordTerm.pieceDiskData_stubTurn U live i).symm

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementRoundForward
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Forward map for a catalogue choice on a certified representative

Choose one entry of the bounded tree catalogue at every canonical patch.
The two ends of each exterior wire retain the original vertex labels, slots,
and polarities. The occurrence of the old root marks its tree root role.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (M : MapRep N)
    (t : (S.family C.Index).Label M)

abbrev forwardTag := S.choiceTag C.Index t

abbrev forwardPairing := S.choicePairing C.Index t C.templates (fun _ => Equiv.refl _)

abbrev forwardPieces := Forward.pieces (T := C.templates) (C.forwardTag S M t)

abbrev forwardLabel := Forward.label (T := C.templates) (C.forwardTag S M t)

/-- The tree root of the unique occurrence containing the old marked vertex. -/
def forwardRoot : StubPairing.Vertex (C.forwardPieces S M t) :=
  ⟨S.part M M.map.root,(C.templates (C.forwardTag S M t (S.part M M.map.root))).root⟩

local notation "pair" => C.forwardPairing S M t
local notation "tag" => C.forwardTag S M t

/-- The end of a retained cut wire lands in the occurrence of its old vertex. -/
theorem forward_end_occ (e : (pair).Wire) (b : Bool) :
    ((pair).ends (e,b)).1 = S.part M (M.map.graph.vertex e.val b) := by
  let P := S.partition M
  have hd := P.stubDart M.map (S.label M) (S.name M) (e,b)
  let d := (P.cutDarts M.map (S.label M) (S.name M)).symm (e,b)
  exact (P.owner_dart M.map (S.label M) (S.name M) d.1 d.2.val).symm.trans
    (congrArg (fun q : Fin M.edgeCount.val × Bool => S.part M (M.map.graph.vertex q.1 q.2)) hd)

theorem forward_reach : (pair).occurrenceGraph.ConnectedFrom (C.forwardRoot S M t).1 := by
  have eqGraph : (pair).occurrenceGraph = (M.map.graph.boundaryPairing (S.part M)).occurrenceGraph := by
    apply congrArg₂ PortGraph.mk
    · exact funext (fun e => C.forward_end_occ S M t e false)
    · exact funext (fun e => C.forward_end_occ S M t e true)
  rw [eqGraph]
  exact M.map.graph.boundaryPairing_connected (S.part M) (S.part_surjective M) M.map.connected

/-- The numbered replacement of a single old map and a complete choice of
tree-list indices, using the original cut wires and marked occurrence. -/
def forwardMap :=
  Forward.asMap tag pair C.portOrder C.degree (C.forwardRoot S M t) (C.forward_reach S M t)

theorem forward_portNumber (e : (pair).Edge (C.forwardPieces S M t)) (b : Bool) :
    (C.forwardMap S M t).portNumber e b = (endNumber (C.rules N ε).slot (Forward.namedEnd tag pair (e,b))).val := by
  rw [C.rules_slot]
  exact Forward.asMap_portNumber tag pair C.portOrder C.degree _ _ e b

theorem record_root_iff (i : S.Occ M) :
    (∃ v, ((S.record M i).shape.typeAt v).root = true) ↔ i = S.part M M.map.root := by
  have eqSlot : (∃ v, ((S.record M i).shape.typeAt v).root = true) ↔
      ∃ v, PatchRecord.slots (S.block M i) (S.name M) v = M.map.root := by
    apply exists_congr
    intro v
    exact decide_eq_true_iff
  rw [eqSlot,PatchRecord.mem_slots_iff,S.mem_block]
  exact eq_comm

theorem forward_marked (v : StubPairing.Vertex (C.forwardPieces S M t)) :
    (C.rules N ε).marked (C.forwardLabel S M t v) ↔ v = (C.forwardMap S M t).root := by
  obtain ⟨i,v⟩ := v
  change (v = _ ∧ ∃ k, ((S.record M i).shape.typeAt k).root = true) ↔
    (⟨i,v⟩ : StubPairing.Vertex (C.forwardPieces S M t)) = C.forwardRoot S M t
  rw [record_root_iff]
  constructor
  · rintro ⟨hv,rfl⟩
    exact congrArg (Sigma.mk _) hv
  · intro he
    obtain rfl : i = S.part M M.map.root := congrArg Sigma.fst he
    exact ⟨(Sigma.mk.inj_iff.mp he).2.eq,rfl⟩

theorem forward_orient (e : (pair).Wire) (b : Bool) :
    (C.templates (tag ((pair).ends (e,b)).1)).direction ((pair).ends (e,b)).2 = b :=
  (S.partition M).orient M.map (S.label M) (S.name M) e b

theorem forward_identifiers : Function.Injective ((C.rules N ε).patchId ∘ tag) := by
  intro i j h
  apply Subtype.ext
  exact ((S.record_patch M i _).symm.trans h).trans (S.record_patch M j _)

/-- The labels and port numbers on a retained wire are precisely the two
old certificate values and the old slot at each of its endpoints. -/
theorem forward_oldEdge (e : (pair).Wire) :
    (C.rules N ε).oldEdge (Forward.liftTag tag _ ((pair).ends (e,false)))
      (Forward.liftTag tag _ ((pair).ends (e,true))) := by
  let P := S.partition M
  let j (b : Bool) := ((pair).ends (e,b)).1
  let d (b : Bool) := ((pair).ends (e,b)).2.val
  have hd (b : Bool) : P.oldDart M.map (S.label M) (S.name M) (j b) (d b) = (e.val,b) :=
    P.stubDart M.map (S.label M) (S.name M) _
  have owner (b : Bool) : P.vertexAt (S.name M) (j b) (d b).1 = M.map.graph.vertex e.val b :=
    (PatchRecord.actual_owner M.map _ (d b)).symm.trans
      (congrArg (fun q => M.map.graph.vertex q.1 q.2) (hd b))
  have number (b : Bool) : (d b).2.val = (M.map.slots _ ⟨(e.val,b),rfl⟩).val :=
    (PatchRecord.actual_slot M.map _ (d b)).symm.trans
      (congrArg (fun q => (M.map.slots _ ⟨q,rfl⟩).val) (hd b))
  change (MapLabels.tests N K ε).edge ((d false).2.castLE _) ((d true).2.castLE _)
    (S.label M (P.vertexAt (S.name M) (j false) (d false).1))
    (S.label M (P.vertexAt (S.name M) (j true) (d true).1))
  convert (S.pass M).2 e.val using 1
  · exact Fin.ext (number false)
  · exact Fin.ext (number true)
  · exact congrArg (S.label M) (owner false)
  · exact congrArg (S.label M) (owner true)

set_option maxHeartbeats 1200000 in
/-- Every forward choice passes the catalogue's actual small-map decoder. -/
theorem forward_accepts : (C.rules N ε).Accepts (C.forwardMap S M t) (C.forwardLabel S M t) :=
  Forward.asMap_accepts tag pair C.portOrder C.degree _ _ _ C.rules_slot
    (fun _ => trivial) (C.forward_marked S M t) (C.forward_orient S M t)
    (C.forward_identifiers S M t) (C.forward_oldEdge S M t)

/-- The separated cut budget gives the exact vertex bound for one round. -/
theorem forward_cap {a : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ))) :
    Fintype.card (StubPairing.Vertex (C.forwardPieces S M t)) ≤ max 1 (N/a) := by
  apply (pair).card_assemble_le_of_cut_budget (C.forwardPieces S M t) ha
    (show Fintype.card (Fin M.vertexCount.val) ≤ N by simpa using Nat.le_of_lt_succ M.vertexCount.isLt)
    (C.forward_reach S M t) (fun j => (C.selected (tag j)).roles_le)
  let e : (pair).Wire ≃ M.map.graph.CrossEdge (S.part M) := Equiv.refl _
  rw [← hε, Fintype.card_congr e]
  exact S.cut_budget M

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementRoundSpherical
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sphericity of the concrete forward map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (M : MapRep N)
    (t : (S.family C.Index).Label M)

local notation "tag" => C.forwardTag S M t
local notation "pair" => C.forwardPairing S M t

section
local instance (priority := high) instDecidableEqOcc : DecidableEq (S.Occ M) := Classical.decEq _

theorem replacement_genus :
    ((S.pairing M).assembleNumbering (fun i => (C.selected (tag i)).piece)
      (fun i => (C.selected (tag i)).numbering)).rotation.picture.GenusZero := by
  let P := S.partition M
  let U := fun i : S.Occ M => C.selected (tag i)
  have hs := ((P.oldIso M.map (S.label M) (S.name M)).spherical_iff).mpr M.spherical
  exact PatchRecord.replacement_spherical (S.record M) (fun i => (S.record_valid M i).connected)
    (S.pairing M) U (P.root M.map (S.label M) (S.name M)) (P.connected M.map (S.label M) (S.name M)) hs

theorem rotations_eq :
    Forward.assemblyRotation tag pair C.portOrder =
      ((S.pairing M).assembleNumbering (fun i => (C.selected (tag i)).piece)
        (fun i => (C.selected (tag i)).numbering)).rotation := by
  rfl

theorem forward_assembly_genus : (Forward.assemblyRotation tag pair C.portOrder).picture.GenusZero := by
  rw [rotations_eq]
  exact replacement_genus C S M t

end

set_option maxHeartbeats 1000000 in
/-- Every actual choice of terms gives a spherical smaller map. -/
theorem forward_spherical : (C.forwardMap S M t).Spherical := by
  have hg := forward_assembly_genus C S M t
  have ha : (Forward.assemblyRotation tag pair C.portOrder).picture.GenusZero := by
    simpa only [HyperbolicObstruction.PictureSwitch.PictureMap.GenusZero,
      HyperbolicObstruction.PictureSwitch.PictureMap.euler,
      HyperbolicObstruction.PictureSwitch.cycles_eq_card_classes, ← Nat.card_eq_fintype_card] using hg
  exact Forward.asMap_spherical tag pair C.portOrder C.degree (C.forwardRoot S M t)
    (C.forward_reach S M t) ha

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementRoundMap
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The certified map produced by a round of replacement -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
    (S : System N K ε) (M : MapRep N) (t : (S.family C.Index).Label M)

variable {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
  (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Forward replacement as a finite representative of the decorated smaller
map, with every term index encoded in its role. -/
def forwardRep (q : (S.family C.Index).Rep) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Rep :=
  (C.rules N ε).acceptedRep code C.coefficient (C.forwardMap S q.1 q.2)
    (C.forward_cap S q.1 q.2 ha hε) (C.forward_spherical S q.1 q.2)
    (C.forwardLabel S q.1 q.2) (C.forward_accepts S q.1 q.2)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementLeft
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The old-map composite for the uniform replacement catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε) (M : MapRep N) (choice : (S.family C.Index).Label M)

set_option maxHeartbeats 1800000 in
/-- Before relabelling, re-expanding the chosen trees restores the original
map with precisely its original term indices. -/
theorem decode_forward :
    let m := C.forwardMap S M choice
    let z := C.forwardLabel S M choice
    let d := C.decode S m z (C.forward_accepts S M choice)
    (S.family C.Index).IsIso (d.decorated C.Index (fun i => i.1.2)) ⟨M,choice⟩ := by
  let m := C.forwardMap S M choice
  let ok := C.forward_accepts S M choice
  have numbers : actualSlots m = Forward.numbering (C.forwardTag S M choice)
      (C.forwardPairing S M choice) (C.rules N ε).slot := by
    rw [C.rules_slot]
    exact Forward.actualSlots_asMap ..
  exact S.forward_left_roundTrip_of_slots C.Index choice C.templates (fun _ => Equiv.refl _)
    (C.rules N ε).slot (C.forward_orient S M choice) (C.rules N ε).oldEdge (C.forward_oldEdge S M choice)
    (actualSlots m) numbers ok.2.2.choose ok.2.2.choose_spec (C.decode S m _ ok)

set_option maxHeartbeats 1800000 in
/-- The composite of the concrete forward and reverse maps is the identity
on the old decorated classes. -/
theorem reverse_forward {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
    (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h) (q : (S.family C.Index).Rep) :
    (S.family C.Index).IsIso (C.reverse S code (C.forwardRep S ha hε code q)) q := by
  exact DecoratedMaps.Family.IsIso.trans _ (C.reverse_acceptedRep S code
    (C.forward_cap S q.1 q.2 ha hε) (C.forward_spherical S q.1 q.2) (C.forward_accepts S q.1 q.2))
    (C.decode_forward S q.1 q.2)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementPairIso
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transport of the canonical cut pairing to another map presentation -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord.Partition

variable {A V E W D J L : Type} {K : ℕ}
  [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype D] [DecidableEq W]
  (P : Partition V J K) (Q : Partition W L K) (M : RootedMap V E) (H : RootedMap W D)
  (f : M.Iso H) (occ : J ≃ L) (parts : ∀ v, Q.part (f.vertex v) = occ (P.part v))

/-- Changing presentation preserves cut wires, even if several cut wires
join the same two occurrences. -/
def cutEquiv : M.graph.CrossEdge P.part ≃ H.graph.CrossEdge Q.part :=
  f.edge.subtypeEquiv (by
    intro e
    change (P.part (M.graph.vertex e false) ≠ P.part (M.graph.vertex e true)) ↔
      Q.part (H.graph.vertex (f.edge e) false) ≠ Q.part (H.graph.vertex (f.edge e) true)
    rw [← f.incidence, ← f.incidence, parts, parts, occ.injective.ne_iff])

variable (z : V → A) (z' : W → A) (name : V ↪ ℕ) (name' : W ↪ ℕ)
  (readName : A → ℕ) (hn : ∀ w, readName (z' w) = name' w) (hl : ∀ v, z' (f.vertex v) = z v)
  (saved : ∀ j, P.record M z name j = Q.record H z' name' (occ j))

theorem castStub_properties {R S : PatchRecord K A} (eq : R = S) (s : R.shape.Stub) :
    S.label (castStub eq s).val.1 = R.label s.val.1 ∧
      (castStub eq s).val.2.val = s.val.2.val := by subst S; exact ⟨rfl,rfl⟩

include saved hn hl in
theorem oldDart_iso (j : J) (s : (P.record M z name j).shape.Stub) :
    Q.oldDart H z' name' (occ j) (castStub (saved j) s).val =
      (f.edge.prodCongr (Equiv.refl Bool)) (P.oldDart M z name j s.val) := by
  let u := castStub (saved j) s
  let v := P.vertexAt name j s.val.1
  let w := Q.vertexAt name' (occ j) u.val.1
  have h := castStub_properties (saved j) s
  have hlabel : z' w = z v := h.1
  have hsite : w = f.vertex v := name'.injective (((hn w).symm.trans
    (congrArg readName (hlabel.trans (hl v).symm))).trans (hn _))
  let p := P.oldDart M z name j s.val
  apply dart_ext H
  · exact (actual_owner H _ u.val).trans (hsite.trans ((congrArg f.vertex
      (actual_owner M _ s.val).symm).trans (f.incidence p.1 p.2)))
  · exact (actual_slot H _ u.val).trans (h.2.trans ((actual_slot M _ s.val).symm.trans (f.number p.1 p.2)))

include saved hn hl in
/-- The extracted, directed pairing is natural for a change of numbered map
presentation, retaining the vertex-stub names determined by full labels. -/
theorem pairing_iso (e : (P.pairing M z name).Wire) (b : Bool) :
    Equiv.sigmaCongr occ (fun j => castStub (saved j)) ((P.pairing M z name).ends (e,b)) =
      (Q.pairing H z' name').ends (cutEquiv P Q M H f occ parts e,b) := by
  apply (Q.cutDarts H z' name').eq_symm_apply.mpr
  let a := (P.pairing M z name).ends (e,b)
  let u := castStub (saved a.1) a.2
  have hd := oldDart_iso P Q M H f occ z z' name name' readName hn hl saved a.1 a.2
  have he := P.stubDart M z name (e,b)
  have h := (Q.cutDarts_read H z' name' (occ a.1) u).trans (hd.trans
    (congrArg (f.edge.prodCongr (Equiv.refl Bool)) he))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : D × Bool => q.2) h)

end PortGraph.PatchRecord.Partition

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementRecoveredPairing
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exterior wires of the recovered certified map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementChoices.System.Recovered

open PatchRecord
variable {N K : ℕ} {ε : ℝ} {J : Type} [Fintype J] {C : System N K ε}
  {R : J → Checked N K ε} (P : StubPairing (fun j => (R j).val.shape.Stub))
  (r : vertices (fun j => (R j).val)) (hc : (graph (fun j => (R j).val) P).ConnectedFrom r)
  {H : MapRep N} (f : (asMap (fun j => (R j).val) P r hc).Iso H.map)
  (d : C.Recovered R H f.vertex)

/-- The partition of the target presentation as used in the cut pairing. -/
abbrev partition (C : System N K ε) (H : MapRep N) :
    Partition (Fin H.vertexCount.val) (C.Occ H) K :=
  ⟨C.part H,C.block H,C.mem_block H,C.nonempty H,C.bounded H⟩

/-- The expansion's outside wires become exactly the cut wires in the finite
old representative, in the same orientation. -/
def exterior : P.Wire ≃ H.map.graph.CrossEdge (C.part H) :=
  (P.exteriorEquiv (pieces (fun j => (R j).val))).trans
    (Partition.cutEquiv (occurrencePartition (fun j => (R j).val)) (partition C H)
      _ _ f d.occ d.part)

theorem castFields {A : Type} {R S : PatchRecord K A} (eq : R = S) (s : R.shape.Stub) :
    S.label (castStub eq s).val.1 = R.label s.val.1 ∧
    (castStub eq s).val.2.val = s.val.2.val := by subst S; exact ⟨rfl,rfl⟩

include f d in
/-- Read the transported saved stub on the global dart set of the old
representative. Its incident vertex name and local number agree with the
original assembled dart. -/
theorem stub_dart (j : J) (s : (R j).val.shape.Stub) :
    (partition C H).oldDart H.map (C.label H) (C.name H) (d.occ j)
        (castStub (congrArg Subtype.val (d.checked j).symm) s).val =
      (f.edge.prodCongr (Equiv.refl Bool)) (ambient (fun j => (R j).val) P j s.val) := by
  let u := castStub (congrArg Subtype.val (d.checked j).symm) s
  let v := (partition C H).vertexAt (C.name H) (d.occ j) u.val.1
  let q := ambient (fun j => (R j).val) P j s.val
  have h := castFields (congrArg Subtype.val (d.checked j).symm) s
  have hz : C.label H v = (R j).val.label s.val.1 := h.1
  have ho : v = f.vertex ⟨j,s.val.1⟩ := (C.name H).injective
    ((congrArg MapLabels.vertexName hz).trans (d.name ⟨j,s.val.1⟩))
  apply dart_ext H.map
  · exact (actual_owner H.map _ u.val).trans (ho.trans ((congrArg f.vertex
      (ambient_owner (fun j => (R j).val) P j s.val).symm).trans (f.incidence q.1 q.2)))
  · have hs : (asMap (fun j => (R j).val) P r hc).portNumber q.1 q.2 = s.val.2.val :=
      (asMap_portNumber (fun j => (R j).val) P r hc _ _).trans (congrArg (fun w => w.2.val)
        ((namedDarts (fun j => (R j).val) P).apply_symm_apply ⟨⟨j,s.val.1⟩,s.val.2⟩))
    exact (actual_slot H.map _ u.val).trans (h.2.trans (hs.symm.trans (f.number q.1 q.2)))

/-- The actual compiler pairing of the recovered certified representative,
at both ends of each cut wire. -/
theorem pairing (e : P.Wire) (b : Bool) :
    Equiv.sigmaCongr d.occ (fun j => castStub (congrArg Subtype.val (d.checked j).symm))
        (P.ends (e,b)) =
      ((partition C H).pairing H.map (C.label H) (C.name H)).ends (exterior P r hc f d e,b) := by
  apply ((partition C H).cutDarts H.map (C.label H) (C.name H)).eq_symm_apply.mpr
  let a := P.ends (e,b)
  let u := castStub (congrArg Subtype.val (d.checked a.1).symm) a.2
  have hd := stub_dart P r hc f d a.1 a.2
  have hs := ambient_stub (fun j => (R j).val) P a.1 a.2
  change ambient (fun j => (R j).val) P a.1 a.2.val = (Sum.inl (P.ends.symm a).1,(P.ends.symm a).2) at hs
  rw [show P.ends.symm a = (e,b) from P.ends.symm_apply_apply _] at hs
  have h := ((partition C H).cutDarts_read H.map (C.label H) (C.name H) (d.occ a.1) u).trans
    (hd.trans (congrArg (f.edge.prodCongr (Equiv.refl Bool)) hs))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : Fin H.edgeCount.val × Bool => q.2) h)

end PortGraph.ReplacementChoices.System.Recovered

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementSmallIso
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

variable {J I O : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {H : RootedMap V E}
  {slot : Numbering T} {z : V → RoleLabel T} {patchId : J → I}
  {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T (actualSlots H) slot z v)
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

variable (tag : O ↪ J) (C : StubPairing (fun i => (T (tag i)).Stub))
  (occ : Copies (T := T) z ≃ O) (tagEq : ∀ c, c.1 = tag (occ c))
  (extWire : OutsideEdge hv ≃ C.Wire)

/-- Preservation of the paired cuts retains the endpoint occurrence and its
old stub after changing the role and wire coordinates by tag equality. -/
abbrev Paired : Prop := ∀ (e : OutsideEdge hv) b,
  Equiv.sigmaCongr occ (fun c => atTag (fun j => (T j).Stub) (tagEq c)) (endsEquiv hv he (e,b)) =
    C.ends (extWire e,b)

variable (paired : Paired hv he tag C occ tagEq extWire)

/-- Re-index all the decoded pieces by any occurrence coordinates bearing
the same template tags and paired exterior ends. -/
def assemblyChange :
    StubPairing.AssemblyIso (decodedPairing hv he) C (treePiece (T := T) (z := z)) (Forward.pieces tag) where
  occ := occ
  vertex c := atTag (fun j => (T j).Role) (tagEq c)
  wire c := atTag (fun j => (T j).Wire) (tagEq c)
  stub c := atTag (fun j => (T j).Stub) (tagEq c)
  outsideWire := extWire
  incidence c e b := by
    have aux {j k : J} (h : j = k) (e : (T j).Wire) (b : Bool) :
        atTag (fun j => (T j).Role) h ((T j).graph.vertex e b) =
          (T k).graph.vertex (atTag (fun j => (T j).Wire) h e) b := by subst k; rfl
    exact aux (tagEq c) e b
  attach c s := by
    have aux {j k : J} (h : j = k) (s : (T j).Stub) :
        atTag (fun j => (T j).Role) h ((T j).attach s) =
          (T k).attach (atTag (fun j => (T j).Stub) h s) := by subst k; rfl
    exact aux (tagEq c) s
  ends := paired

local notation "changeMap" => assemblyChange hv he tag C occ tagEq extWire paired

/-- The actual smaller vertex goes to its role in the matching occurrence. -/
def smallVertices : V ≃ StubPairing.Vertex (Forward.pieces (T := T) tag) :=
  (vertexEquiv hv he).trans (changeMap).vertices

/-- All internal wires keep their wire role, and all exterior wires map by
the prescribed bijection of the two sets of cut edges. -/
def smallEdges : E ≃ C.Edge (Forward.pieces (T := T) tag) := (decodedEdge hv he).trans (changeMap).edges

local notation "sv" => smallVertices hv he tag C occ tagEq extWire paired
local notation "se" => smallEdges hv he tag C occ tagEq extWire paired

theorem smallLabel (v : V) : Forward.label tag (sv v) = z v :=
  (pack_atTag (fun i => (T i).Role) (tagEq (vertexEquiv hv he v).1) _).trans (vertexEquiv_role hv he v)

theorem smallIncidence (e : E) (b : Bool) :
    sv (H.graph.vertex e b) = (Forward.graph tag C).vertex (se e) b :=
  (congrArg (changeMap).vertices (decoded_incidence hv he e b)).trans ((changeMap).map_incidence _ _)

theorem smallEnd (e : E) (b : Bool) : Forward.namedEnd tag C (se e,b) = readEnd hv e b := by
  obtain ⟨(q|q),rfl⟩ := (edgePartition hv).surjective e
  · have hw : decodedEdge hv he (edgePartition hv (.inl q)) = Sum.inl q :=
      congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he)) ((edgePartition hv).symm_apply_apply (.inl q))
    change Forward.namedEnd tag C ((changeMap).edges (decodedEdge hv he _),b) = readEnd hv q.val b
    rw [hw, readEnd_stub hv he q b]
    apply congrArg Sum.inr
    change Forward.liftTag tag (fun j => (T j).Stub) (C.ends (extWire q,b)) = _
    rw [← paired q b]
    exact pack_atTag (fun i => (T i).Stub) (tagEq (endsEquiv hv he (q,b)).1) _
  · have hw : decodedEdge hv he (edgePartition hv (.inr q)) = Sum.inr (wireEquiv hv he q) :=
      congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he)) ((edgePartition hv).symm_apply_apply (.inr q))
    change Forward.namedEnd tag C ((changeMap).edges (decodedEdge hv he _),b) = readEnd hv q.val b
    rw [hw, readEnd_wire hv he q b]
    exact congrArg (fun x => Sum.inl (x,b)) (pack_atTag (fun i => (T i).Wire) (tagEq (wireEquiv hv he q).1) _)

variable [Fintype O] [DecidableEq (StubPairing.Vertex (Forward.pieces (T := T) tag))]
  (H' : RootedMap (StubPairing.Vertex (Forward.pieces (T := T) tag)) (C.Edge (Forward.pieces tag)))
  (src : H'.graph = Forward.graph tag C) (marked : RoleLabel T → Prop)
  (root : ∀ v, marked (z v) ↔ v = H.root)
  (root' : ∀ v, marked (Forward.label tag v) ↔ v = H'.root)
  (ports : ∀ e b, H'.portNumber e b = (endNumber slot (Forward.namedEnd tag C (e,b))).val)

/-- The forward replacement constructed on the recovered occurrences is
isomorphic to the smaller input, preserving the record, list position, and
role at each original vertex. -/
def smallIso : H.Iso H' where
  vertex := sv
  edge := se
  incidence e b := by rw [src]; exact smallIncidence hv he tag C occ tagEq extWire paired e b
  root := (root' _).mp ((smallLabel hv he tag C occ tagEq extWire paired H.root).symm ▸ (root _).mpr rfl)
  number e b := by
    rw [ports,smallEnd hv he tag C occ tagEq extWire paired]
    exact (congrArg Fin.val (number_readEnd hv e b)).symm

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementChosenPairing
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeRoleSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeStubSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.instFintypeWireSingleRole _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The recovered list positions and their forward boundary pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph

namespace ReplacementTemplate.DecodedChoices

open ReplacementChoices
variable {N K : ℕ} {ε : ℝ} {C : System N K ε} (Term : Checked N K ε → Type)
section Expanded
variable {O : Type} [Fintype O] {R : O → Checked N K ε}
  {P : StubPairing (fun j => (R j).val.shape.Stub)} (d : DecodedChoices C R P)

abbrev originalIso :=
  let M := PatchRecord.asMap (Subtype.val ∘ R) P d.root d.connected
  let hm := C.member M _ d.pass
  M.toRepIso hm.1 hm.2

def cutWires : P.Wire ≃ (C.pairing d.toRep).Wire :=
  d.recovered.exterior P d.root d.connected d.originalIso

theorem cutEnds (e : P.Wire) (b : Bool) :
    Equiv.sigmaCongr d.recovered.occ (fun j => PatchRecord.castStub (congrArg Subtype.val (d.recovered.checked j).symm))
        (P.ends (e,b)) = (C.pairing d.toRep).ends (d.cutWires e,b) :=
  d.recovered.pairing P d.root d.connected d.originalIso e b

end Expanded

abbrev TermTag := Σ Q, Term Q
variable {T : TermTag Term → ReplacementTemplate.{0,0,0}}
  {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] {H : RootedMap V E}
  {slot : Numbering T} {z : V → RoleLabel T} {patchId : TermTag Term → I}
  {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T (actualSlots H) slot z v)
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))
  [Fintype (Copies (T := T) z)]
  (stub : ∀ j, (T j).Stub ≃ j.1.val.shape.Stub)

abbrev checkedRecords (c : Copies (T := T) z) := c.1.1
abbrev rawRecord (a : TermTag Term) := a.1.val
abbrev oldPair := recordPairing hv he (rawRecord Term) stub

variable (d : DecodedChoices C (checkedRecords (T := T) (z := z)) (oldPair Term hv he stub))

/-- The term decoration recovered at the representative. -/
abbrev savedChoice := (d.decorated Term (fun c => c.1.2)).2

/-- The complete checked record and actual term index at each recovered
occurrence equal the smaller graph's original tag. -/
theorem savedTag (c : Copies (T := T) z) :
    c.1 = (C.choiceTag Term (savedChoice Term hv he stub d)) (d.recovered.occ c) :=
  (d.decorated_sigma Term (fun i => i.1.2) c).symm

/-- Re-index surviving cuts by the actual old representative's wires. -/
def savedExterior : OutsideEdge hv ≃
    (C.choicePairing Term (savedChoice Term hv he stub d) T stub).Wire :=
  d.cutWires

theorem cast_end {a b : TermTag Term} (h : a = b) (hR : a.1.val = b.1.val)
    (s : (T a).Stub) :
    atTag (fun j => (T j).Stub) h s = (stub b).symm (PatchRecord.castStub hR (stub a s)) := by
  subst b
  exact ((stub a).symm_apply_apply s).symm

/-- The concrete forward pairing on the re-extracted old representative
satisfies the boundary agreement needed for the smaller-map round trip. -/
theorem savedPaired : Paired hv he (C.choiceTag Term (savedChoice Term hv he stub d))
    (C.choicePairing Term (savedChoice Term hv he stub d) T stub) d.recovered.occ
    (savedTag Term hv he stub d) (savedExterior Term hv he stub d) := by
  intro e b
  let a := endsEquiv hv he (e,b)
  let tag := C.choiceTag Term (savedChoice Term hv he stub d)
  let convertEnds := Equiv.sigmaCongrRight (fun j => (stub (tag j)).symm)
  have h := d.cutEnds e b
  refine Eq.trans ?_ (congrArg convertEnds h)
  change (⟨d.recovered.occ a.1,_⟩ : Σ i, (T (tag i)).Stub) = ⟨d.recovered.occ a.1,_⟩
  exact congrArg (Sigma.mk _) (cast_end Term stub (savedTag Term hv he stub d a.1) _ a.2)

end ReplacementTemplate.DecodedChoices
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementRightRoundTrip
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The reverse-then-forward round trip on the smaller map

The ambient map is decoded at its actual vertex and edge names. Replacing the
recovered old representative uses its canonical labelled patches, its actual
cut wires, and its saved term indices. The resulting equivalence preserves
the root, every port number, and the full decoration.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

namespace LocalRules

open UniformDecorations
variable {J I : Type} {T : J → ReplacementTemplate.{0,0,0}} (R : LocalRules (I := I) T)
  {s h : ℕ} (code : RoleLabel T ↪ Bits h) {A : Type} [CommSemiring A]
  (value : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
  {N : ℕ} {X Y : (R.acceptedFamily code value N).Rep}

/-- Normalize a returned role-labelled map to its integer presentation.
An isomorphism back to the initial representative also respects its
transported role decoration. -/
theorem acceptedRep_isIso {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (cap : Fintype.card V ≤ N) (hs : M.Spherical)
    (z : V → RoleLabel T) (ok : R.Accepts M z) (q : (R.acceptedFamily code value N).Rep)
    (f : q.1.map.Iso M) (roles : ∀ v, z (f.vertex v) = q.2.val v) :
    (R.acceptedFamily code value N).IsIso (R.acceptedRep code value M cap hs z ok) q := by
  let g := M.toRepIso cap hs
  refine ⟨(f.trans g).symm,Subtype.ext ?_⟩
  funext v
  change (R.acceptedRep code value M cap hs z ok).2.val (g.vertex (f.vertex v)) = q.2.val v
  exact (R.acceptedRep_role code value M cap hs z ok (f.vertex v)).trans (roles v)

end LocalRules
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementRightIso
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The concrete catalogue's right inverse on role-decorated map classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue
open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε) {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (H : RootedMap V E) (z : V → RoleLabel (C.templates (N:=N) (ε:=ε))) (ok : (C.rules N ε).Accepts H z)

abbrev saved := (C.decode S H z ok).decorated C.Index (fun d => d.1.2)


set_option maxHeartbeats 1600000 in
/-- Every vertex of the smaller input corresponds to its original catalogue
tag and numbered role after decoding and forward replacement. -/
def rightMapIso : H.Iso (C.forwardMap S (saved C S H z ok).1 (saved C S H z ok).2) :=
  let d := C.decode S H z ok
  let stub := fun j : C.Tag N ε => Equiv.refl j.1.val.shape.Stub
  let vv := ok.2.2.choose
  let ee := ok.2.2.choose_spec
  let t := saved C S H z ok
  smallIso (T := C.templates) (H := H) (slot := (C.rules N ε).slot) (z := z) vv ee (C.forwardTag S t.1 t.2) (C.forwardPairing S t.1 t.2) d.recovered.occ
    (DecodedChoices.savedTag C.Index vv ee stub d) (DecodedChoices.savedExterior C.Index vv ee stub d)
    (DecodedChoices.savedPaired C.Index vv ee stub d) (C.forwardMap S t.1 t.2) rfl (C.rules N ε).marked ok.2.1
    (C.forward_marked S t.1 t.2) (C.forward_portNumber S t.1 t.2)

set_option maxHeartbeats 1600000 in
theorem rightMapIso_label (v : V) :
    C.forwardLabel S (saved C S H z ok).1 (saved C S H z ok).2 ((C.rightMapIso S H z ok).vertex v) = z v :=
  let d := C.decode S H z ok
  let stub := fun j : C.Tag N ε => Equiv.refl j.1.val.shape.Stub
  let vv := ok.2.2.choose
  let ee := ok.2.2.choose_spec
  let t := saved C S H z ok
  smallLabel (T := C.templates) (H := H) (slot := (C.rules N ε).slot) (z := z) vv ee (C.forwardTag S t.1 t.2) (C.forwardPairing S t.1 t.2) d.recovered.occ
    (DecodedChoices.savedTag C.Index vv ee stub d) (DecodedChoices.savedExterior C.Index vv ee stub d)
    (DecodedChoices.savedPaired C.Index vv ee stub d) v

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementRight
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The right inverse on accepted finite map representatives -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue
open ReplacementChoices ReplacementTemplate UniformDecorations

variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ} (C : ShapeCatalogue F K w c)
  (S : System N K ε)

variable {a h : ℕ} (ha : 0 < a) (hε : ε = 1 / (2 * (a : ℝ)))
  (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Reverse-then-forward is the identity on the actual accepted family up to
a rooted, port-numbered, role-preserving isomorphism of finite representatives. -/
theorem right_inverse (q : ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Rep) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).IsIso
      (C.forwardRep S ha hε code (C.reverse S code q)) q :=
  let t := C.reverse S code q
  (C.rules N ε).acceptedRep_isIso code C.coefficient (C.forwardMap S t.1 t.2)
    (C.forward_cap S t.1 t.2 ha hε) (C.forward_spherical S t.1 t.2)
    (C.forwardLabel S t.1 t.2) (C.forward_accepts S t.1 t.2) q
    (C.rightMapIso S q.1.map q.2.val q.2.property) (C.rightMapIso_label S q.1.map q.2.val q.2.property)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementNewWeight
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_none _root_.OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.slotFace_port _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.template_direction _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_internal_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.slotEquiv_stub_val _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.StubPairing.assembleNumbering_val _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.readName_name
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring the accepted forward replacement weight along its paired stubs -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.ReplacementTemplate

open UniformDecorations

variable {O J I A : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] {s : ℕ}

/-- The single role table, reading internal and exterior incidences separately. -/
def roleTable (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A) (j : J) :
    (T j).graph.StubTable (T j).attach (Bits s) A :=
  fun v y b => C ⟨j,v⟩ (Sum.elim y b ∘ localPortEquiv T ⟨j,v⟩)

/-- Lift local internal/stub tables to the uniform tagged-port address used
by the smaller tensor table. -/
def roleCoefficient (U : (j : J) → (T j).graph.StubTable (T j).attach (Bits s) A) :
    (a : RoleLabel T) → (RolePort T a → Bits s) → A :=
  fun a x => U a.1 a.2 (fun p => x ((localPortEquiv T a).symm (.inl p)))
    (fun b => x ((localPortEquiv T a).symm (.inr b)))

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
@[simp] theorem roleTable_roleCoefficient
    (U : (j : J) → (T j).graph.StubTable (T j).attach (Bits s) A) (j : J) :
    roleTable (roleCoefficient U) j = U j := by
  funext v y b
  simp only [roleTable, roleCoefficient, Function.comp_apply, Equiv.apply_symm_apply,
    Sum.elim_inl, Sum.elim_inr]

namespace Forward

variable (tag : O ↪ J) (P : StubPairing (fun i => (T (tag i)).Stub))
local notation "G" => graph tag P

def insidePort (i : O) {v : (T (tag i)).Role} (p : (T (tag i)).graph.Port v) :
    (G).Port ⟨i,v⟩ :=
  ⟨(.inr ⟨i,p.1.1⟩,p.1.2), (P.vertex_internal (pieces (T := T) tag) i p.1.1 p.1.2).trans
    (congrArg (Sigma.mk i) p.2)⟩

def outsidePort (i : O) {v : (T (tag i)).Role} (b : {s // (T (tag i)).attach s = v}) :
    (G).Port ⟨i,v⟩ :=
  let d := P.ends.symm ⟨i,b.1⟩
  ⟨(.inl d.1,d.2), by
    rw [StubPairing.vertex_exterior]
    unfold StubPairing.outside
    change (fun s : Σ j, (T (tag j)).Stub => (⟨s.1,(T (tag s.1)).attach s.2⟩ :
      StubPairing.Vertex (pieces (T := T) tag))) (P.ends (P.ends.symm ⟨i,b.1⟩)) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg (Sigma.mk i) b.2⟩

def splitWireValues (D : Type) :
    (P.Edge (pieces (T := T) tag) → D) ≃ ((P.Wire → D) × ((i : O) → (T (tag i)).Wire → D)) :=
  (Equiv.sumArrowEquivProdArrow _ _ D).trans
    ((Equiv.refl _).prodCongr (Equiv.piCurry (fun _ _ => D)))

end Forward
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RecordReplacementWeight
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Weight of the concrete replacement selected on an old map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.ShapeCatalogue

open ReplacementChoices ReplacementTemplate UniformDecorations

variable {N K w c : ℕ} {ε : ℝ} {F : Type} [Field F] (C : ShapeCatalogue F K w c)

/-- The old-width value of one position in the checked record's list. -/
abbrev termValue (r : Checked N K ε) (i : C.Index r) := (C.selected ⟨r,i⟩).value

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_UniformDecorations_GridUniversalPolynomial
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Universal map polynomials and the last compression round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace UniformDecorations

open MvPolynomial PortGraph PlanarPatch Arithmetic Arithmetic.RecursiveBlock
open scoped BigOperators Classical

variable {F : Type*} [Field F]

/-- One independent scalar input for each address in the shared tables. -/
def Zpoly (N w : ℕ) : MvPolynomial (Address w) F := Z N w (fun θ x => X ⟨θ,x⟩)

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementCircuit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One arithmetic circuit for every output of a replacement round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices

open UniformDecorations ReplacementTemplate PlanarPatch Arithmetic.RecursiveBlock MvPolynomial
open scoped Classical

/-- The constants used in the one-round gate/width bound depend only on
the patch cutoff, the straightening list overhead, the number of roles per
term, and the exponent bounding local table expressions. -/
def roundConstant (K c b B : ℕ) :=
  let A := recordExponent K+c+b
  49 + 4*(2*A+16) + A + B

end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementCatalogueCircuit
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.contourForest_stub _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContour _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceContourTurn _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.endEquiv_pieceForest _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.singleMate_eq_one _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.acceptedRep_role _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.roleTable_roleCoefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shared table circuit attached to a catalogue of actual record terms -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.ShapeCatalogue

open UniformDecorations ReplacementTemplate ReplacementChoices Arithmetic.RecursiveBlock MvPolynomial

variable {F : Type} [Field F] {K n w c a : ℕ} {ε : ℝ}
  (C : ShapeCatalogue F K w c)

/-- The degree-four bound on each slot of a bounded patch gives a uniform
number of identifiers for the vertices of each replacement term. -/
theorem role_bound (j : C.Tag n ε) : Fintype.card (C.templates j).Role ≤ max 1 (4*K) := by
  let R := j.1.val.shape
  apply (C.selected j).roles_le.trans
  apply max_le_max_left
  apply (Fintype.card_le_of_injective (fun s : R.Stub => s.val) Subtype.val_injective).trans
  change Fintype.card (Σ v, Fin (R.typeAt v).degree.val) ≤ 4*K
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin R.size.val, 4 :=
      Finset.sum_le_sum (fun v _ => Nat.le_of_lt_succ (R.typeAt v).degree.isLt)
    _ = 4 * R.size.val := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ R.size.isLt)

abbrev listLength (r : Checked n K ε) := C.length r.val.shape r.property.connected

theorem listLength_le (r : Checked n K ε) : C.listLength r ≤ 2^(w+c) :=
  C.length_le _ _

/-- A single fixed-width code for every possible checked record, list index and role
at old cap `n`. Its data length uses one copy of the old width. -/
def encodeRole (n : ℕ) (hn : 0 < n) (ε : ℝ) :
    RoleLabel (C.templates (N := n) (ε := ε)) ↪
      Fin (2^(w+(recordExponent K+c+max 1 (4*K))*Nat.clog 2 (2*n))) :=
  roleCode C.templates (checked_role_card hn C.listLength C.listLength_le C.templates C.role_bound)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementChoicePairingIso
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Naturality of the cut pairing of checked old records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open PatchRecord ReplacementTemplate

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M H : MapRep N} (f : M.map.Iso H.map)

/-- The original map isomorphism restricts to a bijection of the cut wires. -/
def crossEdgeEquiv : (C.pairing M).Wire ≃ (C.pairing H).Wire :=
  Partition.cutEquiv (C.partition M) (C.partition H) M.map H.map f (C.occEquiv f)
    (fun v => (C.part_iso f v).symm)

/-- Both ends of each cut edge are the same numbered stubs of the same
checked records after the change of presentation. -/
theorem pairing_iso (e : (C.pairing M).Wire) (b : Bool) :
    Equiv.sigmaCongr (C.occEquiv f)
      (fun j => atTag (fun r : Checked N K ε => r.val.shape.Stub) (C.checked_iso f j))
      ((C.pairing M).ends (e,b)) = (C.pairing H).ends (C.crossEdgeEquiv f e,b) :=
  Partition.pairing_iso (C.partition M) (C.partition H) M.map H.map f (C.occEquiv f)
    (fun v => (C.part_iso f v).symm) (C.label M) (C.label H) (C.name M) (C.name H)
    MapLabels.vertexName (fun _ => rfl) (fun v => (C.label_iso f v).symm) (C.record_iso f) e b

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementForwardTransport
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeRoleTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeStubTemplate _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.PatchShape.RecordTerm.instFintypeWireTemplate _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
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

variable {O O' J : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]
  {tag : O ↪ J} {tag' : O' ↪ J}
  {C : StubPairing (fun i => (T (tag i)).Stub)} {D : StubPairing (fun i => (T (tag' i)).Stub)}
  (occ : O ≃ O') (eqTag : ∀ i, tag i = tag' (occ i)) (outside : C.Wire ≃ D.Wire)

/-- All old cuts retain their orientation and their endpoint in each template. -/
abbrev KeepsEnds : Prop := ∀ e b,
  Equiv.sigmaCongr occ (fun i => atTag (fun j => (T j).Stub) (eqTag i)) (C.ends (e,b)) =
    D.ends (outside e,b)

variable (ends : KeepsEnds occ eqTag outside)

/-- Reindex the pieces of a forward replacement by equal catalogue tags. -/
def transportAssembly : StubPairing.AssemblyIso C D (pieces tag) (pieces tag') where
  occ := occ
  vertex i := atTag (fun j => (T j).Role) (eqTag i)
  wire i := atTag (fun j => (T j).Wire) (eqTag i)
  stub i := atTag (fun j => (T j).Stub) (eqTag i)
  outsideWire := outside
  incidence i e b := by
    have same {j k : J} (eq : j = k) (e : (T j).Wire) :
        atTag (fun j => (T j).Role) eq ((T j).graph.vertex e b) =
          (T k).graph.vertex (atTag (fun j => (T j).Wire) eq e) b := by subst k; rfl
    exact same (eqTag i) e
  attach i s := by
    have same {j k : J} (eq : j = k) (s : (T j).Stub) :
        atTag (fun j => (T j).Role) eq ((T j).attach s) =
          (T k).attach (atTag (fun j => (T j).Stub) eq s) := by subst k; rfl
    exact same (eqTag i) s
  ends := ends

local notation "A" => transportAssembly occ eqTag outside ends

/-- The entire role label is retained, including the selected list index. -/
theorem transport_label (v : StubPairing.Vertex (pieces (T := T) tag)) :
    label tag' ((A).vertices v) = label tag v :=
  pack_cast (fun j => (T j).Role) (eqTag v.1) v.2

/-- The dart at either side of a transported wire reads the same template end. -/
theorem transport_end (e : C.Edge (pieces (T := T) tag)) (b : Bool) :
    namedEnd tag' D ((A).edges e,b) = namedEnd tag C (e,b) := by
  rcases e with e | ⟨i,e⟩
  · change (Sum.inr (liftTag tag' (fun j => (T j).Stub) (D.ends (outside e,b))) : End T) =
      Sum.inr (liftTag tag (fun j => (T j).Stub) (C.ends (e,b)))
    rw [← ends e b]
    exact congrArg Sum.inr (pack_cast (fun j => (T j).Stub) (eqTag _) _)
  · exact congrArg (fun z => Sum.inl (z,b)) (pack_cast (fun j => (T j).Wire) (eqTag i) e)

variable [Fintype O] [Fintype O']
  [DecidableEq (StubPairing.Vertex (pieces (T := T) tag))]
  [DecidableEq (StubPairing.Vertex (pieces (T := T) tag'))]
  (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (C.Edge (pieces tag)))
  (H : RootedMap (StubPairing.Vertex (pieces (T := T) tag')) (D.Edge (pieces tag')))
  (src : M.graph = graph tag C) (dst : H.graph = graph tag' D)
  (marked : RoleLabel T → Prop)
  (root : ∀ v, marked (label tag v) ↔ v = M.root)
  (root' : ∀ v, marked (label tag' v) ↔ v = H.root)
  (slot : Numbering T)
  (ports : ∀ e b, M.portNumber e b = (endNumber slot (namedEnd tag C (e,b))).val)
  (ports' : ∀ e b, H.portNumber e b = (endNumber slot (namedEnd tag' D (e,b))).val)

/-- The distinguished root and consecutive port numbers are preserved. -/
def transportIso : M.Iso H :=
  (A).rootedIso M H src dst
    ((root' _).mp ((transport_label occ eqTag outside ends M.root).symm ▸ (root _).mpr rfl))
    (fun e b => (ports e b).trans (by rw [ports',transport_end occ eqTag outside ends]))

end PortGraph.ReplacementTemplate.Forward

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementOldWeight
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementTemplate.LocalRules.instFintypeLabelAcceptedFamilyOfRoleLabel _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring the old contraction into its canonical record tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchRecord.Partition

open UniformDecorations
variable {V E A J B : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype J] {K : ℕ}
variable (P : Partition V J K) (M : RootedMap V E) (z : V → A) (name : V ↪ ℕ)
variable {w : ℕ} (U : Tables B w)

/-- Split a global assignment into one exterior choice per paired wire and
one separate assignment of internal wires per record. -/
def splitState :
    (E → Bits w) ≃ ((M.graph.CrossEdge P.part → Bits w) ×
      ((j : J) → (P.record M z name j).shape.toPiece.Edge → Bits w)) :=
  (((P.oldEdge M z name).symm.arrowCongr (Equiv.refl _)).trans
    (Equiv.sumPiEquivProdPi (fun _ => Bits w))).trans
      ((Equiv.refl _).prodCongr (Equiv.piCurry (fun _ _ => Bits w)))

end PortGraph.PatchRecord.Partition

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementRoundTransport
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Isomorphism invariance of the actual chosen tree replacement -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices UniformDecorations
variable {F : Type} [Field F] {N K w c : ℕ} {ε : ℝ}
  (C : ShapeCatalogue F K w c) (S : System N K ε) {M H : MapRep N}
  (t : (S.family C.Index).Label M) (u : (S.family C.Index).Label H)
  (f : M.map.Iso H.map) (move : (S.family C.Index).move f t = u)

include move
set_option maxHeartbeats 1600000

/-- Both the checked record and its list position agree at matched occurrences. -/
theorem forward_tag_iso (i : S.Occ M) :
    C.forwardTag S M t i = C.forwardTag S H u (S.occEquiv f i) := by
  subst u
  exact (S.family_move_sigma C.Index f t i).symm

/-- The old cut pairing transports through the equal record and list tags. -/
theorem forward_pairing_iso :
    Forward.KeepsEnds (T := C.templates) (C := C.forwardPairing S M t) (D := C.forwardPairing S H u)
      (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f) := by
  intro e b
  exact S.pairing_iso f e b

/-- Renaming an old map gives a rooted, numbered isomorphism of its two
actual replacements for any transported choice of list positions. -/
def forwardIso : (C.forwardMap S M t).Iso (C.forwardMap S H u) :=
  Forward.transportIso (T := C.templates) (tag := C.forwardTag S M t) (tag' := C.forwardTag S H u)
    (C := C.forwardPairing S M t) (D := C.forwardPairing S H u) (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f)
    (C.forward_pairing_iso S t u f move) (C.forwardMap S M t) (C.forwardMap S H u) rfl rfl (C.rules N ε).marked
    (C.forward_marked S M t) (C.forward_marked S H u) (C.rules N ε).slot
    (C.forward_portNumber S M t) (C.forward_portNumber S H u)

theorem forwardIso_role (v : StubPairing.Vertex (C.forwardPieces S M t)) :
    C.forwardLabel S H u ((C.forwardIso S t u f move).vertex v) = C.forwardLabel S M t v :=
  Forward.transport_label (S.occEquiv f) (C.forward_tag_iso S t u f move) (S.crossEdgeEquiv f)
    (C.forward_pairing_iso S t u f move) v

/-- Normalizing the two accepted labelled replacement maps to finite
vertex and edge names preserves their equality up to isomorphism. -/
theorem forward_accepted_iso {N' h : ℕ} (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)
    (capM : Fintype.card (StubPairing.Vertex (C.forwardPieces S M t)) ≤ N')
    (capH : Fintype.card (StubPairing.Vertex (C.forwardPieces S H u)) ≤ N')
    (sphereM : (C.forwardMap S M t).Spherical) (sphereH : (C.forwardMap S H u).Spherical) :
    ((C.rules N ε).acceptedFamily code C.coefficient N').IsIso
      ((C.rules N ε).acceptedRep code C.coefficient _ capM sphereM _ (C.forward_accepts S M t))
      ((C.rules N ε).acceptedRep code C.coefficient _ capH sphereH _ (C.forward_accepts S H u)) :=
  (C.rules N ε).acceptedRep_iso code C.coefficient _ capM sphereM _ (C.forward_accepts S M t)
    _ capH sphereH _ (C.forward_accepts S H u) (C.forwardIso S t u f move) (C.forwardIso_role S t u f move)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementRoundRespects
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The forward replacement respects decorated map classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ShapeCatalogue

open ReplacementTemplate ReplacementChoices UniformDecorations
variable {F : Type} [Field F] {N K w c a h : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (ha : 0 < a)
    (hε : ε = 1 / (2 * (a : ℝ))) (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- Each rooted, numbered map isomorphism transporting the old term choices
preserves the full set of encoded labels on the resulting smaller maps. -/
theorem forward_respects (x y : (S.family C.Index).Rep) (hxy : (S.family C.Index).IsIso x y) :
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).IsIso
      (C.forwardRep S ha hε code x) (C.forwardRep S ha hε code y) := by
  obtain ⟨f,move⟩ := hxy
  exact C.forward_accepted_iso S x.2 y.2 f move code _ _ _ _

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_ReplacementRoundIdentity
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The replacement identity for the universal spherical-map polynomial

A term is counted once for each list position on each canonical patch of
the old map. Reversing a passing decoration, with its numbered half-edges,
gives the inverse on rooted isomorphism classes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped BigOperators Classical

namespace PortGraph.ShapeCatalogue
open ReplacementTemplate ReplacementChoices UniformDecorations

variable {F : Type} [Field F] {N K w c a h : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (ha : 0 < a)
    (hε : ε = 1 / (2 * (a : ℝ))) (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- One actual, passing decorated map up to numbered rooted isomorphism for
each old map up to isomorphism equipped with its chosen term indices. -/
def classEquiv : (S.family C.Index).Class ≃
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Class :=
  (S.family C.Index).equivOfIsoForwardInverse _
    (C.forwardRep S ha hε code) (C.reverse S code) (C.forward_respects S ha hε code)
    (C.reverse_respects S code) (C.reverse_forward S ha hε code) (C.right_inverse S ha hε code)

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_RankFromBook
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From a spectral book to the rank and arithmetic inequalities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open scoped Classical NNReal

/-- The rank test requires only the distances of the three pages. The universal
triangle upper bound controls each tip together with the endpoints of the spine. -/
def SpectralPlacementPrices.toPlanarBookPrices {F : Type} [Field F]
    (P : SpectralPlacementPrices F (Book ℝ)) :
    PlanarBookPrices F where
  diagonal := P.diagonal
  monotone := P.diagonal_mono
  submodular := P.intersectingSubmodular
  base := by
    have h := (P.diagonal_pair (bookSpine (-1)) (bookSpine 1)).trans bookSpine_dist
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    apply congrArg P.diagonal
    ext x
    simp [bookBase]
  triangle r i := by
    have h := P.diagonal_triangle_le_half_perimeter (bookSpine (-1)) (bookSpine 1) (bookTip r i)
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    apply congrArg P.diagonal
    ext x
    simp [bookBase, or_comm, or_left_comm]
  wires r hr := by
    let e : Fin 3 ↪ Book ℝ := ⟨bookTip r, by
      intro i j h
      by_contra hij
      have hd := bookTip_dist r hij
      rw [h, dist_self] at hd
      have hi : 0 < (r i : ℝ) := hr i
      have hj : 0 < (r j : ℝ) := hr j
      linarith⟩
    convert P.placedWires e using 1
    all_goals try with_reducible_and_instances rfl
    congr 2
    exact Subsingleton.elim _ _

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TangentFlat
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The Euclidean flat forced by the marked-site inequality

The marked sites are the origin and the signed standard basis vectors.
When the maximal stretch of a nonconstant placement is bounded by the
average stretch of its diameters, the completed CAT(0) tangent cone at its
origin contains an isometric Euclidean space of the prescribed dimension.
This is the metric conclusion in Lemma `axis-rigidity`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Crossing

/-- The sum of the wire distances of the `D` diameters, i.e. the price
of the crossing tensor with one bit on each wire. -/
def diameterSum {D : ℕ} {X : Type*} [MetricSpace X] (y : AxisSite D → X) : ℝ :=
  ∑ i, dist (y (some (i, false))) (y (some (i, true)))

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_PermanentClauseChoices
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clause choices in the cycle-cover reduction

In an exact-one assignment each clause has a unique chosen occurrence. Conversely,
matching all chosen occurrences against the active arcs of the variable rings forces
that assignment to satisfy the exact-one conditions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open HardnessCNF ExactOne

variable {k m c : ℕ}

def compatible (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool) (y : Fin c → Fin m) : Prop :=
  ownerOK occ y ∧ ∀ j, selected occ y j ↔ x (occ j).1 = (occ j).2.2

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_PermanentWeighted
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ682EF_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weighted exact-one assignments as a projection of the permanent

The squarefree interior coefficient enforces the equality gadget for each literal.
The exterior coefficient enforces consistent orientations of the variable rings. Finally,
there is exactly one compatible choice in each clause of a satisfying assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial HardnessCNF ExactOne
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommRing R]

def compatibleChoices (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool)
    (y : Fin c → Fin m) : Prop :=
  ownerOK occ y ∧ ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g

end PermanentReduction

end VPVNP
end Computability
end OAI
end


