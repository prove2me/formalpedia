-- Prove2me | Definitions.hex_34.hex_92.Def_OAIQ683EF000
-- name    : OAIQ683EF000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T21:06:44.111152+00:00
-- url     : https://prove2.me/theorems/3492cae3-8959-5636-8153-bf2ecb655794
-- title:
--   Definitions bundle OAIQ683EF000 of the split of OpenAI, Finite Fourier transform complexity (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane`, carved from OpenAI's openai/math development (OpenAI, *Finite Fourier transform complexity (result family 379)*, OpenAI Math Release, November 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2121 declarations of OpenAI's Lean: 1116 definitions, 85 inductive types or structures, 42 instances and 878 theorems. The definitions and types are `OAI.AffineBernstein.linearIsometrySphereHomeomorph`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Circuit`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Circuit.eval`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Circuit.evalWires`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Circuit.gateAt`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Circuit.gateBlock`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Circuit.gateOutput`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Circuit.toFormula`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Circuit.wires`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.rootAt`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Fragment`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Fragment.append`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Fragment.empty`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Fragment.evalWires`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Fragment.toCircuit`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.eval`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.initial`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.toCircuit`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Consistent`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Gate`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Gate.Bounded`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Gate.eval`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.Ordered`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding.Cells`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding.encode`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.disjoin`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.gates`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.mux`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.rename`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.root`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.gateClauses`, `OAI.BinPackingGames.Foundations.Complexity.CookLevin.inputEnv` and 1161 more.
--
--   **Sources.** They come from these modules of lean/OAI/LinearAlgebra, in whole or in part: `AffineBernstein_SphereIsometry`, `BinPacking_Computation_PoweringMachineRow`, `BinPacking_CookLevin_ConfigIndex`, `BinPacking_CookLevin_OutputOrder`, `BinPacking_Information_GameDecoder`, `BinPacking_PCP_AlphabetRetraction`, `BinPacking_PCP_BinaryFormula`, `BinPacking_PCP_CloudRounding`, `BinPacking_PCP_RawInitialPredicate`, `BinPacking_Reductions_BinaryCoordinates`, `BinPacking_Reductions_Target`, `BorderVNP_CrossingIdentity`, `BorderVNP_CrossingJunctionSites`, `BorderVNP_CrossingNetwork`, `BorderVNP_CrossingNormalization`, `BorderVNP_CrossingProfileNetwork`, `BorderVNP_CrossingProfileSize`, `BorderVNP_CrossingProfileValue`, `BorderVNP_CrossingProfiles`, `BorderVNP_CrossingSelectorProfile`, `BorderVNP_Model`, `BorderVNP_ModelGateExtension`, `BorderVNP_ModelGroundImage`, `BorderVNP_ModelInterpretedGate`, `BorderVNP_SignedFamily`, `BorderVNP_SignedPaths`, `BorderVNP_SignedVerifier`, `BorderVNP_TransferIntegerGraph`, `BorderVNP_UnsignedTranscript`, `HyperbolicGroups_ActualOccurrenceShape`, `HyperbolicGroups_Basic`, `HyperbolicGroups_BoundaryList`, `HyperbolicGroups_BoundaryRotation`, `HyperbolicGroups_CATZero`, `HyperbolicGroups_ColoredApex`, `HyperbolicGroups_ConeCellTarget`, `HyperbolicGroups_ConeGraph`, `HyperbolicGroups_ConeSkeleton`, `HyperbolicGroups_ConeWalkTarget`, `HyperbolicGroups_CoreFan`, `HyperbolicGroups_CycleCount`, `HyperbolicGroups_CycleDecomposition`, `HyperbolicGroups_EdgeChain`, `HyperbolicGroups_ElementaryCone`, `HyperbolicGroups_FanRoute`, `HyperbolicGroups_FiniteMassTransfer`, `HyperbolicGroups_FinitePolygonModel`, `HyperbolicGroups_FinitePolyhedron`, `HyperbolicGroups_FinitePolyhedronDeck`, `HyperbolicGroups_FinitePolyhedronEdgePaths`, `HyperbolicGroups_FinitePolyhedronMonodromy`, `HyperbolicGroups_FinitePolyhedronPathAlgebra`, `HyperbolicGroups_FinitePolyhedronPaths`, `HyperbolicGroups_FinitePolyhedronVoltage`, `HyperbolicGroups_Graph`, `HyperbolicGroups_GraphSubpairing`, `HyperbolicGroups_GraphWordFilling`, `HyperbolicGroups_IncidenceTemplate`, `HyperbolicGroups_IndexedFace`, `HyperbolicGroups_IndexedFillingValue`, `HyperbolicGroups_InvolutionPairs`, `HyperbolicGroups_LiftedBasis`, `HyperbolicGroups_MacroCertificate`, `HyperbolicGroups_MacroCycle`, `HyperbolicGroups_MacroWalk`, `HyperbolicGroups_MappedPicture`, `HyperbolicGroups_MetricHexagon`, `HyperbolicGroups_MetricProduct`, `HyperbolicGroups_PairingForest`, `HyperbolicGroups_PermEuler`, `HyperbolicGroups_PermSwitch`, `HyperbolicGroups_PictureComponentGraph`, `HyperbolicGroups_PictureContact`, `HyperbolicGroups_PictureCotreeColor`, `HyperbolicGroups_PictureDual`, `HyperbolicGroups_PictureEuler`, `HyperbolicGroups_PictureLeaf`, `HyperbolicGroups_PictureMap`, `HyperbolicGroups_PictureMapFurther`, `HyperbolicGroups_PictureOutsideColor`, `HyperbolicGroups_PictureStarGraph`, `HyperbolicGroups_PictureTriangulation`, `HyperbolicGroups_PictureTriangulationEuler`, `HyperbolicGroups_PictureUnderlyingGraph`, `HyperbolicGroups_PlanarEdgeOrdering`, `HyperbolicGroups_PlanarSubpairing`, `HyperbolicGroups_PolygonBoundaryList`, `HyperbolicGroups_PolygonSphere`, `HyperbolicGroups_PolygonTarget`, `HyperbolicGroups_Presentation`, `HyperbolicGroups_PresentationDisk`, `HyperbolicGroups_Random`, `HyperbolicGroups_SetoidGlue`, `HyperbolicGroups_StarVariance`, `HyperbolicGroups_SubpairingCopies`, `HyperbolicGroups_SubpairingGraph`, `HyperbolicGroups_SubpairingTree`, `HyperbolicGroups_TableSelection`, `HyperbolicGroups_TangentCone`, `HyperbolicGroups_TangentRay`, `HyperbolicGroups_Template`, `HyperbolicGroups_TreeCentroid`, `HyperbolicGroups_TreeHull`, `HyperbolicGroups_TreePathHull`, `HyperbolicGroups_VoltageClosedCells`, `HyperbolicGroups_VoltageEdges`, `HyperbolicGroups_WordDisk`, `HyperbolicGroups_WordPicture`, `HyperbolicGroups_WordPictureBase`, `HyperbolicGroups_WordPictureExist`, `IntegralFillings_Geometry_Comparison`, `MatrixMultiplication_Arithmetic_Complexity`, `MatrixMultiplication_Arithmetic_Programs`, `MatrixMultiplication_Model`, `MatrixMultiplication_Tensor_ComplexTensor`, `SpectralBooks_ArithmeticExponent`, `SpectralBooks_AxisSites`, `SpectralBooks_BalancedWords`, `SpectralBooks_BinaryWirePlacement`, `SpectralBooks_Book`, `SpectralBooks_BookCAT0`, `SpectralBooks_BookComparison`, `SpectralBooks_BookCubePrices`, `SpectralBooks_BookIndependence`, `SpectralBooks_BookRank`, `SpectralBooks_Book_BookBlowup`, `SpectralBooks_Book_BookMarginal`, `SpectralBooks_Book_BookNormal`, `SpectralBooks_Book_BookOutward`, `SpectralBooks_Book_BookPriceFlat`, `SpectralBooks_Book_BookTangentLimit`, `SpectralBooks_BorderCircuit`, `SpectralBooks_BorderCircuitShapes`, `SpectralBooks_BorderRank`, `SpectralBooks_CharacteristicAlternative`, `SpectralBooks_ChordGraph_BoundedPatchReplacementWiring`, `SpectralBooks_ChordGraph_ChordGeometry`, `SpectralBooks_ChordGraph_ChordPeeling`, `SpectralBooks_ChordGraph_ChordStraightening`, `SpectralBooks_ChordGraph_ChordWiring`, `SpectralBooks_CompanionProfileScalarExtension`, `SpectralBooks_ContractionPrice`, `SpectralBooks_Coupling`, `SpectralBooks_Crossing`, `SpectralBooks_CrossingShortening`, `SpectralBooks_CrossingTensor`, `SpectralBooks_CrossingWireClass`, `SpectralBooks_Cube`, `SpectralBooks_CubeGrid`, `SpectralBooks_CubeTable_CubeCost`, `SpectralBooks_CubeTable_ManyRelocationPricing`, `SpectralBooks_CurvatureBlowup_Blowup`, `SpectralBooks_DecoratedMaps_DecoratedMapClass`, `SpectralBooks_DimensionLaw`, `SpectralBooks_DivisionExponent`, `SpectralBooks_DivisionModel`, `SpectralBooks_DoubledCubes`, `SpectralBooks_DoubledGridPrices`, `SpectralBooks_DyadicSegment_GeodesicExtensionGrid`, `SpectralBooks_DyadicSegment_GeodesicExtensionTimes`, `SpectralBooks_EndpointTable_Recursion`, `SpectralBooks_Exterior_Exterior`, `SpectralBooks_Exterior_Signs`, `SpectralBooks_FacetChart`, `SpectralBooks_FacetCube`, `SpectralBooks_Fermion_Fermion`, `SpectralBooks_Fermion_FermionBalanced`, `SpectralBooks_Fermion_FermionCutoff`, `SpectralBooks_Fermion_FermionFactor`, `SpectralBooks_Fermion_FermionLaurent`, `SpectralBooks_Fermion_FermionTensor`, `SpectralBooks_Fermion_Fock`, `SpectralBooks_Fermion_Pascal`, `SpectralBooks_Fermion_PascalTriangular`, `SpectralBooks_Fermion_WickApproximation`, `SpectralBooks_Fermion_WickClear`, `SpectralBooks_Fermion_WickContraction`, `SpectralBooks_Fermion_WickDeterminant`, `SpectralBooks_Fermion_WickFields`, `SpectralBooks_Fermion_WickFinite`, `SpectralBooks_Fermion_WickKernel`, `SpectralBooks_Fermion_WickModes`, `SpectralBooks_Fermion_WickNormalMatrix`, `SpectralBooks_Fermion_WickOrder`, `SpectralBooks_Fermion_WickPoles`, `SpectralBooks_Fermion_WickPolynomial`, `SpectralBooks_Fermion_WickResidual`, `SpectralBooks_Fermion_WickReversal`, `SpectralBooks_Fermion_WickReversalEquiv`, `SpectralBooks_Fermion_WickReversalSign`, `SpectralBooks_FiniteMetricModel`, `SpectralBooks_FinitePlaneCriterion`, `SpectralBooks_FinitePriceSpace`, `SpectralBooks_FlatHullEmbedding`, `SpectralBooks_FormalCircuit`, `SpectralBooks_GaussianAbsolute`, `SpectralBooks_GeodesicExtensionTower`, `SpectralBooks_GridCornerPrice`, `SpectralBooks_GridPin_GridPinCost`, `SpectralBooks_GridPin_GridPinFaces`, `SpectralBooks_GridPin_GridPinGeometry`, `SpectralBooks_GridPin_GridPinTables`, `SpectralBooks_GridPin_GridPinUniform`, `SpectralBooks_GridPin_GridPinUniformCover`, `SpectralBooks_GridPlacement`, `SpectralBooks_GridPlacementSum`, `SpectralBooks_GridPlacementWidth`, `SpectralBooks_GridPriceLimit`, `SpectralBooks_GridPrivateWidth`, `SpectralBooks_IncrementFieldTransfer`, `SpectralBooks_IndependentSetCubic_IndependentSetCubic`, `SpectralBooks_IndependentSetCubic_IndependentSetCubicPorts`, `SpectralBooks_IndependentSetCubic_IndependentSetCubicShape`, `SpectralBooks_IndependentSetCubic_IndependentSetSignedPath`, `SpectralBooks_IndependentSetGraph_ChoiceTable`, `SpectralBooks_IndependentSetGraph_IndependentSetIncidence`, `SpectralBooks_IndependentSetGraph_IndependentSetPolynomial`, `SpectralBooks_IndependentSetGraph_IndependentSetSubcubicProjection`, `SpectralBooks_IndependentSetGraph_IndependentSetTours`, `SpectralBooks_IndependentSetGraph_RootedHamiltonian`, `SpectralBooks_IndependentSetGraph_TourMarkerCancellation`, `SpectralBooks_IndependentSetGraph_TourOptions`, `SpectralBooks_IndependentSetGrid_IndependentSetGrid`, `SpectralBooks_IndependentSetHardness`, `SpectralBooks_IndependentSetPadding`, `SpectralBooks_ManyRelocationDepth`, `SpectralBooks_MetricLimitPrice`, `SpectralBooks_MinkowskiSupport`, `SpectralBooks_NatSpectralExponent`, `SpectralBooks_NormPatch`, `SpectralBooks_OldSiteEmbedding`, `SpectralBooks_PermutationControl`, `SpectralBooks_PermutationStretch`, `SpectralBooks_PlanarCertSize_PlanarCertificateSize`, `SpectralBooks_PlanarCertSize_PlanarLabelFields`, `SpectralBooks_PlanarFace_PlanarFaceCertificate`, `SpectralBooks_PlanarPatch_PlanarPatchCertificates`, `SpectralBooks_PlanarPatch_PlanarPatchLocality`, `SpectralBooks_PlanarPatch_PlanarPatchPartition`, `SpectralBooks_PlanarPatch_PlanarPatchPrune`, `SpectralBooks_PlanarPatch_PlanarPatchPruneAlgebra`, `SpectralBooks_PlanarPatch_PlanarPatchRounds`, `SpectralBooks_PlanarPatch_PlanarPatchTree`, `SpectralBooks_PlanarPatch_PlanarPatchTreeTables`, `SpectralBooks_PlanarPatch_PlanarPortParents`, `SpectralBooks_PlanarPatch_PlanarSeparatorCharge`, `SpectralBooks_PlanarPatch_PlanarTreeNames`, `SpectralBooks_PlaneGridContradiction`, `SpectralBooks_PolynomialOverhead`, `SpectralBooks_PortGraph_MapType`, `SpectralBooks_PortGraph_PlanarNumberedRotation`, `SpectralBooks_PortGraph_PlanarPortEuler`, `SpectralBooks_PortGraph_PlanarPortRotation`, `SpectralBooks_PortGraph_PlanarPortViews`, `SpectralBooks_PortGraph_PortPinning`, `SpectralBooks_PortGraph_RootedMap`, `SpectralBooks_PortGraph_RootedMapRelabel`, `SpectralBooks_PortNetwork`, `SpectralBooks_PortWiring`, `SpectralBooks_ProfileAmplification`, `SpectralBooks_ProfileBroadcast`, `SpectralBooks_ProfileNetworkGrouping`, `SpectralBooks_ProfileNetworkProduct`, `SpectralBooks_ProfileShortening`, `SpectralBooks_ProfileWireCost`, `SpectralBooks_Rank`, `SpectralBooks_RawLogPrice`, `SpectralBooks_RawPriceTransport`, `SpectralBooks_ScalarRestriction`, `SpectralBooks_Scaling`, `SpectralBooks_ShiftedCrossing_ShortenTensor`, `SpectralBooks_SiteRestrictionBridge`, `SpectralBooks_SiteTensor_DiagonalEmbedding`, `SpectralBooks_SiteTensor_TensorGrouping`, `SpectralBooks_SpectralCrossingShortening`, `SpectralBooks_SpectralDiagonal`, `SpectralBooks_SpectralPoint`, `SpectralBooks_StretchProducts`, `SpectralBooks_StrictComparison`, `SpectralBooks_SubsetPriceOrdinary`, `SpectralBooks_TriangleWidth`, `SpectralBooks_TrivialSlots`, `SpectralBooks_UniformDecorations_UniformDecorations`, `SpectralBooks_Width`, `SpectralBooks_WidthLimit`, `SpectralBooks_WireCutRank`, `SpectralBooks_WireEvaluation`, `SpectralBooks_WireSymmetry`, `SpectralBooks_WireTransport`, `SpectralBooks_WordPermutations`, `VPVNP_BooleanTranscript`, `VPVNP_CNFNormalization`, `VPVNP_ChoiceWitness`, `VPVNP_CircuitComposition`, `VPVNP_CircuitDescent`, `VPVNP_CircuitSize`, `VPVNP_Circuits`, `VPVNP_Classes`, `VPVNP_CompleteFieldDescent`, `VPVNP_ExactOneClauses`, `VPVNP_ExactOneFirst`, `VPVNP_ExactOneOccurrences`, `VPVNP_ExactOnePadding`, `VPVNP_ExactOneSize`, `VPVNP_ExactOneSolutions`, `VPVNP_ExactOneWeights`, `VPVNP_GadgetPorts`, `VPVNP_HCForward`, `VPVNP_HCForwardSpanning`, `VPVNP_HCGadgetSpanning`, `VPVNP_HCReadback`, `VPVNP_HCWeighted`, `VPVNP_Hamiltonian`, `VPVNP_HamiltonianGadget`, `VPVNP_HardnessCNF`, `VPVNP_HardnessWeights`, `VPVNP_MatchClauses`, `VPVNP_PairedFamily`, `VPVNP_PermanentClauseChoices`, `VPVNP_PermanentCoefficient`, `VPVNP_PermanentDirect`, `VPVNP_PermanentEquality`, `VPVNP_PermanentExpandedTerm`, `VPVNP_PermanentGraph`, `VPVNP_PermanentPadding`, `VPVNP_PermanentRings`, `VPVNP_UniversalMachine`, `VPVNP_VerifierMachineCell`, `VPVNP_VerifierMachineCook`, `VPVNP_VerifierMachineDecodeCanonical`, `VPVNP_VerifierMachineDecodeFinish`, `VPVNP_VerifierMachineDecodeLanguage`, `VPVNP_VerifierMachineDecodeMatch`, `VPVNP_VerifierMachineDecodeNetwork`, `VPVNP_VerifierMachineDecodeRows`, `VPVNP_VerifierMachineDecodeWire`, `VPVNP_VerifierMachineInitial`, `VPVNP_VerifierMachineIteration`, `VPVNP_VerifierMachineNetwork`, `VPVNP_VerifierMachineRegisters`, `VPVNP_VerifierMachineRowCount`, `VPVNP_VerifierMachineSelector`, `VPVNP_VerifierMachineSimulation`, `VPVNP_VerifierMachineSplice`.
--
--   **Imports.** It imports the published bundle `Def_OAIQ556S000`.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ683EF002`; the statements `OAI.Computability.BorderVNP.ProvedStretch.profile_q683`, `OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.catZero_q683`, `OAI.LinearAlgebra.SpectralBooks.exists_book_prices_of_doubled_cubes_q683`, `OAI.LinearAlgebra.SpectralBooks.exists_jointly_convex_spectral_plane_q683` and `OAI.LinearAlgebra.SpectralBooks.hasProfileShortening_of_tree_q683`.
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
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MonoidAlgebra.Basic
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
import Mathlib.Algebra.Polynomial.AlgebraMap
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
import Mathlib.Analysis.InnerProductSpace.Continuous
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
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Init
import Mathlib.LinearAlgebra.AffineSpace.Slope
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
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.Away.Basic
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
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.UnitInterval
import Std
import Definitions.hex_3b.hex_58.Def_OAIQ556S000

section
-- module Solutions.OAIQ683EF.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ683EF.AffineBernstein_SphereIsometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff ENNReal
namespace AffineBernstein
open intervalIntegral
open scoped Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def linearIsometrySphereHomeomorph (f : E ≃ₗᵢ[ℝ] F) :
    Metric.sphere (0:E) 1 ≃ₜ Metric.sphere (0:F) 1 :=
  f.toHomeomorph.sets (by ext x; simp)

@[simp] lemma linearIsometrySphereHomeomorph_coe (f : E ≃ₗᵢ[ℝ] F)
    (e : Metric.sphere (0:E) 1) :
    ((linearIsometrySphereHomeomorph f e : Metric.sphere (0:F) 1) : F) = f e := rfl

end AffineBernstein
end

end OAI
end

section
-- module Solutions.OAIQ683EF.BinPacking_Reductions_Target
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace BinPackingGames.Foundations.Target

structure Literal («variables» : Nat) where
  variableIndex : Fin «variables»
  positive : Bool
  deriving DecidableEq

abbrev Clause («variables» : Nat) := Vector (Literal «variables») 3

structure Formula where
  «variables» : Nat
  clauses : List (Clause «variables»)

end BinPackingGames.Foundations.Target

end OAI
end

section
-- module Solutions.OAIQ683EF.BinPacking_PCP_BinaryFormula
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace BinPackingGames.Foundations.PCP

open Target

structure ClauseAnswer where
  first : Bool
  second : Bool
  third : Bool
  deriving DecidableEq

inductive Slot where
  | first
  | second
  | third
  deriving DecidableEq

def answerAt (answer : ClauseAnswer) : Slot → Bool
  | .first => answer.first
  | .second => answer.second
  | .third => answer.third

def nameAt {n : Nat} (clause : Clause n) : Slot → Fin n
  | .first => clause[0].variableIndex
  | .second => clause[1].variableIndex
  | .third => clause[2].variableIndex

def literalValue (positive value : Bool) : Bool :=
  if positive then value else !value

def localSatisfies {n : Nat} (clause : Clause n) (answer : ClauseAnswer) : Bool :=
  (literalValue clause[0].positive answer.first ||
   literalValue clause[1].positive answer.second) ||
   literalValue clause[2].positive answer.third

def clauseAt (formula : Formula) (index : Fin formula.clauses.length) :
    Clause formula.variables := formula.clauses[index.val]

abbrev RandomEvent (formula : Formula) := Fin formula.clauses.length × Slot

end BinPackingGames.Foundations.PCP

end OAI
end

section
-- module Solutions.OAIQ683EF.BinPacking_PCP_CloudRounding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace BinPackingGames.Foundations.PCP.PoweringWalks

structure PortGraph (V D : Type*) where
  rot : (V × D) ≃ (V × D)
  rot_involutive : Function.Involutive rot

abbrev Walk (V D : Type*) (t : Nat) := V × (Fin t → D)

variable {V D : Type*}

def next (G : PortGraph V D) (v : V) (d : D) : V := (G.rot (v, d)).1

def walkEnd (G : PortGraph V D) : V → List D → V
  | v, [] => v
  | v, d :: ds => walkEnd G (next G v d) ds

@[simp] theorem walkEnd_nil (G : PortGraph V D) (v : V) : walkEnd G v [] = v := rfl

@[simp] theorem walkEnd_cons (G : PortGraph V D) (v : V) (d : D) (ds : List D) :
    walkEnd G v (d :: ds) = walkEnd G (next G v d) ds := rfl

def splitHead (V D : Type*) (n : Nat) :
    Walk V D (n + 1) ≃ ((V × D) × (Fin n → D)) where
  toFun w := ((w.1, w.2 0), fun j => w.2 j.succ)
  invFun z := (z.1.1, Fin.cases z.1.2 z.2)
  left_inv w := by
    apply Prod.ext
    · rfl
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  right_inv z := rfl

def rotateHead (G : PortGraph V D) (n : Nat) : Walk V D (n + 1) ≃ Walk V D (n + 1) :=
  (splitHead V D n).trans
    ((Equiv.prodCongr G.rot (Equiv.refl (Fin n → D))).trans (splitHead V D n).symm)

@[simp] theorem rotateHead_vertex (G : PortGraph V D) (n : Nat) (w : Walk V D (n + 1)) :
    (rotateHead G n w).1 = next G w.1 (w.2 0) := rfl

@[simp] theorem rotateHead_zero (G : PortGraph V D) (n : Nat) (w : Walk V D (n + 1)) :
    (rotateHead G n w).2 0 = (G.rot (w.1, w.2 0)).2 := rfl

@[simp] theorem rotateHead_succ (G : PortGraph V D) (n : Nat)
    (w : Walk V D (n + 1)) (j : Fin n) :
    (rotateHead G n w).2 j.succ = w.2 j.succ := rfl

end BinPackingGames.Foundations.PCP.PoweringWalks

namespace BinPackingGames.Foundations.PCP

structure ConstraintGraph (V E A : Type*) where
  reverse : E ≃ E
  reverse_involutive : Function.Involutive reverse
  tail : E → V
  accepts : E → A → A → Bool
  reverse_accepts : ∀ e a b, accepts (reverse e) b a = accepts e a b

namespace ConstraintGraph

variable {V E A : Type*}

def head (G : ConstraintGraph V E A) (e : E) : V := G.tail (G.reverse e)

@[simp] theorem head_reverse (G : ConstraintGraph V E A) (e : E) :
    G.head (G.reverse e) = G.tail e := by
  simp only [head, G.reverse_involutive e]

def edgeSatisfied (G : ConstraintGraph V E A) (labeling : V → A) (e : E) : Bool :=
  G.accepts e (labeling (G.tail e)) (labeling (G.head e))

@[simp] theorem edgeSatisfied_reverse (G : ConstraintGraph V E A)
    (labeling : V → A) (e : E) :
    G.edgeSatisfied labeling (G.reverse e) = G.edgeSatisfied labeling e := by
  simpa only [edgeSatisfied, head, G.reverse_involutive e] using
    G.reverse_accepts e (labeling (G.tail e)) (labeling (G.tail (G.reverse e)))

end ConstraintGraph

end BinPackingGames.Foundations.PCP

section

open scoped BigOperators

namespace BinPackingGames.Foundations.PCP.DegreeReplacement

open PoweringWalks

variable {V E A D : Type*}

abbrev Cloud (G : ConstraintGraph V E A) (v : V) := {e : E // G.tail e = v}

def cloudIndexEquiv (G : ConstraintGraph V E A) :
    (E × D) ≃ (Σ v : V, Cloud G v × D) where
  toFun p := ⟨G.tail p.1, (⟨p.1, rfl⟩, p.2)⟩
  invFun p := (p.2.1.val, p.2.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v, ⟨⟨e, he⟩, d⟩⟩
    cases he
    rfl

def cloudRotation (G : ConstraintGraph V E A)
    (H : ∀ v, PortGraph (Cloud G v) D) :
    (Σ v : V, Cloud G v × D) ≃ (Σ v : V, Cloud G v × D) :=
  Equiv.sigmaCongrRight (fun v => (H v).rot)

theorem cloudRotation_involutive (G : ConstraintGraph V E A)
    (H : ∀ v, PortGraph (Cloud G v) D) :
    Function.Involutive (cloudRotation G H) := by
  rintro ⟨v, p⟩
  change (⟨v, (H v).rot ((H v).rot p)⟩ : Σ v : V, Cloud G v × D) = ⟨v, p⟩
  rw [(H v).rot_involutive p]

def innerRotation (G : ConstraintGraph V E A)
    (H : ∀ v, PortGraph (Cloud G v) D) : (E × D) ≃ (E × D) :=
  ((cloudIndexEquiv G).trans (cloudRotation G H)).trans (cloudIndexEquiv G).symm

theorem innerRotation_involutive (G : ConstraintGraph V E A)
    (H : ∀ v, PortGraph (Cloud G v) D) :
    Function.Involutive (innerRotation G H) := by
  intro p
  apply (cloudIndexEquiv G).injective
  simp only [innerRotation, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact cloudRotation_involutive G H _

def replacementStep (G : ConstraintGraph V E A)
    (H : ∀ v, PortGraph (Cloud G v) D) : E × (D ⊕ Unit) → E × (D ⊕ Unit)
  | (e, Sum.inl d) =>
      let p := innerRotation G H (e, d)
      (p.1, Sum.inl p.2)
  | (e, Sum.inr u) => (G.reverse e, Sum.inr u)

theorem replacementStep_involutive (G : ConstraintGraph V E A)
    (H : ∀ v, PortGraph (Cloud G v) D) :
    Function.Involutive (replacementStep G H) := by
  rintro ⟨e, p⟩
  rcases p with d | u
  · change ((innerRotation G H (innerRotation G H (e, d))).1,
        (Sum.inl ((innerRotation G H (innerRotation G H (e, d))).2) : D ⊕ Unit)) =
      (e, Sum.inl d)
    rw [innerRotation_involutive G H (e, d)]
  · change (G.reverse (G.reverse e), (Sum.inr u : D ⊕ Unit)) = (e, Sum.inr u)
    rw [G.reverse_involutive e]

def replacementPortGraph (G : ConstraintGraph V E A)
    (H : ∀ v, PortGraph (Cloud G v) D) : PortGraph E (D ⊕ Unit) where
  rot :=
    { toFun := replacementStep G H
      invFun := replacementStep G H
      left_inv := replacementStep_involutive G H
      right_inv := replacementStep_involutive G H }
  rot_involutive := replacementStep_involutive G H

def replacementGraph [DecidableEq A] (G : ConstraintGraph V E A)
    (H : ∀ v, PortGraph (Cloud G v) D) :
    ConstraintGraph E (E × (D ⊕ Unit)) A where
  reverse := (replacementPortGraph G H).rot
  reverse_involutive := (replacementPortGraph G H).rot_involutive
  tail := Prod.fst
  accepts p a b := match p.2 with
    | Sum.inl _ => decide (a = b)
    | Sum.inr _ => G.accepts p.1 a b
  reverse_accepts := by
    rintro ⟨e, p⟩ a b
    rcases p with d | u
    · change decide (b = a) = decide (a = b)
      simp [eq_comm]
    · exact G.reverse_accepts e a b

def liftLabel (G : ConstraintGraph V E A) (labeling : V → A) : E → A :=
  fun e => labeling (G.tail e)

@[simp] theorem replacement_satisfied_inr [DecidableEq A]
    (G : ConstraintGraph V E A) (H : ∀ v, PortGraph (Cloud G v) D)
    (labeling : V → A) (e : E) (u : Unit) :
    (replacementGraph G H).edgeSatisfied (liftLabel G labeling) (e, Sum.inr u) =
      G.edgeSatisfied labeling e := rfl

abbrev PaddedDart (_G : ConstraintGraph V E A) (dummy : V → Type*) :=
  E ⊕ (Σ v : V, dummy v)

def paddedOwner (G : ConstraintGraph V E A) (dummy : V → Type*) :
    PaddedDart G dummy → V
  | Sum.inl e => G.tail e
  | Sum.inr z => z.1

def paddedReverse (G : ConstraintGraph V E A) (dummy : V → Type*) :
    PaddedDart G dummy ≃ PaddedDart G dummy :=
  Equiv.sumCongr G.reverse (Equiv.refl (Σ v : V, dummy v))

theorem paddedReverse_involutive (G : ConstraintGraph V E A) (dummy : V → Type*) :
    Function.Involutive (paddedReverse G dummy) := by
  intro z
  cases z with
  | inl e =>
    change (Sum.inl (G.reverse (G.reverse e)) : PaddedDart G dummy) = Sum.inl e
    rw [G.reverse_involutive e]
  | inr z => rfl

def paddedGraph (G : ConstraintGraph V E A) (dummy : V → Type*) :
    ConstraintGraph V (PaddedDart G dummy) A where
  reverse := paddedReverse G dummy
  reverse_involutive := paddedReverse_involutive G dummy
  tail := paddedOwner G dummy
  accepts e a b := match e with
    | Sum.inl e => G.accepts e a b
    | Sum.inr _ => true
  reverse_accepts := by
    intro e a b
    cases e with
    | inl e => exact G.reverse_accepts e a b
    | inr z => rfl

@[simp] theorem padded_satisfied_inl (G : ConstraintGraph V E A)
    (dummy : V → Type*) (labeling : V → A) (e : E) :
    (paddedGraph G dummy).edgeSatisfied labeling (Sum.inl e) =
      G.edgeSatisfied labeling e := rfl

@[simp] theorem padded_satisfied_inr (G : ConstraintGraph V E A)
    (dummy : V → Type*) (labeling : V → A) (z : Σ v : V, dummy v) :
    (paddedGraph G dummy).edgeSatisfied labeling (Sum.inr z) = true := rfl

end BinPackingGames.Foundations.PCP.DegreeReplacement

end

namespace BinPackingGames.Foundations.PCP.CloudRounding

open scoped BigOperators

section GraphRounding

open DegreeReplacement PoweringWalks

variable {V E A D : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype D]
variable [DecidableEq V] [DecidableEq E] [DecidableEq A]

omit [Fintype V] [Fintype E] [Fintype A] [Fintype D] [DecidableEq V] [DecidableEq E] in
@[simp] theorem copied_satisfied_inl (G : ConstraintGraph V E A)
    (H : ∀ v, PortGraph (Cloud G v) D) (ell : E → A) (e : E) (d : D) :
    (replacementGraph G H).edgeSatisfied ell (e, Sum.inl d) =
      decide (ell e = ell (innerRotation G H (e, d)).1) := rfl

omit [Fintype V] [Fintype E] [Fintype A] [Fintype D] [DecidableEq V] [DecidableEq E] in
@[simp] theorem copied_satisfied_inr (G : ConstraintGraph V E A)
    (H : ∀ v, PortGraph (Cloud G v) D) (ell : E → A) (e : E) (u : Unit) :
    (replacementGraph G H).edgeSatisfied ell (e, Sum.inr u) =
      G.accepts e (ell e) (ell (G.reverse e)) := rfl

end GraphRounding

end BinPackingGames.Foundations.PCP.CloudRounding

end OAI
end

section
-- module Solutions.OAIQ683EF.BinPacking_PCP_AlphabetRetraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace BinPackingGames.Foundations.PCP.QueryIncidence

abbrev Label (q : Nat) := Fin q → Bool

end BinPackingGames.Foundations.PCP.QueryIncidence

namespace BinPackingGames.Foundations.PCP.InitialGraph

open Target

abbrev Label := Bool × Bool × Bool
abbrev Vertex (F : Formula) := (Fin F.variables ⊕ Fin F.clauses.length) ⊕ Unit
abbrev Dart (F : Formula) := (RandomEvent F × Bool) ⊕ Unit

def variableVertex (F : Formula) (v : Fin F.variables) : Vertex F := .inl (.inl v)
def clauseVertex (F : Formula) (i : Fin F.clauses.length) : Vertex F := .inl (.inr i)
def dummyVertex (F : Formula) : Vertex F := .inr ()

instance vertexNonempty (F : Formula) : Nonempty (Vertex F) := ⟨dummyVertex F⟩

def reverse (F : Formula) : Dart F → Dart F
  | .inl (event, orientation) => .inl (event, !orientation)
  | .inr _ => .inr ()

theorem reverse_involutive (F : Formula) : Function.Involutive (reverse F) := by
  intro d
  cases d with
  | inl pair => rcases pair with ⟨e, b⟩; cases b <;> rfl
  | inr u => cases u; rfl

def reverseEquiv (F : Formula) : Dart F ≃ Dart F where
  toFun := reverse F
  invFun := reverse F
  left_inv := reverse_involutive F
  right_inv := reverse_involutive F

def tail (F : Formula) : Dart F → Vertex F
  | .inl (event, false) => clauseVertex F event.1
  | .inl (event, true) => variableVertex F (nameAt (clauseAt F event.1) event.2)
  | .inr _ => dummyVertex F

def toClauseAnswer (label : Label) : ClauseAnswer := ⟨label.1, label.2.1, label.2.2⟩

def variableValid (label : Label) : Bool :=
  decide (label.2.1 = false ∧ label.2.2 = false)

def incidenceAccept (F : Formula) (event : RandomEvent F)
    (clauseLabel variableAnswer : Label) : Bool :=
  variableValid variableAnswer &&
    (localSatisfies (clauseAt F event.1) (toClauseAnswer clauseLabel) &&
      decide (answerAt (toClauseAnswer clauseLabel) event.2 = variableAnswer.1))

def predicate (F : Formula) : Dart F → Label → Label → Bool
  | .inl (event, false), a, b => incidenceAccept F event a b
  | .inl (event, true), a, b => incidenceAccept F event b a
  | .inr _, _, _ => true

def raw (F : Formula) : ConstraintGraph (Vertex F) (Dart F) Label where
  reverse := reverseEquiv F
  reverse_involutive := reverse_involutive F
  tail := tail F
  accepts := predicate F
  reverse_accepts := by
    intro d a b
    cases d with
    | inl pair => rcases pair with ⟨event, orientation⟩; cases orientation <;> rfl
    | inr u => rfl

end BinPackingGames.Foundations.PCP.InitialGraph

namespace BinPackingGames.Foundations.PCP.AlphabetRetraction

variable {V E A B : Type*}

def pullback (G : ConstraintGraph V E A) (decode : B → A) : ConstraintGraph V E B where
  reverse := G.reverse
  reverse_involutive := G.reverse_involutive
  tail := G.tail
  accepts := fun e b c => G.accepts e (decode b) (decode c)
  reverse_accepts := fun e b c => G.reverse_accepts e (decode b) (decode c)

abbrev Label64 := QueryIncidence.Label 6

def decode64 (label : Label64) : InitialGraph.Label := (label 0, label 1, label 2)

end BinPackingGames.Foundations.PCP.AlphabetRetraction

end OAI
end

section
-- module Solutions.OAIQ683EF.BinPacking_Reductions_BinaryCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace BinPackingGames.Integration.BinaryCoordinates

abbrev Coordinates (n : Nat) := Fin n → Bool

def pack : {n : Nat} → Coordinates n → BitVec n
  | 0, _ => 0
  | _ + 1, f => BitVec.concat (pack (fun i => f i.succ)) (f 0)

def unpack {n : Nat} (v : BitVec n) : Coordinates n :=
  fun i => v.getLsbD i.val

theorem pack_get {n : Nat} (f : Coordinates n) (i : Fin n) :
    (pack f).getLsbD i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact BitVec.getLsbD_concat_zero
    · exact (BitVec.getLsbD_concat_succ).trans (ih (fun j => f j.succ) j)

theorem unpack_pack {n : Nat} (f : Coordinates n) : unpack (pack f) = f := by
  funext i
  exact pack_get f i

theorem pack_unpack {n : Nat} (v : BitVec n) : pack (unpack v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact pack_get (unpack v) ⟨i, hi⟩

end BinPackingGames.Integration.BinaryCoordinates

end OAI
end

section
-- module Solutions.OAIQ683EF.BinPacking_PCP_RawInitialPredicate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace BinPackingGames.Foundations.PCP.GraphTables

abbrev Label := Fin 64
abbrev RelationTable := Vector Bool 4096

def relationIndex : Label × Label ≃ Fin 4096 := finProdFinEquiv

def relationAt (table : RelationTable) (a b : Label) : Bool :=
  table[relationIndex (a, b)]

def relationOf (predicate : Label → Label → Bool) : RelationTable :=
  Vector.ofFn (fun i => predicate (relationIndex.symm i).1 (relationIndex.symm i).2)

@[simp] theorem relationAt_relationOf (predicate : Label → Label → Bool) (a b : Label) :
    relationAt (relationOf predicate) a b = predicate a b := by
  simp [relationAt, relationOf]

structure DartRow (vertices darts : Nat) where
  tail : Fin vertices
  reverseIndex : Fin darts
  relation : RelationTable

abbrev Rows (vertices darts : Nat) := Vector (DartRow vertices darts) darts

def reverseAt {n m : Nat} (rows : Rows n m) (e : Fin m) : Fin m :=
  rows[e].reverseIndex

def acceptsAt {n m : Nat} (rows : Rows n m) (e : Fin m) (a b : Label) : Bool :=
  relationAt rows[e].relation a b

def Valid {n m : Nat} (rows : Rows n m) : Prop :=
  (∀ e, reverseAt rows (reverseAt rows e) = e) ∧
  (∀ e a b, acceptsAt rows (reverseAt rows e) b a = acceptsAt rows e a b)

instance instDecidableValid {n m : Nat} (rows : Rows n m) : Decidable (Valid rows) := by
  unfold Valid
  infer_instance

structure Table where
  vertices : Nat
  darts : Nat
  rows : Rows vertices darts
  valid : Valid rows

def semantics (table : Table) : ConstraintGraph (Fin table.vertices) (Fin table.darts) Label where
  reverse :=
    { toFun := reverseAt table.rows
      invFun := reverseAt table.rows
      left_inv := table.valid.1
      right_inv := table.valid.1 }
  reverse_involutive := table.valid.1
  tail e := table.rows[e].tail
  accepts := acceptsAt table.rows
  reverse_accepts := table.valid.2

@[simp] theorem semantics_reverse (table : Table) (e : Fin table.darts) :
    (semantics table).reverse e = table.rows[e].reverseIndex := rfl

@[simp] theorem semantics_tail (table : Table) (e : Fin table.darts) :
    (semantics table).tail e = table.rows[e].tail := rfl

@[simp] theorem semantics_accepts (table : Table) (e : Fin table.darts) (a b : Label) :
    (semantics table).accepts e a b = relationAt table.rows[e].relation a b := rfl

def graphRows {n m : Nat} (G : ConstraintGraph (Fin n) (Fin m) Label) : Rows n m :=
  Vector.ofFn (fun e => ⟨G.tail e, G.reverse e, relationOf (G.accepts e)⟩)

@[simp] theorem reverseAt_graphRows {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) Label) (e : Fin m) :
    reverseAt (graphRows G) e = G.reverse e := by
  simp [reverseAt, graphRows]

@[simp] theorem acceptsAt_graphRows {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) Label) (e : Fin m) (a b : Label) :
    acceptsAt (graphRows G) e a b = G.accepts e a b := by
  simp [acceptsAt, graphRows]

theorem graphRows_valid {n m : Nat} (G : ConstraintGraph (Fin n) (Fin m) Label) :
    Valid (graphRows G) := by
  constructor
  · intro e
    simpa using G.reverse_involutive e
  · intro e a b
    simpa using G.reverse_accepts e a b

def ofGraph {n m : Nat} (G : ConstraintGraph (Fin n) (Fin m) Label) : Table :=
  ⟨n, m, graphRows G, graphRows_valid G⟩

@[simp] theorem semantics_ofGraph_reverse {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) Label) (e : Fin m) :
    (semantics (ofGraph G)).reverse e = G.reverse e := by
  exact reverseAt_graphRows G e

@[simp] theorem semantics_ofGraph_tail {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) Label) (e : Fin m) :
    (semantics (ofGraph G)).tail e = G.tail e := by
  change (graphRows G)[e.val].tail = G.tail e
  simp only [graphRows, Vector.getElem_ofFn]

@[simp] theorem semantics_ofGraph_accepts {n m : Nat}
    (G : ConstraintGraph (Fin n) (Fin m) Label) (e : Fin m) (a b : Label) :
    (semantics (ofGraph G)).accepts e a b = G.accepts e a b := by
  exact acceptsAt_graphRows G e a b

def enumeratedGraph {V E A : Type*} {n m : Nat} (G : ConstraintGraph V E A)
    (vertexOrder : V ≃ Fin n) (dartOrder : E ≃ Fin m) (labelOrder : A ≃ Label) :
    ConstraintGraph (Fin n) (Fin m) Label where
  reverse := (dartOrder.symm.trans G.reverse).trans dartOrder
  reverse_involutive e := by
    change dartOrder (G.reverse (dartOrder.symm
      (dartOrder (G.reverse (dartOrder.symm e))))) = e
    rw [dartOrder.symm_apply_apply, G.reverse_involutive, dartOrder.apply_symm_apply]
  tail e := vertexOrder (G.tail (dartOrder.symm e))
  accepts e a b := G.accepts (dartOrder.symm e) (labelOrder.symm a) (labelOrder.symm b)
  reverse_accepts e a b := by
    change G.accepts (dartOrder.symm (dartOrder (G.reverse (dartOrder.symm e))))
      (labelOrder.symm b) (labelOrder.symm a) = _
    rw [dartOrder.symm_apply_apply]
    exact G.reverse_accepts _ _ _

def ofEnumeratedGraph {V E A : Type*} {n m : Nat} (G : ConstraintGraph V E A)
    (vertexOrder : V ≃ Fin n) (dartOrder : E ≃ Fin m) (labelOrder : A ≃ Label) : Table :=
  ofGraph (enumeratedGraph G vertexOrder dartOrder labelOrder)

end BinPackingGames.Foundations.PCP.GraphTables

namespace BinPackingGames.Foundations.PCP.PortTables

open PoweringWalks

abbrev Label := GraphTables.Label

def rowIndex (vertices ports : Nat) :
    Fin vertices × Fin ports ≃ Fin (vertices * ports) := finProdFinEquiv

@[simp] theorem rowIndex_val (n d : Nat) (e : Fin n × Fin d) :
    (rowIndex n d e).val = e.2.val + d * e.1.val := rfl

structure Table (vertices ports : Nat) where
  reverseIndex : Vector (Fin (vertices * ports)) (vertices * ports)
  relations : Vector GraphTables.RelationTable (vertices * ports)
  involutive : Function.Involutive
    (fun i : Fin (vertices * ports) => reverseIndex[i])
  transpose : ∀ (i : Fin (vertices * ports)) (a b : Label),
    GraphTables.relationAt relations[reverseIndex[i]] b a =
      GraphTables.relationAt relations[i] a b

variable {n d : Nat}

def rotation (table : Table n d) (e : Fin n × Fin d) : Fin n × Fin d :=
  (rowIndex n d).symm table.reverseIndex[rowIndex n d e]

def accepts (table : Table n d) (e : Fin n × Fin d) (a b : Label) : Bool :=
  GraphTables.relationAt table.relations[rowIndex n d e] a b

@[simp] theorem rowIndex_rotation (table : Table n d) (e : Fin n × Fin d) :
    rowIndex n d (rotation table e) = table.reverseIndex[rowIndex n d e] := by
  exact (rowIndex n d).apply_symm_apply _

theorem rotation_involutive (table : Table n d) : Function.Involutive (rotation table) := by
  intro e
  simp only [rotation, Equiv.apply_symm_apply]
  exact (congrArg (rowIndex n d).symm (table.involutive (rowIndex n d e))).trans
    ((rowIndex n d).symm_apply_apply e)

theorem accepts_rotation (table : Table n d) (e : Fin n × Fin d) (a b : Label) :
    accepts table (rotation table e) b a = accepts table e a b := by
  simpa only [accepts, rowIndex_rotation] using table.transpose (rowIndex n d e) a b

def portGraph (table : Table n d) : PortGraph (Fin n) (Fin d) where
  rot :=
    { toFun := rotation table
      invFun := rotation table
      left_inv := rotation_involutive table
      right_inv := rotation_involutive table }
  rot_involutive := rotation_involutive table

@[simp] theorem portGraph_rot (table : Table n d) (e : Fin n × Fin d) :
    (portGraph table).rot e = rotation table e := rfl

def baseGraph (table : Table n d) : ConstraintGraph (Fin n) (Fin n × Fin d) Label where
  reverse := (portGraph table).rot
  reverse_involutive := rotation_involutive table
  tail := Prod.fst
  accepts := accepts table
  reverse_accepts := accepts_rotation table

@[simp] theorem baseGraph_reverse (table : Table n d) (e : Fin n × Fin d) :
    (baseGraph table).reverse e = rotation table e := rfl

@[simp] theorem baseGraph_tail (table : Table n d) (e : Fin n × Fin d) :
    (baseGraph table).tail e = e.1 := rfl

@[simp] theorem baseGraph_head (table : Table n d) (e : Fin n × Fin d) :
    (baseGraph table).head e = (rotation table e).1 := rfl

@[simp] theorem baseGraph_accepts (table : Table n d) (e : Fin n × Fin d) (a b : Label) :
    (baseGraph table).accepts e a b = accepts table e a b := rfl

end BinPackingGames.Foundations.PCP.PortTables

namespace BinPackingGames.Foundations.PCP.RawInitialTables

open Target GraphTables

def unitOrder : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := by fin_cases i; rfl

def slotOrder : Slot ≃ Fin 3 where
  toFun
    | .first => 0
    | .second => 1
    | .third => 2
  invFun i := if i = 0 then .first else if i = 1 then .second else .third
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

def binaryOrder (n : Nat) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun bits := (BinPackingGames.Integration.BinaryCoordinates.pack bits).toFin
  invFun index := BinPackingGames.Integration.BinaryCoordinates.unpack (BitVec.ofFin index)
  left_inv bits := BinPackingGames.Integration.BinaryCoordinates.unpack_pack bits
  right_inv index := by
    change (BinPackingGames.Integration.BinaryCoordinates.pack
      (BinPackingGames.Integration.BinaryCoordinates.unpack (BitVec.ofFin index))).toFin = index
    rw [BinPackingGames.Integration.BinaryCoordinates.pack_unpack]

def labelOrder : AlphabetRetraction.Label64 ≃ GraphTables.Label := binaryOrder 6

def vertexOrder (F : Formula) :
    InitialGraph.Vertex F ≃ Fin (F.variables + F.clauses.length + 1) :=
  ((finSumFinEquiv.sumCongr unitOrder).trans finSumFinEquiv)

def eventOrder (F : Formula) : RandomEvent F ≃ Fin (F.clauses.length * 3) :=
  ((Equiv.refl (Fin F.clauses.length)).prodCongr slotOrder).trans finProdFinEquiv

def dartOrder (F : Formula) : InitialGraph.Dart F ≃ Fin (6 * F.clauses.length + 1) :=
  (((((eventOrder F).prodCongr finTwoEquiv.symm).trans finProdFinEquiv).sumCongr
    unitOrder).trans finSumFinEquiv).trans (finCongr (by omega))

def raw64 (F : Formula) : ConstraintGraph (InitialGraph.Vertex F)
    (InitialGraph.Dart F) AlphabetRetraction.Label64 :=
  AlphabetRetraction.pullback (InitialGraph.raw F) AlphabetRetraction.decode64

def table (F : Formula) : GraphTables.Table :=
  GraphTables.ofEnumeratedGraph (raw64 F) (vertexOrder F) (dartOrder F) labelOrder

@[simp] theorem table_vertices (F : Formula) :
    (table F).vertices = F.variables + F.clauses.length + 1 := rfl

@[simp] theorem table_darts (F : Formula) : (table F).darts = 6 * F.clauses.length + 1 := rfl

end BinPackingGames.Foundations.PCP.RawInitialTables

end OAI
end

section
-- module Solutions.OAIQ683EF.BinPacking_Computation_PoweringMachineRow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace BinPackingGames.Foundations.Complexity.Runtime

@[simp] theorem haltedOutputLength (tm : Turing.FinTM2) (output : List (tm.Γ tm.k₁)) :
    ((Turing.haltList tm output).stk tm.k₁).length = output.length := by
  simp [Turing.haltList]

end BinPackingGames.Foundations.Complexity.Runtime

end OAI
end

section
-- module Solutions.OAIQ683EF.BinPacking_CookLevin_ConfigIndex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

variable {Γ : Type*}

abbrev Cells (Γ : Type*) (S : Nat) := Fin S → Option Γ

def encode (S : Nat) (xs : List Γ) : Cells Γ S := fun i => xs[i.val]?

@[simp] theorem encode_apply (S : Nat) (xs : List Γ) (i : Fin S) :
    encode S xs i = xs[i.val]? := rfl

@[simp] theorem encode_nil (S : Nat) : encode S ([] : List Γ) = fun _ => none := by
  funext i
  simp [encode]

end BinPackingGames.Foundations.Complexity.CookLevin.StackEncoding

namespace BinPackingGames.Foundations.Complexity.CookLevin

open Target

inductive Gate where
  | const (value : Bool)
  | not (input : Nat)
  | and (left right : Nat)
  | or (left right : Nat)
  deriving DecidableEq

def Gate.Bounded (g : Gate) (bound : Nat) : Prop :=
  match g with
  | .const _ => True
  | .not x => x < bound
  | .and x y | .or x y => x < bound ∧ y < bound

def Gate.eval (g : Gate) (wires : Nat → Bool) : Bool :=
  match g with
  | .const b => b
  | .not x => !(wires x)
  | .and x y => wires x && wires y
  | .or x y => wires x || wires y

theorem Gate.bounded_mono (g : Gate) {a b : Nat} (hab : a ≤ b)
    (h : g.Bounded a) : g.Bounded b := by
  cases g with
  | const _ => trivial
  | not _ => exact Nat.lt_of_lt_of_le h hab
  | and _ _ => exact ⟨Nat.lt_of_lt_of_le h.1 hab, Nat.lt_of_lt_of_le h.2 hab⟩
  | or _ _ => exact ⟨Nat.lt_of_lt_of_le h.1 hab, Nat.lt_of_lt_of_le h.2 hab⟩

theorem Gate.eval_congr (g : Gate) {bound : Nat} (hg : g.Bounded bound)
    (A B : Nat → Bool) (h : ∀ j, j < bound → A j = B j) :
    g.eval A = g.eval B := by
  cases g with
  | const b => rfl
  | not x => simp only [Gate.eval, h x hg]
  | and x y => simp only [Gate.eval, h x hg.1, h y hg.2]
  | or x y => simp only [Gate.eval, h x hg.1, h y hg.2]

def Ordered (start : Nat) (gates : List Gate) : Prop :=
  ∀ i (hi : i < gates.length), gates[i].Bounded (start + i)

def Consistent (start : Nat) (gates : List Gate) (wires : Nat → Bool) : Prop :=
  ∀ i (hi : i < gates.length), wires (start + i) = gates[i].eval wires

@[simp] theorem ordered_nil (start : Nat) : Ordered start [] := by
  intro i hi
  simp at hi

theorem ordered_cons (start : Nat) (g : Gate) (gs : List Gate) :
    Ordered start (g :: gs) ↔ g.Bounded start ∧ Ordered (start + 1) gs := by
  unfold Ordered
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by simp)
      change g.Bounded (start + 0) at h0
      simpa only [Nat.add_zero] using h0
    · intro i hi
      have ht := h (i + 1) (by simpa using hi)
      change gs[i].Bounded (start + (i + 1)) at ht
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
  · rintro ⟨hg, hgs⟩ i hi
    cases i with
    | zero => simpa using hg
    | succ i =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hgs i (by simpa using hi)

@[simp] theorem consistent_nil (start : Nat) (A : Nat → Bool) :
    Consistent start [] A := by
  intro i hi
  simp at hi

theorem consistent_cons (start : Nat) (g : Gate) (gs : List Gate) (A : Nat → Bool) :
    Consistent start (g :: gs) A ↔ A start = g.eval A ∧ Consistent (start + 1) gs A := by
  unfold Consistent
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by simp)
      change A (start + 0) = g.eval A at h0
      simpa only [Nat.add_zero] using h0
    · intro i hi
      have ht := h (i + 1) (by simpa using hi)
      change A (start + (i + 1)) = gs[i].eval A at ht
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
  · rintro ⟨hg, hgs⟩ i hi
    cases i with
    | zero => simpa using hg
    | succ i =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hgs i (by simpa using hi)

theorem consistent_append (start : Nat) (gs hs : List Gate) (A : Nat → Bool) :
    Consistent start (gs ++ hs) A ↔
      Consistent start gs A ∧ Consistent (start + gs.length) hs A := by
  induction gs generalizing start with
  | nil => simp [Consistent]
  | cons g gs ih =>
    simp only [List.cons_append, consistent_cons, ih, List.length_cons]
    simp only [Nat.add_comm, Nat.add_left_comm, and_assoc]

def run (start : Nat) : List Gate → (Nat → Bool) → (Nat → Bool)
  | [], A => A
  | g :: gs, A => run (start + 1) gs (Function.update A start (g.eval A))

theorem run_eq_of_lt (start : Nat) (gs : List Gate) (A : Nat → Bool)
    (j : Nat) (hj : j < start) : run start gs A j = A j := by
  induction gs generalizing start A with
  | nil => rfl
  | cons g gs ih =>
    rw [run, ih (start + 1) _ (by omega)]
    exact Function.update_of_ne (by omega) _ _

theorem run_append (start : Nat) (gs hs : List Gate) (A : Nat → Bool) :
    run start (gs ++ hs) A = run (start + gs.length) hs (run start gs A) := by
  induction gs generalizing start A with
  | nil => simp [run]
  | cons g gs ih =>
    simpa [run, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (start + 1) (Function.update A start (g.eval A))

@[simp] theorem run_singleton (start : Nat) (g : Gate) (A : Nat → Bool) :
    run start [g] A = Function.update A start (g.eval A) := rfl

@[simp] theorem run_singleton_here (start : Nat) (g : Gate) (A : Nat → Bool) :
    run start [g] A start = g.eval A := by simp

theorem Ordered.append {start : Nat} {gs hs : List Gate}
    (hg : Ordered start gs) (hh : Ordered (start + gs.length) hs) :
    Ordered start (gs ++ hs) := by
  induction gs generalizing start with
  | nil => simpa using hh
  | cons g gs ih =>
    rcases (ordered_cons start g gs).mp hg with ⟨h0, ht⟩
    apply (ordered_cons start g (gs ++ hs)).mpr
    refine ⟨h0, ih ht ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

theorem run_consistent (start : Nat) (gs : List Gate) (A : Nat → Bool)
    (h : Ordered start gs) : Consistent start gs (run start gs A) := by
  induction gs generalizing start A with
  | nil => exact consistent_nil start A
  | cons g gs ih =>
    rcases (ordered_cons start g gs).mp h with ⟨hg, hgs⟩
    apply (consistent_cons start g gs _).mpr
    constructor
    · have hout : run start (g :: gs) A start = g.eval A := by
        rw [run, run_eq_of_lt (start + 1) gs _ start (by omega)]
        exact Function.update_self start _ _
      rw [hout]
      exact Gate.eval_congr g hg A (run start (g :: gs) A)
        (fun j hj => (run_eq_of_lt start (g :: gs) A j hj).symm)
    · exact ih (start + 1) _ hgs

theorem run_unique (start : Nat) (gs : List Gate) (A B : Nat → Bool)
    (ho : Ordered start gs) (hc : Consistent start gs B)
    (ha : ∀ j, j < start → A j = B j) :
    ∀ j, j < start + gs.length → run start gs A j = B j := by
  induction gs generalizing start A with
  | nil =>
    intro j hj
    exact ha j (by simpa using hj)
  | cons g gs ih =>
    rcases (ordered_cons start g gs).mp ho with ⟨hg, hgs⟩
    rcases (consistent_cons start g gs B).mp hc with ⟨hb, hbs⟩
    have hnext : ∀ j, j < start + 1 →
        Function.update A start (g.eval A) j = B j := by
      intro j hj
      by_cases heq : j = start
      · subst j
        rw [Function.update_self]
        exact (Gate.eval_congr g hg A B ha).trans hb.symm
      · rw [Function.update_of_ne heq]
        exact ha j (by omega)
    intro j hj
    exact ih (start + 1) _ hgs hbs hnext j (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj)

structure Circuit where
  inputs : Nat
  gates : List Gate
  ordered : Ordered inputs gates
  output : Fin (inputs + gates.length)

abbrev Circuit.wires (C : Circuit) : Nat := C.inputs + C.gates.length

def inputEnv {n : Nat} (input : Fin n → Bool) : Nat → Bool :=
  fun j => if h : j < n then input ⟨j, h⟩ else false

def Circuit.evalWires (C : Circuit) (input : Fin C.inputs → Bool) : Nat → Bool :=
  run C.inputs C.gates (inputEnv input)

def Circuit.eval (C : Circuit) (input : Fin C.inputs → Bool) : Bool :=
  C.evalWires input C.output.val

def unitClause {n : Nat} (wire : Fin n) (positive : Bool) : Clause n :=
  #v[⟨wire, positive⟩, ⟨wire, positive⟩, ⟨wire, positive⟩]

def gateClauses {n : Nat} (output : Fin n) : (g : Gate) → g.Bounded n → List (Clause n)
  | .const b, _ => [unitClause output b, unitClause output b, unitClause output b]
  | .not x, h =>
    let v : Fin n := ⟨x, h⟩
    [#v[⟨output, true⟩, ⟨v, true⟩, ⟨v, true⟩],
     #v[⟨output, false⟩, ⟨v, false⟩, ⟨v, false⟩],
     #v[⟨output, true⟩, ⟨v, true⟩, ⟨v, true⟩]]
  | .and x y, h =>
    let vx : Fin n := ⟨x, h.1⟩
    let vy : Fin n := ⟨y, h.2⟩
    [#v[⟨output, false⟩, ⟨vx, true⟩, ⟨vx, true⟩],
     #v[⟨output, false⟩, ⟨vy, true⟩, ⟨vy, true⟩],
     #v[⟨output, true⟩, ⟨vx, false⟩, ⟨vy, false⟩]]
  | .or x y, h =>
    let vx : Fin n := ⟨x, h.1⟩
    let vy : Fin n := ⟨y, h.2⟩
    [#v[⟨output, true⟩, ⟨vx, false⟩, ⟨vx, false⟩],
     #v[⟨output, true⟩, ⟨vy, false⟩, ⟨vy, false⟩],
     #v[⟨output, false⟩, ⟨vx, true⟩, ⟨vy, true⟩]]

@[simp] theorem gateClauses_length {n : Nat} (output : Fin n)
    (g : Gate) (h : g.Bounded n) : (gateClauses output g h).length = 3 := by
  cases g <;> rfl

def Circuit.gateAt (C : Circuit) (i : Fin C.gates.length) : Gate := C.gates[i.val]

def Circuit.gateOutput (C : Circuit) (i : Fin C.gates.length) : Fin C.wires :=
  ⟨C.inputs + i.val, by have hi := i.isLt; simp only [Circuit.wires]; omega⟩

theorem Circuit.gateBounded (C : Circuit) (i : Fin C.gates.length) :
    (C.gateAt i).Bounded C.wires :=
  Gate.bounded_mono _ (by have hi := i.isLt; simp only [Circuit.wires]; omega)
    (C.ordered i.val i.isLt)

def Circuit.gateBlock (C : Circuit) (i : Fin C.gates.length) : List (Clause C.wires) :=
  gateClauses (C.gateOutput i) (C.gateAt i) (C.gateBounded i)

def Circuit.toFormula (C : Circuit) : Formula where
  «variables» := C.wires
  clauses := (List.finRange C.gates.length).flatMap C.gateBlock ++ [unitClause C.output true]

@[simp] theorem Circuit.toFormula_variables (C : Circuit) :
    C.toFormula.variables = C.inputs + C.gates.length := rfl

@[simp] theorem Circuit.toFormula_clause_count (C : Circuit) :
    C.toFormula.clauses.length = 3 * C.gates.length + 1 := by
  have h : ∀ is : List (Fin C.gates.length),
      (is.flatMap C.gateBlock).length = 3 * is.length := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons, List.length_append, Circuit.gateBlock,
        gateClauses_length, List.length_cons] at *
      omega
  simp [Circuit.toFormula, h]

end BinPackingGames.Foundations.Complexity.CookLevin

namespace BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

open Turing
open StackEncoding

inductive Expr (ι : Type*) where
  | input (index : ι)
  | const (value : Bool)
  | not (arg : Expr ι)
  | and (left right : Expr ι)
  | or (left right : Expr ι)

namespace Expr

variable {ι : Type*}

def eval (input : ι → Bool) : Expr ι → Bool
  | .input i => input i
  | .const b => b
  | .not e => !(eval input e)
  | .and e f => eval input e && eval input f
  | .or e f => eval input e || eval input f

theorem eval_congr (e : Expr ι) (u v : ι → Bool) (h : ∀ i, u i = v i) :
    e.eval u = e.eval v := by
  have : u = v := funext h
  rw [this]

def rename {κ : Type*} (f : ι → κ) : Expr ι → Expr κ
  | .input i => .input (f i)
  | .const b => .const b
  | .not e => .not (e.rename f)
  | .and e g => .and (e.rename f) (g.rename f)
  | .or e g => .or (e.rename f) (g.rename f)

@[simp] theorem eval_rename {κ : Type*} (f : ι → κ) (e : Expr ι) (input : κ → Bool) :
    (e.rename f).eval input = e.eval (fun i => input (f i)) := by
  induction e <;> simp_all [rename, eval]

def size : Expr ι → Nat
  | .input _ | .const _ => 1
  | .not e => e.size + 1
  | .and e f | .or e f => e.size + f.size + 1

theorem size_pos (e : Expr ι) : 0 < e.size := by
  cases e <;> simp [size]

@[simp] theorem size_rename {κ : Type*} (f : ι → κ) (e : Expr ι) :
    (e.rename f).size = e.size := by
  induction e <;> simp_all [rename, size]

def root (start : Nat) (e : Expr ι) : Nat := start + e.size - 1

theorem root_lt (start : Nat) (e : Expr ι) : e.root start < start + e.size := by
  have := e.size_pos
  unfold root
  omega

@[simp] theorem root_not (start : Nat) (e : Expr ι) :
    (Expr.not e).root start = start + e.size := by
  simp only [root, size]
  omega

@[simp] theorem root_and (start : Nat) (e f : Expr ι) :
    (Expr.and e f).root start = start + (e.size + f.size) := by
  simp only [root, size]
  omega

@[simp] theorem root_or (start : Nat) (e f : Expr ι) :
    (Expr.or e f).root start = start + (e.size + f.size) := by
  simp only [root, size]
  omega

def gates (wire : ι → Nat) (start : Nat) : Expr ι → List Gate
  | .input i => [.or (wire i) (wire i)]
  | .const b => [.const b]
  | .not e => e.gates wire start ++ [.not (e.root start)]
  | .and e f => e.gates wire start ++ f.gates wire (start + e.size) ++
      [.and (e.root start) (f.root (start + e.size))]
  | .or e f => e.gates wire start ++ f.gates wire (start + e.size) ++
      [.or (e.root start) (f.root (start + e.size))]

@[simp] theorem gates_length (e : Expr ι) (wire : ι → Nat) (start : Nat) :
    (e.gates wire start).length = e.size := by
  induction e generalizing start <;> simp_all [gates, size, Nat.add_assoc]

theorem ordered_singleton (start : Nat) (g : Gate) (h : g.Bounded start) :
    Ordered start [g] := by
  exact (ordered_cons start g []).mpr ⟨h, ordered_nil _⟩

theorem gates_ordered (e : Expr ι) (wire : ι → Nat) (start : Nat)
    (hw : ∀ i, wire i < start) : Ordered start (e.gates wire start) := by
  induction e generalizing start with
  | input i => exact ordered_singleton start _ ⟨hw i, hw i⟩
  | const b => exact ordered_singleton start _ trivial
  | not e ih =>
    apply (ih start hw).append
    simpa only [gates_length] using
      ordered_singleton (start + e.size) (.not (e.root start)) (e.root_lt start)
  | and e f ihe ihf =>
    have hf := ihf (start + e.size) (fun i => lt_of_lt_of_le (hw i) (by omega))
    have hp : Ordered start (e.gates wire start ++ f.gates wire (start + e.size)) :=
      (ihe start hw).append (by simpa only [gates_length] using hf)
    apply hp.append
    simp only [List.length_append, gates_length]
    apply ordered_singleton
    exact ⟨lt_of_lt_of_le (e.root_lt start) (by omega), by
      simpa only [Nat.add_assoc] using f.root_lt (start + e.size)⟩
  | or e f ihe ihf =>
    have hf := ihf (start + e.size) (fun i => lt_of_lt_of_le (hw i) (by omega))
    have hp : Ordered start (e.gates wire start ++ f.gates wire (start + e.size)) :=
      (ihe start hw).append (by simpa only [gates_length] using hf)
    apply hp.append
    simp only [List.length_append, gates_length]
    apply ordered_singleton
    exact ⟨lt_of_lt_of_le (e.root_lt start) (by omega), by
      simpa only [Nat.add_assoc] using f.root_lt (start + e.size)⟩

theorem consistent_singleton (start : Nat) (g : Gate) (A : Nat → Bool)
    (h : Consistent start [g] A) : A start = g.eval A := by
  exact ((consistent_cons start g [] A).mp h).1

theorem eval_of_consistent (e : Expr ι) (wire : ι → Nat) (start : Nat)
    (A : Nat → Bool) (h : Consistent start (e.gates wire start) A) :
    A (e.root start) = e.eval (fun i => A (wire i)) := by
  induction e generalizing start with
  | input i =>
    simpa [gates, root, size, Gate.eval, eval] using
      consistent_singleton start (.or (wire i) (wire i)) A h
  | const b =>
    simpa [gates, root, size, Gate.eval, eval] using
      consistent_singleton start (.const b) A h
  | not e ih =>
    obtain ⟨he, hg⟩ := (consistent_append start _ _ A).mp h
    simp only [gates_length] at hg
    have hg' := consistent_singleton _ _ _ hg
    simpa only [root_not, Gate.eval, eval, ih start he] using hg'
  | and e f ihe ihf =>
    obtain ⟨hef, hg⟩ := (consistent_append start _ _ A).mp h
    obtain ⟨he, hf⟩ := (consistent_append start _ _ A).mp hef
    simp only [gates_length] at hf
    simp only [List.length_append, gates_length] at hg
    have hg' := consistent_singleton _ _ _ hg
    have he' := ihe start he
    have hf' := ihf (start + e.size) hf
    simpa only [root_and, Gate.eval, eval,
      he', hf'] using hg'
  | or e f ihe ihf =>
    obtain ⟨hef, hg⟩ := (consistent_append start _ _ A).mp h
    obtain ⟨he, hf⟩ := (consistent_append start _ _ A).mp hef
    simp only [gates_length] at hf
    simp only [List.length_append, gates_length] at hg
    have hg' := consistent_singleton _ _ _ hg
    have he' := ihe start he
    have hf' := ihf (start + e.size) hf
    simpa only [root_or, Gate.eval, eval,
      he', hf'] using hg'

def mux (condition yes no : Expr ι) : Expr ι :=
  .or (.and condition yes) (.and (.not condition) no)

@[simp] theorem eval_mux (input : ι → Bool) (c x y : Expr ι) :
    (mux c x y).eval input = if c.eval input then x.eval input else y.eval input := by
  cases hc : c.eval input <;> simp [mux, eval, hc]

def disjoin : List (Expr ι) → Expr ι
  | [] => .const false
  | e :: rest => .or e (disjoin rest)

theorem eval_disjoin_true (input : ι → Bool) (es : List (Expr ι)) :
    (disjoin es).eval input = true ↔ ∃ e ∈ es, e.eval input = true := by
  induction es with
  | nil => simp [disjoin, eval]
  | cons e es ih => simp [disjoin, eval, ih]

end Expr

end BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

end OAI
end

section
-- module Solutions.OAIQ683EF.BinPacking_Information_GameDecoder
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace BinPackingGames.Foundations.Hastad.SourceContexts

open Target PCP

instance clauseAnswerInhabited : Inhabited ClauseAnswer := ⟨⟨false, false, false⟩⟩

instance slotFintype : Fintype Slot where
  elems := {.first, .second, .third}
  complete s := by cases s <;> simp

instance slotInhabited : Inhabited Slot := ⟨.first⟩

@[simp] theorem card_slot : Fintype.card Slot = 3 := by decide

end BinPackingGames.Foundations.Hastad.SourceContexts

end

end OAI
end

section
-- module Solutions.OAIQ683EF.BinPacking_CookLevin_OutputOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

open StatementCircuit

namespace Batch

variable {ι : Type*}

def cost (es : List (Expr ι)) : Nat := (es.map Expr.size).sum

def gates (wire : ι → Nat) (start : Nat) : List (Expr ι) → List Gate
  | [] => []
  | e :: es => e.gates wire start ++ gates wire (start + e.size) es

def roots (start : Nat) : List (Expr ι) → List Nat
  | [] => []
  | e :: es => e.root start :: roots (start + e.size) es

@[simp] theorem cost_nil : cost ([] : List (Expr ι)) = 0 := rfl

@[simp] theorem cost_cons (e : Expr ι) (es : List (Expr ι)) :
    cost (e :: es) = e.size + cost es := by simp [cost]

@[simp] theorem gates_length (wire : ι → Nat) (start : Nat) (es : List (Expr ι)) :
    (gates wire start es).length = cost es := by
  induction es generalizing start with
  | nil => rfl
  | cons e es ih => simp [gates, ih]

@[simp] theorem roots_length (start : Nat) (es : List (Expr ι)) :
    (roots start es).length = es.length := by
  induction es generalizing start <;> simp [roots, *]

theorem gates_ordered (wire : ι → Nat) (start : Nat) (es : List (Expr ι))
    (hw : ∀ i, wire i < start) : Ordered start (gates wire start es) := by
  induction es generalizing start with
  | nil => exact ordered_nil start
  | cons e es ih =>
    apply (e.gates_ordered wire start hw).append
    simpa only [Expr.gates_length] using
      ih (start + e.size) (fun i => lt_of_lt_of_le (hw i) (by omega))

theorem roots_bounds (start : Nat) (es : List (Expr ι)) (r : Nat)
    (hr : r ∈ roots start es) : start ≤ r ∧ r < start + cost es := by
  induction es generalizing start with
  | nil => simp [roots] at hr
  | cons e es ih =>
    simp only [roots, List.mem_cons] at hr
    rcases hr with rfl | hr
    · have hp := e.size_pos
      have hu := e.root_lt start
      simp only [cost_cons]
      constructor
      · unfold Expr.root; omega
      · omega
    · have ht := ih (start + e.size) hr
      simp only [cost_cons]
      omega

theorem eval_roots (wire : ι → Nat) (start : Nat) (es : List (Expr ι))
    (A : Nat → Bool) (hc : Consistent start (gates wire start es) A) :
    (roots start es).map A = es.map (fun e => e.eval (fun i => A (wire i))) := by
  induction es generalizing start with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he, ht⟩ := (consistent_append start _ _ A).mp hc
    simp only [Expr.gates_length] at ht
    simp only [roots, List.map_cons, e.eval_of_consistent wire start A he,
      ih (start + e.size) ht]

def rootAt (start : Nat) (es : List (Expr ι)) (i : Fin es.length) : Nat :=
  (roots start es)[i.val]'(by simpa only [roots_length] using i.isLt)

theorem rootAt_lt (start : Nat) (es : List (Expr ι)) (i : Fin es.length) :
    rootAt start es i < start + cost es := by
  have hr : rootAt start es i ∈ roots start es :=
    List.mem_of_getElem (rfl :
      (roots start es)[i.val]'(by simpa only [roots_length] using i.isLt) = rootAt start es i)
  exact (roots_bounds start es _ hr).2

theorem eval_rootAt (wire : ι → Nat) (start : Nat) (es : List (Expr ι))
    (A : Nat → Bool) (hc : Consistent start (gates wire start es) A)
    (i : Fin es.length) :
    A (rootAt start es i) = es[i.val].eval (fun j => A (wire j)) := by
  have h := congrArg (fun xs : List Bool => xs[i.val]?) (eval_roots wire start es A hc)
  have hr : i.val < (roots start es).length := by simp
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hr,
    List.getElem?_eq_getElem i.isLt, Option.map_some, Option.some.injEq, rootAt] using h

end Batch

structure Fragment (inputs : Nat) where
  gates : List Gate
  ordered : Ordered inputs gates

namespace Fragment

variable {inputs : Nat}

def empty (inputs : Nat) : Fragment inputs := ⟨[], ordered_nil inputs⟩

def evalWires (f : Fragment inputs) (input : Fin inputs → Bool) : Nat → Bool :=
  run inputs f.gates (inputEnv input)

theorem evalWires_input (f : Fragment inputs) (input : Fin inputs → Bool)
    (j : Fin inputs) : f.evalWires input j.val = input j := by
  rw [evalWires, run_eq_of_lt _ _ _ _ j.isLt]
  simp [inputEnv, j.isLt]

theorem evalWires_consistent (f : Fragment inputs) (input : Fin inputs → Bool) :
    Consistent inputs f.gates (f.evalWires input) :=
  run_consistent inputs f.gates (inputEnv input) f.ordered

def append (f : Fragment inputs) (gs : List Gate)
    (hg : Ordered (inputs + f.gates.length) gs) : Fragment inputs :=
  ⟨f.gates ++ gs, f.ordered.append hg⟩

theorem evalWires_append (f : Fragment inputs) (gs : List Gate)
    (hg : Ordered (inputs + f.gates.length) gs) (input : Fin inputs → Bool) :
    (f.append gs hg).evalWires input =
      run (inputs + f.gates.length) gs (f.evalWires input) :=
  run_append inputs f.gates gs (inputEnv input)

theorem evalWires_append_old (f : Fragment inputs) (gs : List Gate)
    (hg : Ordered (inputs + f.gates.length) gs) (input : Fin inputs → Bool)
    (j : Nat) (hj : j < inputs + f.gates.length) :
    (f.append gs hg).evalWires input j = f.evalWires input j := by
  rw [evalWires_append]
  exact run_eq_of_lt _ _ _ j hj

def toCircuit (f : Fragment inputs) (output : Fin (inputs + f.gates.length)) : Circuit :=
  ⟨inputs, f.gates, f.ordered, output⟩

@[simp] theorem toCircuit_eval (f : Fragment inputs)
    (output : Fin (inputs + f.gates.length)) (input : Fin inputs → Bool) :
    (f.toCircuit output).eval input = f.evalWires input output.val := rfl

end Fragment

structure Frame (inputs width : Nat) where
  fragment : Fragment inputs
  wires : Fin width → Fin (inputs + fragment.gates.length)

namespace Frame

variable {inputs width oldWidth newWidth : Nat}

def eval (f : Frame inputs width) (input : Fin inputs → Bool) : Fin width → Bool :=
  fun i => f.fragment.evalWires input (f.wires i).val

def initial (wire : Fin width → Fin inputs) : Frame inputs width where
  fragment := Fragment.empty inputs
  wires := wire

@[simp] theorem initial_eval (wire : Fin width → Fin inputs) (input : Fin inputs → Bool)
    (i : Fin width) : (initial wire).eval input i = input (wire i) :=
  (Fragment.empty inputs).evalWires_input input (wire i)

def step (f : Frame inputs oldWidth) (es : Fin newWidth → Expr (Fin oldWidth)) :
    Frame inputs newWidth where
  fragment := f.fragment.append
    (Batch.gates (fun i => (f.wires i).val) (inputs + f.fragment.gates.length) (List.ofFn es))
    (Batch.gates_ordered _ _ _ (fun i => (f.wires i).isLt))
  wires := fun i => ⟨Batch.rootAt (inputs + f.fragment.gates.length) (List.ofFn es)
      ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩, by
    have h := Batch.rootAt_lt (inputs + f.fragment.gates.length) (List.ofFn es)
      ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
    simpa only [Fragment.append, List.length_append, Batch.gates_length, Nat.add_assoc] using h⟩

@[simp] theorem step_gate_count (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) :
    (f.step es).fragment.gates.length =
      f.fragment.gates.length + Batch.cost (List.ofFn es) := by
  simp only [step, Fragment.append, List.length_append, Batch.gates_length]

theorem step_eval (f : Frame inputs oldWidth) (es : Fin newWidth → Expr (Fin oldWidth))
    (input : Fin inputs → Bool) (i : Fin newWidth) :
    (f.step es).eval input i = (es i).eval (f.eval input) := by
  let start := inputs + f.fragment.gates.length
  let wire := fun j : Fin oldWidth => (f.wires j).val
  let gs := Batch.gates wire start (List.ofFn es)
  have hc : Consistent start gs ((f.step es).fragment.evalWires input) :=
    ((consistent_append inputs f.fragment.gates gs _).mp
      ((f.step es).fragment.evalWires_consistent input)).2
  have he := Batch.eval_rootAt wire start (List.ofFn es)
    ((f.step es).fragment.evalWires input) hc
    ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  change (f.step es).eval input i = _ at he
  rw [he]
  simp only [List.getElem_ofFn]
  apply Expr.eval_congr
  intro j
  exact f.fragment.evalWires_append_old gs
    (Batch.gates_ordered wire start _ (fun j => (f.wires j).isLt))
    input (f.wires j).val (f.wires j).isLt

def toCircuit (f : Frame inputs width) (output : Fin width) : Circuit :=
  f.fragment.toCircuit (f.wires output)

@[simp] theorem toCircuit_eval (f : Frame inputs width) (output : Fin width)
    (input : Fin inputs → Bool) : (f.toCircuit output).eval input = f.eval input output := rfl

end Frame

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_CrossingNetwork
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placed bit-cable networks with external ports

Each cable carries a word of a fixed integral width. Both endpoint tables
read the same word, and the contraction sums once over all cable words.
A vertex table can read only its incident cables and its own external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators

/-- A finite network layout in a Euclidean unit ball. Each external port is a bit bundle. -/
structure Network (D : ℕ) (P : Type*) (bits : P → ℕ) where
  /-- Local tensor sites. -/
  Site : Type
  /-- Internal cables. -/
  Edge : Type
  finiteSite : Fintype Site
  finiteEdge : Fintype Edge
  /-- Initial endpoint of an internal cable. -/
  src : Edge → Site
  /-- Final endpoint of an internal cable. -/
  dst : Edge → Site
  /-- Integral width of each internal cable. -/
  width : Edge → ℕ
  /-- Site at which an external port is attached. -/
  attach : P → Site
  /-- Euclidean position of each site. -/
  position : Site → EuclideanSpace ℝ (Fin D)
  in_ball : ∀ v, ‖position v‖ ≤ 1

attribute [instance] Network.finiteSite Network.finiteEdge

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- The bit strings on all external ports. -/
abbrev Ports (bits : P → ℕ) := ∀ p, Fin (bits p) → Bool

/-- The internal indices of a contraction, shared by the two endpoints. -/
abbrev Network.Assignment (N : Network D P bits) := ∀ e : N.Edge, Fin (N.width e) → Bool

/-- Exactly the internal and external indices visible to each local tensor. -/
abbrev Network.Tables (N : Network D P bits) (K : Type*) :=
  ∀ v : N.Site,
    (∀ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val) → Bool) →
    (∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool) → K

/-- Restrict a whole assignment to the local table at a site. -/
def Network.read {K : Type*} (N : Network D P bits) (table : N.Tables K)
    (a : N.Assignment) (x : Ports bits) (v : N.Site) : K :=
  table v (fun e => a e.val) (fun p => x p.val)

/-- The tensor computed on the external ports by summing all internal words. -/
noncomputable def Network.value {K : Type*} [CommSemiring K] (N : Network D P bits)
    (table : N.Tables K) (x : Ports bits) : K := by
  classical
  exact ∑ a : N.Assignment, ∏ v : N.Site, N.read table a x v

/-- Total width-weighted Euclidean length of the internal cables. -/
noncomputable def Network.cost (N : Network D P bits) : ℝ :=
  ∑ e : N.Edge, (N.width e : ℝ) * dist (N.position (N.src e)) (N.position (N.dst e))

/-- Fixed placements of the external ports may coincide. -/
def Network.PlacedAt (N : Network D P bits) (place : P → EuclideanSpace ℝ (Fin D)) : Prop :=
  ∀ p, N.position (N.attach p) = place p

end Crossing

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_CrossingJunctionSites
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Three-junction networks for the balanced crossing terms

There is one external site at each signed coordinate vector. The two factors
on the first side have separate junctions; the opposite side is a third
junction. The rank cable joins the first two and the padded state bridges
join their respective factors to the opposite side.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Physical position of an antipodal external port. The second coordinate records its sign. -/
noncomputable def antipodalPosition (port : Fin D × Bool) : EuclideanSpace ℝ (Fin D) :=
  if port.2 then -EuclideanSpace.single port.1 1 else EuclideanSpace.single port.1 1

end Crossing

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_Circuits
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact arithmetic circuits and projections

Gates are listed in topological order. Each operand may use any earlier gate, a variable,
or any scalar in the coefficient ring. Only binary operations count toward the size.
The designated output is evaluated in the ring of formal multivariate polynomials.
-/

namespace OAI
namespace Computability
namespace VPVNP

/-- A binary addition, subtraction, or multiplication gate in an exact arithmetic circuit. -/
inductive BinOp where
  | add | sub | mul

/-- Interpret a gate's operation on its two ordered inputs in the target ring. -/
def BinOp.apply {A : Type*} [Ring A] : BinOp → A → A → A
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- A reference available after exactly `n` gates have been computed. -/
inductive Ref (R σ : Type*) (n : ℕ) where
  | var : σ → Ref R σ n
  | const : R → Ref R σ n
  | gate : Fin n → Ref R σ n

/-- A topologically ordered list of arithmetic gates. The index counts the gates already
available to subsequent operands. -/
inductive Program (R σ : Type*) : ℕ → Type _ where
  | nil : Program R σ 0
  | snoc {n : ℕ} (prev : Program R σ n) (op : BinOp) (a b : Ref R σ n) : Program R σ (n+1)

/-- An arithmetic program with one designated output. Its size index counts binary operations. -/
structure Circuit (R σ : Type*) (n : ℕ) where
  /-- The sequence of binary gates available to the output reference. -/
  program : Program R σ n
  /-- The input variable, ring constant, or previously computed gate selected as the output. -/
  output : Ref R σ n

variable {R S σ τ A B : Type*} {n : ℕ}

/-- Resolve an operand using the supplied interpretation of constants, inputs, and earlier gate
values. -/
def Ref.read (scalar : R → A) (input : σ → A) (wires : Fin n → A) : Ref R σ n → A
  | .const r => scalar r
  | .var i => input i
  | .gate i => wires i

/-- Evaluate the gates in topological order and return the value at every gate index. -/
def Program.run [Ring A] (scalar : R → A) (input : σ → A) :
    {n : ℕ} → Program R σ n → Fin n → A
  | _, .nil => Fin.elim0
  | _, .snoc p op a b =>
    let wires := p.run scalar input
    Fin.lastCases (op.apply (a.read scalar input wires) (b.read scalar input wires)) wires

/-- Read the designated output after evaluating the circuit with the supplied scalar and
variable assignments. -/
def Circuit.eval [Ring A] (c : Circuit R σ n) (scalar : R → A) (input : σ → A) : A :=
  c.output.read scalar input (c.program.run scalar input)

/-- The formal polynomial computed when each input is its corresponding indeterminate and each
scalar is a constant polynomial. -/
noncomputable def Circuit.polynomial [CommRing R] (c : Circuit R σ n) : MvPolynomial σ R :=
  c.eval MvPolynomial.C MvPolynomial.X

/-- Substitutions allowed in a projection. A variable may become a variable or a scalar. -/
abbrev Projection (R σ τ : Type*) := σ → τ ⊕ R

/-- Apply a projection to a variable operand and the supplied scalar map to a constant operand.
A gate reference keeps its index. -/
def Ref.subst (φ : Projection S σ τ) (f : R → S) : Ref R σ n → Ref S τ n
  | .var i => (φ i).elim Ref.var Ref.const
  | .const r => .const (f r)
  | .gate i => .gate i

/-- Project the variable operands and map the constants of every gate in the program. -/
def Program.subst (φ : Projection S σ τ) (f : R → S) :
    {n : ℕ} → Program R σ n → Program S τ n
  | _, .nil => .nil
  | _, .snoc p op a b => .snoc (p.subst φ f) op (a.subst φ f) (b.subst φ f)

/-- Apply the same variable projection and scalar map to the program and its designated output
reference. -/
def Circuit.subst (c : Circuit R σ n) (φ : Projection S σ τ) (f : R → S) : Circuit S τ n :=
  ⟨c.program.subst φ f, c.output.subst φ f⟩

/-- Specialize each scalar operand along the given map while retaining the circuit's input
variables. -/
def Circuit.mapConstants (c : Circuit R σ n) (f : R → S) : Circuit S σ n :=
  c.subst Sum.inl f

theorem Ref.read_subst (φ : Projection S σ τ) (f : R → S)
    (s : S → A) (x : τ → A) (w : Fin n → A) (r : Ref R σ n) :
    (r.subst φ f).read s x w = r.read (s ∘ f) (fun i => (φ i).elim x s) w := by
  cases r with
  | var i => cases h : φ i <;> simp [Ref.subst, Ref.read, h]
  | const | gate => rfl

theorem Program.run_subst [Ring A] (φ : Projection S σ τ) (f : R → S)
    (s : S → A) (x : τ → A) (p : Program R σ n) :
    (p.subst φ f).run s x = p.run (s ∘ f) (fun i => (φ i).elim x s) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp only [Program.subst, Program.run, ih, Ref.read_subst]

theorem Circuit.eval_subst [Ring A] (c : Circuit R σ n) (φ : Projection S σ τ)
    (f : R → S) (s : S → A) (x : τ → A) :
    (c.subst φ f).eval s x = c.eval (s ∘ f) (fun i => (φ i).elim x s) := by
  simp only [Circuit.eval, Circuit.subst, Program.run_subst, Ref.read_subst]

theorem Ref.read_hom [Ring A] [Ring B] (h : A →+* B) (s : R → A) (x : σ → A)
    (w : Fin n → A) (r : Ref R σ n) :
    h (r.read s x w) = r.read (h ∘ s) (h ∘ x) (h ∘ w) := by cases r <;> rfl

theorem Program.run_hom [Ring A] [Ring B] (h : A →+* B) (s : R → A) (x : σ → A)
    (p : Program R σ n) : h ∘ p.run s x = p.run (h ∘ s) (h ∘ x) := by
  induction p with
  | nil => funext j; exact j.elim0
  | snoc p op a b ih =>
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Function.comp_apply, Program.run, Fin.lastCases_last]
      cases op <;> simp [BinOp.apply, Ref.read_hom, ih]
    · simpa [Program.run, Function.comp_def] using congrFun ih i

theorem Circuit.eval_hom [Ring A] [Ring B] (c : Circuit R σ n) (h : A →+* B)
    (s : R → A) (x : σ → A) : h (c.eval s x) = c.eval (h ∘ s) (h ∘ x) := by
  simp only [Circuit.eval, Ref.read_hom, Program.run_hom]

/-- Scalar specialization preserves every binary gate of the circuit. -/
theorem Circuit.map_polynomial [CommRing R] [CommRing S] (c : Circuit R σ n) (f : R →+* S) :
    (c.mapConstants f).polynomial = MvPolynomial.map f c.polynomial := by
  rw [Circuit.mapConstants, Circuit.polynomial, Circuit.eval_subst, Circuit.polynomial,
    Circuit.eval_hom]
  congr 1 <;> funext i <;> simp

/-- The coefficient-preserving polynomial semiring homomorphism substituting each source
variable by its prescribed target variable or scalar. -/
noncomputable def Projection.hom [CommSemiring R] (φ : Projection R σ τ) :
    MvPolynomial σ R →+* MvPolynomial τ R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => (φ i).elim MvPolynomial.X MvPolynomial.C)

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_CircuitComposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composition of exact arithmetic circuits

Concatenating two topologically ordered programs preserves their internal wires. A final
binary gate then computes the chosen operation on the two designated outputs.
-/

namespace OAI
namespace Computability
namespace VPVNP

variable {R σ A : Type*} {n m : ℕ}

/-- Renumber the gate references while preserving scalar and variable inputs. -/
def Ref.reindex (f : Fin n → Fin m) : Ref R σ n → Ref R σ m
  | .var x => .var x
  | .const r => .const r
  | .gate i => .gate (f i)

theorem Ref.read_reindex (f : Fin n → Fin m) (s : R → A) (x : σ → A)
    (w : Fin m → A) (r : Ref R σ n) :
    (r.reindex f).read s x w = r.read s x (w ∘ f) := by cases r <;> rfl

/-- Append the gates of the second program after those of the first program. -/
def Program.append (p : Program R σ n) : {m : ℕ} → Program R σ m → Program R σ (n + m)
  | _, .nil => p
  | _, .snoc q op a b =>
    .snoc (p.append q) op (a.reindex (Fin.natAdd n)) (b.reindex (Fin.natAdd n))

theorem Program.run_append_left [Ring A] (s : R → A) (x : σ → A)
    (p : Program R σ n) (q : Program R σ m) :
    (p.append q).run s x ∘ Fin.castAdd m = p.run s x := by
  funext i
  induction q with
  | nil => rfl
  | snoc q op a b ih =>
    simp only [Function.comp_apply, Program.append, Program.run, ← Fin.castSucc_castAdd,
      Fin.lastCases_castSucc]
    exact ih

theorem Program.run_append_right [Ring A] (s : R → A) (x : σ → A)
    (p : Program R σ n) (q : Program R σ m) :
    (p.append q).run s x ∘ Fin.natAdd n = q.run s x := by
  induction q with
  | nil => funext i; exact i.elim0
  | snoc q op a b ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, Program.append, Program.run, Fin.natAdd_last,
        Fin.lastCases_last, Ref.read_reindex, ih]
      exact Fin.lastCases_last
    · simpa only [Function.comp_apply, Program.append, Program.run, Fin.natAdd_castSucc,
        Fin.lastCases_castSucc] using congrFun ih j

/-- Combine the outputs of two circuits using one additional binary gate. -/
def Circuit.combine (op : BinOp) (c : Circuit R σ n) (d : Circuit R σ m) :
    Circuit R σ (n + m + 1) where
  program := .snoc (c.program.append d.program) op
    (c.output.reindex (Fin.castAdd m)) (d.output.reindex (Fin.natAdd n))
  output := .gate (Fin.last (n + m))

theorem Circuit.eval_combine [Ring A] (op : BinOp) (c : Circuit R σ n)
    (d : Circuit R σ m) (s : R → A) (x : σ → A) :
    (Circuit.combine op c d).eval s x = op.apply (c.eval s x) (d.eval s x) := by
  change Program.run s x (.snoc (c.program.append d.program) op _ _) (Fin.last _) = _
  simp only [Program.run, Fin.lastCases_last, Ref.read_reindex, Program.run_append_left,
    Program.run_append_right, Circuit.eval]

theorem Circuit.polynomial_combine [CommRing R] (op : BinOp) (c : Circuit R σ n)
    (d : Circuit R σ m) :
    (Circuit.combine op c d).polynomial = op.apply c.polynomial d.polynomial :=
  Circuit.eval_combine op c d MvPolynomial.C MvPolynomial.X

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_CircuitDescent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent without changing the circuit topology

A circuit for a polynomial defined over a base field `k` can replace every scalar
label with a new value in an algebraically closed extension of `k`. This applies
when the original labels belong to an arbitrary extension of `k`. Binary gate
types, wiring, reuse, the designated output and the gate count all persist.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R S T σ : Type*} {n : ℕ}

def Ref.scalarLabels : Ref R σ n → List R
  | .const c => [c]
  | .var _ | .gate _ => []

def Program.scalarLabels : {n : ℕ} → Program R σ n → List R
  | _, .nil => []
  | _, .snoc p _ a b => p.scalarLabels ++ a.scalarLabels ++ b.scalarLabels

/-- All scalar occurrences in a circuit, including an output that is a scalar. -/
def Circuit.scalarLabels (c : Circuit R σ n) : List R :=
  c.program.scalarLabels ++ c.output.scalarLabels

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_CircuitSize
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Minimum exact circuit size

Every formal polynomial has a division-free arithmetic circuit. Taking the
minimum over topologically ordered circuits therefore defines the gate count
`L_F` of §1, including zero-gate circuits for variables and field constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

variable {R σ τ : Type*} [CommRing R]

/-- A single scalar input is an output of a circuit with no binary gates. -/
def Circuit.constant (a : R) : Circuit R σ 0 := ⟨.nil, .const a⟩

/-- A single variable is an output of a circuit with no binary gates. -/
def Circuit.variable (i : σ) : Circuit R σ 0 := ⟨.nil, .var i⟩

@[simp] theorem Circuit.polynomial_constant (a : R) :
    (Circuit.constant a : Circuit R σ 0).polynomial = MvPolynomial.C a := rfl

@[simp] theorem Circuit.polynomial_variable (i : σ) :
    (Circuit.variable i : Circuit R σ 0).polynomial = MvPolynomial.X i := rfl

/-- Every multivariate polynomial is the formal output of a finite exact circuit. -/
theorem exists_circuit_polynomial (p : MvPolynomial σ R) :
    ∃ n, ∃ c : Circuit R σ n, c.polynomial = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, Circuit.constant a, rfl⟩
  | add p q hp hq =>
    obtain ⟨n, c, rfl⟩ := hp
    obtain ⟨m, d, rfl⟩ := hq
    exact ⟨n + m + 1, Circuit.combine .add c d, Circuit.polynomial_combine ..⟩
  | mul_X p i hp =>
    obtain ⟨n, c, rfl⟩ := hp
    exact ⟨n + 0 + 1, Circuit.combine .mul c (Circuit.variable i),
      Circuit.polynomial_combine ..⟩

/-- The least number of binary addition, subtraction and multiplication gates
in a circuit computing `p` as a formal polynomial, with arbitrary scalar inputs. -/
noncomputable def circuitSize (p : MvPolynomial σ R) : ℕ := by
  classical
  exact Nat.find (exists_circuit_polynomial p)

theorem circuitSize_spec (p : MvPolynomial σ R) :
    ∃ c : Circuit R σ (circuitSize p), c.polynomial = p := by
  classical
  exact Nat.find_spec (exists_circuit_polynomial p)

theorem circuitSize_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    circuitSize p ≤ n ↔ ∃ m ≤ n, ∃ c : Circuit R σ m, c.polynomial = p := by
  classical
  exact Nat.find_le_iff (exists_circuit_polynomial p) n

theorem circuitSize_le_of_circuit {n : ℕ} (c : Circuit R σ n) :
    circuitSize c.polynomial ≤ n :=
  circuitSize_le_iff.mpr ⟨n, le_rfl, c, rfl⟩

@[simp] theorem circuitSize_C (a : R) : circuitSize (MvPolynomial.C (σ := σ) a) = 0 :=
  Nat.eq_zero_of_le_zero (circuitSize_le_of_circuit (Circuit.constant a))

@[simp] theorem circuitSize_X (i : σ) : circuitSize (MvPolynomial.X (R := R) i) = 0 :=
  Nat.eq_zero_of_le_zero (circuitSize_le_of_circuit (Circuit.variable i))

/-- Applying a scalar homomorphism to the output cannot increase its minimum gate count. -/
theorem circuitSize_map_le {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    circuitSize (MvPolynomial.map f p) ≤ circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  simpa only [Circuit.map_polynomial, hc] using circuitSize_le_of_circuit (c.mapConstants f)

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_Model
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree-component border circuits

Section 2.1 takes the Zariski closure over the algebraic closure of the scalar field.
The coordinates of the ambient affine space record only the prescribed degree. Circuit
outputs before this projection may have arbitrary degree. The circuit size counts binary
gates and permits the use of any earlier gate as an operand.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- The exponent vectors indexing the coefficient space of a degree-`d` form. -/
def DegreeMonomial (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.degree = d}

instance instFiniteDegreeMonomial {σ : Type*} [Finite σ] (d : ℕ) : Finite (DegreeMonomial σ d) :=
  Finsupp.finite_of_degree_eq d

/-- Projection from arbitrary formal polynomials to their degree-`d` coefficient vectors. -/
def coeffVector {σ K : Type*} [CommSemiring K] (d : ℕ) (p : MvPolynomial σ K) :
    DegreeMonomial σ d → K := fun i => p.coeff i.val

/-- The affine Zariski closure, expressed as the common zero locus of all equations of a set. -/
def imageClosure {ι K : Type*} [Field K] (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ q : MvPolynomial ι K, (∀ y ∈ S, eval y q = 0) → eval x q = 0}

/-- The set being approximated lies in its closure. -/
theorem subset_imageClosure {ι K : Type*} [Field K] (S : Set (ι → K)) : S ⊆ imageClosure S :=
  fun _ hx _ hq => hq _ hx

/-- Enlarging the set of attainable outputs enlarges its closure. -/
theorem imageClosure_mono {ι K : Type*} [Field K] {S T : Set (ι → K)} (h : S ⊆ T) :
    imageClosure S ⊆ imageClosure T :=
  fun _ hx q hq => hx q fun y hy => hq y (h hy)

/-- The set of degree-`d` vectors attained by circuits over `K` using at most `s` gates. -/
def circuitImage (K σ : Type*) [Field K] (d s : ℕ) : Set (DegreeMonomial σ d → K) :=
  {v | ∃ m ≤ s, ∃ c : VPVNP.Circuit K σ m, coeffVector d c.polynomial = v}

/-- Approximation in a given ambient field. For geometric border size the ambient field is
the algebraic closure of the original scalar field. -/
def geometricApprox {σ K : Type*} [Field K] (d s : ℕ) (p : MvPolynomial σ K) : Prop :=
  coeffVector d p ∈ imageClosure (circuitImage K σ d s)

/-- Section 2.1's approximation predicate over `F`. Both circuit labels and closure equations
are taken over `AlgebraicClosure F`. -/
def BorderApprox {σ F : Type*} [Field F] (d s : ℕ) (p : MvPolynomial σ F) : Prop :=
  geometricApprox d s (map (algebraMap F (AlgebraicClosure F)) p)

/-- More available gates preserve an approximation. -/
theorem geometricApprox_mono {σ K : Type*} [Field K] {d s t : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s p) (hst : s ≤ t) : geometricApprox d t p := by
  apply imageClosure_mono _ h
  rintro v ⟨m, hm, c, hc⟩
  exact ⟨m, hm.trans hst, c, hc⟩

/-- An exact formal output belongs to the geometric image at its circuit size. -/
theorem geometricApprox_circuitSize {σ K : Type*} [Field K] (d : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d (VPVNP.circuitSize p) p := by
  obtain ⟨c, hc⟩ := VPVNP.circuitSize_spec p
  exact subset_imageClosure _ ⟨_, le_rfl, c, congrArg (coeffVector d) hc⟩

/-- An exact circuit over the original field gives a geometric approximation at the same size. -/
theorem borderApprox_circuitSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d (VPVNP.circuitSize p) p :=
  geometricApprox_mono (geometricApprox_circuitSize d _)
    (VPVNP.circuitSize_map_le (algebraMap F (AlgebraicClosure F)) p)

/-- The least gate count in the projected image closure of §2.1. For homogeneous inputs of
degree `d` this is the manuscript's degree-component border size. -/
noncomputable def borderSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) : ℕ := by
  classical
  exact Nat.find (show ∃ s, BorderApprox d s p from ⟨_, borderApprox_circuitSize d p⟩)

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_CrossingIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The antipodal identity supplied by border interpolation

All power slots are gathered at their original terminals into a single cable
of width `t*m`. The resulting exact finite identity already pays for a selector
sent to every terminal, as required before using the histogram wiring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators
variable {D m t : ℕ} {K : Type*} [Field K]

/-- Equality of the antipodal words in every coordinate direction. -/
def antipodalTensor (K : Type*) [Field K] (D m : ℕ)
    (x : Ports (fun _ : Fin D × Bool => m)) : K :=
  if ∀ i : Fin D, x (i, false) = x (i, true) then 1 else 0

/-- A one-copy antipodal identity with the rounded selector cost charged separately.
The cap is common to all terms, so every histogram has the same strict budget. -/
structure PaidIdentity (K : Type*) [Field K] (D m : ℕ) where
  /-- Exact summands, each encoded by a selector word of fixed width. -/
  count : ℕ
  /-- Actual finite cable layouts of the summands. -/
  net : Fin count → Network D (Fin D × Bool) (fun _ => m)
  /-- All field entries needed to realize the exact identity. -/
  table : ∀ a, (net a).Tables K
  placed : ∀ a, (net a).PlacedAt antipodalPosition
  identity : ∀ x, antipodalTensor K D m x = ∑ a, (net a).value (table a) x
  /-- Uniform wire-length cap for an individual exact term. -/
  cap : ℝ
  cost_le : ∀ a, (net a).cost ≤ cap
  strict : cap + 2 * D * (Nat.clog 2 count : ℝ) < 2 * D * m

end Crossing

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_CrossingSelectorProfile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Histogram wiring for a sum of network tensors

For a fixed histogram, each term has its own bank of copies. Within that
bank both ends of each cable use the increasing order of occurrences.
A binary selector specifies the word once and is copied on every spoke
from the origin. This section verifies the contraction of this wiring
in Definition 3.1 and Lemma 3.3 of the border-circuit manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ} {P : Type*}

/-- Copies assigned to the selected term. -/
def positions (w : Fin j → Fin A) (a : Fin A) : Finset (Fin j) :=
  Finset.univ.filter fun i => w i = a

/-- Multiplicity of each term in the selector word. -/
def histogram (w : Fin j → Fin A) (a : Fin A) : ℕ := (positions w a).card

/-- The external slots for term `a`, indexed in increasing occurrence order.
All internal ports of this term use the same ordinal indices. -/
def slots (w : Fin j → Fin A) (a : Fin A) {p : Fin A → ℕ} (h : histogram w = p) :
    Fin (p a) ≃o positions w a :=
  (positions w a).orderIsoOfFin (congrFun h a)

/-- A fixed-width selector code using ordinary binary digits. -/
def encode (a : Fin A) : Fin (Nat.clog 2 A) → Fin 2 :=
  finFunctionFinEquiv.symm (a.castLE (Nat.le_pow_clog (by decide : 1 < 2) A))

/-- Reject a word if any block decodes to an unused term number. -/
def decode (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) : Option (Fin j → Fin A) :=
  if h : ∀ i, (finFunctionFinEquiv (s i)).val < A then
    some (fun i => ⟨_, h i⟩)
  else none

/-- Broadcast the same valid bit word from the origin to every terminal. -/
def broadcast (w : Fin j → Fin A) : P → Fin j → Fin (Nat.clog 2 A) → Fin 2 :=
  fun _ i => encode (w i)

/-- The origin checks equality of the selector spokes and decodes one of them. -/
def readSpokes [Fintype P] (first : P) (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    Option (Fin j → Fin A) :=
  if ∀ u, s u = s first then decode (s first) else none

variable {X R : Type*} [CommSemiring R]

/-- With a fixed histogram each bank contracts its own internal assignments
using the external slots selected by the ordered occurrences. -/
def bankContraction {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) : R :=
  if h : histogram w = p then
    ∑ z : ∀ a, Fin (p a) → I a, ∏ a, ∏ i, table a (x (slots w a h i)) (z a i)
  else 0

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_CrossingProfileNetwork
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The fixed profile network

A selector cable runs from the origin to every terminal. Each terminal
sends the selected external blocks to the banks on zero-length cables.
The remaining cables are copies of the term cables, scaled by the term's
histogram entry. Sites, edge endpoints and positions are independent of
the word length and histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Split a concatenation of equally long bit strings into its consecutive blocks. -/
def blocks {b n : ℕ} : (Fin (n * b) → Bool) ≃ (Fin n → Fin b → Bool) where
  toFun x i q := x (finProdFinEquiv (i, q))
  invFun y k := y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by funext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv y := by funext i q; simp

/-- Unpack a whole word of binary selectors into `j` fixed-width codes. -/
def spokeBlocks {b n : ℕ} : (Fin (n * b) → Bool) ≃ (Fin n → Fin b → Fin 2) where
  toFun x i q := finTwoEquiv.symm (blocks x i q)
  invFun y := blocks.symm (fun i q => finTwoEquiv (y i q))
  left_inv x := by simp
  right_inv y := by simp

/-- External input for the `i`-th copy. -/
def externalBlock (x : Ports (fun p => j * bits p)) (i : Fin j) : Ports bits :=
  fun u => blocks (x u) i

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

/-- Physical layout of the histogram network. Only cable widths and the
external bundle size depend on the number of copies and histogram. -/
def network (j : ℕ) (p : Fin A → ℕ) : Network D P (fun u => j * bits u) where
  Site := Unit ⊕ P ⊕ (Σ a, (N a).Site)
  Edge := P ⊕ ((Fin A × P) ⊕ (Σ a, (N a).Edge))
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src
    | .inl _ => .inl ()
    | .inr (.inl (_, u)) => .inr (.inl u)
    | .inr (.inr ⟨a, e⟩) => .inr (.inr ⟨a, (N a).src e⟩)
  dst
    | .inl u => .inr (.inl u)
    | .inr (.inl (a, u)) => .inr (.inr ⟨a, (N a).attach u⟩)
    | .inr (.inr ⟨a, e⟩) => .inr (.inr ⟨a, (N a).dst e⟩)
  width
    | .inl _ => j * Nat.clog 2 A
    | .inr (.inl (a, u)) => p a * bits u
    | .inr (.inr ⟨a, e⟩) => p a * (N a).width e
  attach u := .inr (.inl u)
  position
    | .inl () => 0
    | .inr (.inl u) => place u
    | .inr (.inr ⟨a, v⟩) => (N a).position v
  in_ball
    | .inl () => by simp
    | .inr (.inl u) => hball u
    | .inr (.inr ⟨a, v⟩) => (N a).in_ball v

/-- Classify every assignment of the layout into selector spokes, feeders
at the terminals, and copies of the original internal cable assignments. -/
def assignmentEquiv (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).Assignment ≃
      ((P → Fin j → Fin (Nat.clog 2 A) → Fin 2) ×
        (∀ a, Fin (p a) → Ports bits) × (∀ a, Fin (p a) → (N a).Assignment)) where
  toFun y := (fun u => spokeBlocks (y (.inl u)),
    (fun a i u => blocks (y (.inr (.inl (a, u)))) i,
     fun a i e => blocks (y (.inr (.inr ⟨a, e⟩))) i))
  invFun z
    | .inl u => spokeBlocks.symm (z.1 u)
    | .inr (.inl (a, u)) => blocks.symm (fun i => z.2.1 a i u)
    | .inr (.inr ⟨a, e⟩) => blocks.symm (fun i => z.2.2 a i e)
  left_inv y := by
    funext e
    rcases e with u | ⟨a, u⟩ | ⟨a, e⟩
    · exact spokeBlocks.symm_apply_apply _
    · exact blocks.symm_apply_apply _
    · exact blocks.symm_apply_apply _
  right_inv := by
    rintro ⟨s, f, z⟩
    simp

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_CrossingProfileValue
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

/-- The center rejects unequal spokes, unused codes and the wrong histogram. -/
def originTest (first : P) (p : Fin A → ℕ) (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    Prop := ∃ w, readSpokes first s = some w ∧ histogram w = p

/-- A terminal checks its own feeders in the order prescribed by its
selector. The external block for each copy is supplied on exactly one feeder. -/
def terminalTest {b : ℕ} (p : Fin A → ℕ) (s : Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Fin b → Bool) (x : Fin (j * b) → Bool) : Prop :=
  ∃ (w : Fin j → Fin A) (hp : histogram w = p),
    decode s = some w ∧ ∀ a i, f a i = blocks x (slots w a hp i)

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

section Tables

variable [CommMonoidWithZero K]

/-- Local tables of the profile layout. The incidence constraints in
`Network.Tables` enforce the locality of every lookup. -/
noncomputable def tables (j : ℕ) (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K) :
    (network N place hball j p).Tables K := by
  classical
  intro site y x
  rcases site with ⟨⟩ | u | ⟨a,v⟩
  · exact if originTest first p (fun u => spokeBlocks (y ⟨.inl u, Or.inl rfl⟩)) then 1 else 0
  · exact if terminalTest p (spokeBlocks (y ⟨.inl u, Or.inr rfl⟩))
      (fun a i => blocks (y ⟨.inr (.inl (a, u)), Or.inl rfl⟩) i) (x ⟨u, rfl⟩) then 1 else 0
  · exact ∏ i : Fin (p a), T a v
      (fun e => blocks (y ⟨.inr (.inr ⟨a, e.val⟩), e.property.imp
        (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))))
        (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))))⟩) i)
      (fun u => blocks (y ⟨.inr (.inl (a, u.val)),
        Or.inr (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))) u.property)⟩) i)

end Tables

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_CrossingProfileSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Description and expanded size of a profile

A histogram of a `j`-letter word over an `A`-letter alphabet can be sent as
`A * ⌈log₂(j+1)⌉` bits. For a fixed identity, the profile wiring reads
linearly many bit positions and evaluates linearly many of the original local
tables. The constants below count all selector, feeder and internal cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Profiles attainable by the given word length and alphabet. -/
def profiles (A j : ℕ) : Finset (Fin A → ℕ) := Finset.univ.image (@histogram A j)

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_CrossingProfiles
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The shortening rule at every multiplicity

The single finite identity in Lemma 3.3 generates every profile required in
Definition 3.1. All histograms share the same positive saving fraction. The
underlying site and cable sets are independent of the number of copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open scoped BigOperators
variable {D m : ℕ} {K : Type*} [Field K]

theorem terminal_ball (port : Fin D × Bool) : ‖antipodalPosition port‖ ≤ 1 := by
  rcases port with ⟨i,b⟩
  cases b <;> simp [antipodalPosition]

/-- The concrete profile wiring rule of a paid identity. The topology has
one selector spoke per physical terminal, independent of the multiplicity. -/
noncomputable def profile (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    Network D (Fin D × Bool) (fun _ => j * m) :=
  Profile.network e.net antipodalPosition terminal_ball j p

/-- Local selector, routing, and original one-copy tables of the profile. -/
noncomputable def profileTables (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) : (e.profile j p).Tables K :=
  Profile.tables e.net antipodalPosition terminal_ball j p first e.table

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_CrossingNormalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalizing the existence of a shortening

Definition 3.1 provides one finite exact identity, a uniform positive saving and
one placed network for every ordered histogram sum. Even if the latter networks
are arbitrary, their number at multiplicity `j` is polynomial in `j`. One sufficiently
large `j` pays for a fresh selector on every terminal. At the new width, the explicit
profile construction realizes the additional fixed-configuration and wiring
requirements of Definition 3.1. In particular, testing existence by a paid identity
is exact in both branches of the dichotomy in §§14–15.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

variable {K : Type*} [Field K] {D m : ℕ}

/-- The finite one-copy identity and all of its uniformly shorter histogram contractions.
The witnesses here can choose any placed realization of each histogram. The normalization
theorem produces witnesses using the explicit fixed wiring in `PaidIdentity.profile`. -/
structure ProfileShortening (K : Type*) [Field K] (D m : ℕ) where
  /-- Number of terms of the starting identity. -/
  count : ℕ
  /-- One-copy summands. -/
  term : Fin count → Network D (Fin D × Bool) (fun _ => m)
  /-- Field entries at the sites of a one-copy summand. -/
  table : ∀ a, (term a).Tables K
  placed : ∀ a, (term a).PlacedAt antipodalPosition
  identity : ∀ x, antipodalTensor K D m x = ∑ a, (term a).value (table a) x
  /-- Uniform fractional saving. -/
  saving : ℝ
  saving_pos : 0 < saving
  /-- Realization of each attainable histogram on the original terminal positions. -/
  realization : ∀ j, 0 < j → ∀ p ∈ Profile.profiles count j,
    ∃ N : Network D (Fin D × Bool) (fun _ => j*m), ∃ T : N.Tables K,
      N.PlacedAt antipodalPosition ∧ N.cost ≤ (1-saving) * (2*D*m*j) ∧
      ∀ x, N.value T x = ∑ w : Fin j → Fin count with Profile.histogram w = p,
        ∏ i, (term (w i)).value (table (w i)) (Profile.externalBlock x i)

/-- The existential shortening condition, including the positive width and the lower
bound of two on the number of directions. -/
def HasProfileShortening (K : Type*) [Field K] : Prop :=
  ∃ D ≥ 2, ∃ m > 0, Nonempty (ProfileShortening K D m)

end Crossing

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_ModelInterpretedGate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining shared operands in arbitrary target rings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Interpreted

open VPVNP

variable {R σ A : Type*} [Ring A] {n m : ℕ} (s : R → A) (x : σ → A)

/-- A value in the target ring is available as an input, scalar, or gate output. -/
def HasWire (p : Program R σ n) (f : A) : Prop :=
  ∃ r : Ref R σ n, r.read s x (p.run s x) = f

/-- Every operand of the first program can be reused in the second. -/
def Preserves (p : Program R σ n) (q : Program R σ m) : Prop :=
  ∀ f, HasWire s x p f → HasWire s x q f

end Interpreted

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_ModelGateExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a circuit while retaining its available operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Homogenize

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n m : ℕ}

/-- A formal polynomial is already available as an input, scalar, or gate output. -/
def HasWire (p : Program R σ n) (f : MvPolynomial σ R) : Prop :=
  ∃ r : Ref R σ n, r.read C X (p.run C X) = f

/-- Every operand of the first program can be reused in the second. -/
def Preserves (p : Program R σ n) (q : Program R σ m) : Prop :=
  ∀ f, HasWire p f → HasWire q f

end Homogenize

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_ModelGroundImage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Border size using circuits with constants in the ground field

Section 2.1 takes the circuit image over the algebraic closure of the ground
field. This file compares that image with the Zariski closure of outputs of
circuits whose constants lie in the ground field. A lower bound for the
geometric image gives the same gate-count lower bound for this second model.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {F σ : Type*} [Field F]

/-- Least size using the Zariski closure of the degree components of actual
circuits whose constants are drawn from `F`. -/
noncomputable def groundBorderSize (d : ℕ) (p : MvPolynomial σ F) : ℕ := by
  classical
  exact Nat.find (show ∃ s, geometricApprox d s p from ⟨_, geometricApprox_circuitSize d p⟩)

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_UniversalMachine
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The coefficient machine of “VP and VNP differ over every field”, §1.1

We fix two two-way tapes over the alphabet blank, zero, one (codes 0, 1, 2). States 0 and 1
halt with rejection and acceptance. The running states start at 2. Every transition writes
one symbol on each tape, moves each head by at most one cell and enters its target state.

The prefix is the table's bit length in unary (`1^k 0`) followed by exactly `k` bits. Inside
that table each natural-number field is also unary. The empty table has no running states and
starts in the accepting state. Otherwise the first field is the number of running states minus
one. The remaining fields give all nine rows for each running state, ordered by state, first
head and second head. Each row is a branch count (0, 1 or 2) followed by that many records.
A record lists target, first symbol, first move, second symbol, second move. Moves 0, 1 and 2
mean stay, left and right. All fields are literal. Both tapes start with the head at cell 0,
and the first tape carries the complete input, including the program prefix.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- The tape alphabet encodes blank, binary zero and binary one as 0, 1 and 2. -/
abbrev Symbol := Fin 3
/-- A finite binary input, including its literal program prefix. -/
abbrev Word := List Bool

/-- `target = 0` rejects, `target = 1` accepts, and `target = 2 + i` enters running state `i`. -/
structure Instruction (extra : ℕ) where
  /-- The state entered after the writes and head movements. -/
  target : Fin (extra + 2)
  /-- Symbol written under the first head. -/
  firstSymbol : Symbol
  /-- First-head movement, in the order stay, left, right. -/
  firstMove : Fin 3
  /-- Symbol written under the second head. -/
  secondSymbol : Symbol
  /-- Second-head movement, in the order stay, left, right. -/
  secondMove : Fin 3

/-- Each branch occupies its own slot, even if two transitions are identical. -/
inductive Branches (extra : ℕ)
  | stop
  | one (a : Instruction extra)
  | two (a b : Instruction extra)

/-- A finite nondeterministic table with a row for each running state and symbol pair. -/
structure Program where
  /-- Number of states besides the two halting states. -/
  extra : ℕ
  /-- Transition lists ordered by state, first-head symbol, then second-head symbol. -/
  rows : List (Branches extra)
  rows_length : rows.length = extra * 9

/-- The state and both head-centered tapes at one instant of a computation. -/
structure Config (extra : ℕ) where
  /-- The current running or halting state. -/
  state : Fin (extra + 2)
  /-- The tape that initially holds the input word. -/
  firstTape : Turing.Tape Symbol
  /-- The initially blank work tape. -/
  secondTape : Turing.Tape Symbol

/-- The empty table is the machine that starts already halted in acceptance. -/
def emptyProgram : Program := ⟨0, [], rfl⟩

/-- Start at the first running state with the complete input on the first tape.
The empty table starts in the accepting state. -/
def initial (p : Program) (input : Word) : Config p.extra where
  state := if h : p.extra = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  firstTape := Turing.Tape.mk₁ (input.map fun b => if b then 2 else 1)
  secondTape := Turing.Tape.mk₁ []

/-- Look up the transition slots for the current running state and the two scanned symbols. -/
def branches (p : Program) (c : Config p.extra) : Branches p.extra :=
  p.rows[(c.state.val - 2) * 9 + c.firstTape.head.val * 3 + c.secondTape.head.val]?.getD .stop

/-- Write at the head and then carry out its specified movement. -/
def updateTape (t : Turing.Tape Symbol) (write : Symbol) (move : Fin 3) :=
  let t' := t.write write
  match move.val with
  | 0 => t'
  | 1 => t'.move .left
  | _ => t'.move .right

/-- Apply one chosen transition to both tapes and enter its target state. -/
def advance {extra : ℕ} (c : Config extra) (a : Instruction extra) : Config extra where
  state := a.target
  firstTape := updateTape c.firstTape a.firstSymbol a.firstMove
  secondTape := updateTape c.secondTape a.secondSymbol a.secondMove

/-- The unary field for a number, including the terminating zero. -/
def unary (k : ℕ) : Word := List.replicate k true ++ [false]

def readUnary : Word → Option (ℕ × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (fun (k, rest) => (k + 1, rest)) <$> readUnary xs

theorem readUnary_append (k : ℕ) (xs : Word) :
    readUnary (unary k ++ xs) = some (k, xs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (fun (j, rest) => (j + 1, rest)) <$> readUnary (unary k ++ xs) = _
    rw [ih]
    rfl

/-- Read all unary fields in the table. A last field with no terminator fails. -/
def readFields : Word → Option (List ℕ)
  | [] => some []
  | false :: xs => (0 :: ·) <$> readFields xs
  | true :: xs => do
    let k :: rest ← readFields xs | none
    return (k + 1) :: rest

def checkFin (m k : ℕ) : Option (Fin m) :=
  if h : k < m then some ⟨k, h⟩ else none

def readInstruction (extra : ℕ) : List ℕ → Option (Instruction extra × List ℕ)
  | q :: x :: u :: y :: v :: rest => do
    let target ← checkFin (extra + 2) q
    let firstSymbol ← checkFin 3 x
    let firstMove ← checkFin 3 u
    let secondSymbol ← checkFin 3 y
    let secondMove ← checkFin 3 v
    return (⟨target, firstSymbol, firstMove, secondSymbol, secondMove⟩, rest)
  | _ => none

def readBranch (extra : ℕ) : List ℕ → Option (Branches extra × List ℕ)
  | 0 :: xs => some (.stop, xs)
  | 1 :: xs => do
    let (a, rest) ← readInstruction extra xs
    return (.one a, rest)
  | 2 :: xs => do
    let (a, rest) ← readInstruction extra xs
    let (b, tail) ← readInstruction extra rest
    return (.two a b, tail)
  | _ => none

def readRows (extra : ℕ) : ℕ → List ℕ → Option (List (Branches extra) × List ℕ)
  | 0, xs => some ([], xs)
  | count + 1, xs => do
    let (b, rest) ← readBranch extra xs
    let (bs, tail) ← readRows extra count rest
    return (b :: bs, tail)

def decodeTable (table : Word) : Option Program := do
  match ← readFields table with
  | [] => return emptyProgram
  | k :: xs =>
    let extra := k + 1
    let (rows, []) ← readRows extra (extra * 9) xs | none
    if h : rows.length = extra * 9 then return ⟨extra, rows, h⟩ else none

/-- Decode just the program prefix. The payload is unrestricted. -/
def decode (input : Word) : Option Program := do
  let (len, rest) ← readUnary input
  if len ≤ rest.length then decodeTable (rest.take len) else none

/-- The five integer fields that encode a single instruction. -/
def instructionFields {extra : ℕ} (a : Instruction extra) : List ℕ :=
  [a.target, a.firstSymbol, a.firstMove, a.secondSymbol, a.secondMove]

/-- Encode the number of branches followed by their instructions in slot order. -/
def branchFields {extra : ℕ} : Branches extra → List ℕ
  | .stop => [0]
  | .one a => 1 :: instructionFields a
  | .two a b => 2 :: (instructionFields a ++ instructionFields b)

/-- Serialize the table with no implicit rows or unbounded instructions. -/
def tableBits (p : Program) : Word :=
  if p.extra = 0 then [] else ((p.extra - 1) :: p.rows.flatMap branchFields).flatMap unary

/-- A literal prefix, independent of the subsequent payload. -/
def programPrefix (p : Program) : Word := unary (tableBits p).length ++ tableBits p

theorem readFields_unary (k : ℕ) (xs : Word) :
    readFields (unary k ++ xs) = (k :: ·) <$> readFields xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (do
      let j :: rest ← readFields (unary k ++ xs) | none
      return (j + 1) :: rest) = _
    rw [ih]
    cases readFields xs <;> rfl

theorem readFields_encode (xs : List ℕ) : readFields (xs.flatMap unary) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, readFields_unary, ih]

theorem readInstruction_encode {extra : ℕ} (a : Instruction extra) (xs : List ℕ) :
    readInstruction extra (instructionFields a ++ xs) = some (a, xs) := by
  cases a
  simp [instructionFields, readInstruction, checkFin]

theorem readBranch_encode {extra : ℕ} (b : Branches extra) (xs : List ℕ) :
    readBranch extra (branchFields b ++ xs) = some (b, xs) := by
  cases b <;> simp [branchFields, readBranch, List.append_assoc, readInstruction_encode]

theorem readRows_encode {extra : ℕ} (bs : List (Branches extra)) (xs : List ℕ) :
    readRows extra bs.length (bs.flatMap branchFields ++ xs) = some (bs, xs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons, List.append_assoc, readRows, readBranch_encode, ih]

theorem decodeTable_encode (p : Program) : decodeTable (tableBits p) = some p := by
  rcases p with ⟨extra, rows, hrows⟩
  cases extra with
  | zero =>
    have : rows = [] := List.length_eq_zero_iff.mp (by simpa using hrows)
    subst rows
    rfl
  | succ k =>
    have h := readRows_encode rows []
    simp only [List.append_nil, hrows] at h
    simp [tableBits, decodeTable, readFields_unary, readFields_encode, h, hrows]

/-- Decoding the self-delimiting prefix recovers the exact machine, on every payload. -/
theorem decode_programPrefix (p : Program) (payload : Word) :
    decode (programPrefix p ++ payload) = some p := by
  simp [decode, programPrefix, List.append_assoc, readUnary_append, decodeTable_encode]

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_ChoiceWitness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Canonical accepting-path witnesses

For the counting polynomial in §1.1 of *VP and VNP differ over every field*, we use
one Boolean choice for every machine step. This is the combinatorial counting identity
that lets the VNP summand verify one candidate path deterministically.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- One choice bit per step. A single transition consumes zero, and an early halt
accepts only the all-zero unused suffix. The two instructions in a branch have
separate bits even when they induce the same successor configuration. -/
def acceptsChoices (p : Program) : (t : ℕ) → Config p.extra → (Fin t → Bool) → Bool
  | 0, c, _ => decide (c.state.val = 1)
  | t + 1, c, w =>
    if c.state.val = 1 then decide (w = fun _ => false) else if c.state.val = 0 then false else
      match branches p c with
      | .stop => false
      | .one a => !w 0 && acceptsChoices p t (advance c a) (Fin.tail w)
      | .two a b => acceptsChoices p t (advance c (if w 0 then b else a)) (Fin.tail w)

/-- Enter rejection without further tape operations. -/
def reject {extra : ℕ} (c : Config extra) : Config extra := { c with state := 0 }

/-- Consume a single witness bit. Invalid choices enter the rejecting state, which is
absorbing. An accepting halt survives precisely the zero padding of a canonical witness. -/
def choiceStep (p : Program) (c : Config p.extra) (bit : Bool) : Config p.extra :=
  if c.state.val = 1 then if bit then reject c else c
  else if c.state.val = 0 then c
  else match branches p c with
    | .stop => reject c
    | .one a => if bit then reject c else advance c a
    | .two a b => advance c (if bit then b else a)

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_SignedPaths
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The signed path count in §2.2

We use the self-delimiting two-tape program format of `VPVNP.UniversalMachine`. A halt in
state one returns minus one when the work tape head reads binary one (symbol two), and plus
one otherwise. State zero, malformed inputs and timeouts return zero. A Boolean string has
one slot per tick. At deterministic steps and after a halt, only zero is valid padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP.UniversalMachine

/-- Signed output observed at the end of a clocked run. -/
def haltOutput {extra : ℕ} (c : Config extra) : ℤ :=
  if c.state.val = 1 then (if c.secondTape.head = 2 then -1 else 1) else 0

/-- Sum of the signed leaves in the binary computation tree, including a halt at time zero. -/
def signedPaths (p : Program) : ℕ → Config p.extra → ℤ
  | 0, c => haltOutput c
  | fuel + 1, c =>
    if c.state.val = 1 then haltOutput c else if c.state.val = 0 then 0 else
      match branches p c with
      | .stop => 0
      | .one a => signedPaths p fuel (advance c a)
      | .two a b => signedPaths p fuel (advance c a) + signedPaths p fuel (advance c b)

/-- A single deterministically verified witness for the coefficient of input `x`. -/
def signedWitness {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) : ℤ :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => haltOutput ((List.ofFn w).foldl (choiceStep p) (initial p (List.ofFn x)))

/-- The integer coefficient `U*_n(x)` in (2.1) of the border-circuit paper. -/
def signedCount {n : ℕ} (x : Fin n → Bool) : ℤ :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => signedPaths p (n ^ 100) (initial p (List.ofFn x))

/-- A witness is weighted by one of the three allowed signed outputs. -/
theorem abs_signedWitness_le {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    |signedWitness x w| ≤ 1 := by
  cases h : decode (List.ofFn x) <;> simp only [signedWitness, h, haltOutput]
  · decide
  · split_ifs <;> decide

/-- The verifier returns exactly one of the three output labels permitted by the manuscript. -/
theorem signedWitness_values {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    signedWitness x w = 0 ∨ signedWitness x w = 1 ∨ signedWitness x w = -1 :=
  Int.abs_le_one_iff.mp (abs_signedWitness_le x w)

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_PairedFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paired variables for the universal counting polynomial

In equation (1.1) of *VP and VNP differ over every field*, the monomial for a word
`x` takes precisely one variable from each pair, with the second index recording its bit.
The coefficient and degree calculations hold for every coefficient function over a
commutative semiring.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- The polynomial in (1.1), with `u` providing its coefficients. -/
noncomputable def pairedPolynomial (u : (Fin n → Bool) → R) : MvPolynomial (Fin n × Bool) R :=
  ∑ x, C (u x) * ∏ j, X (j, x j)

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_SignedFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The signed polynomial of equation (2.1)

Every monomial chooses one variable at each bit position. Its integer coefficient
counts positive halts minus negative halts under the `n ^ 100` simulated-step clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- The signed universal path-count polynomial on the paired bit variables. -/
noncomputable def Pstar (n : ℕ) : MvPolynomial (Fin n × Bool) ℤ :=
  VPVNP.pairedPolynomial signedCount

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_Classes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Nonuniform arithmetic complexity classes

A family is indexed by its length. Its variables may be any finite type at that length.
The bounds are asymptotic, with an exponent and a leading constant independent of the
length. Circuits compute formal polynomials, and only Boolean witness variables are
specialized to field elements in the definition of VNP.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

/-- There are fixed natural numbers `A`, `d` and `N` such that `f n ≤ A * n^d` for every `n ≥
N`. -/
def PolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineDecodeCanonical
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recognizing the program prefix

A successful decode consumes exactly the canonical prefix of the returned machine. The length of
that prefix bounds the state space to be represented by a verifier on a fixed input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

theorem readUnary_canonical {input rest : Word} {k : ℕ}
    (h : readUnary input = some (k, rest)) : input = unary k ++ rest := by
  induction input generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b xs ih =>
    cases b with
    | false =>
      simp [readUnary] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | true =>
      obtain ⟨⟨j, ys⟩, hj, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [ih hj]
      rfl

theorem readFields_canonical {input : Word} {fields : List ℕ}
    (h : readFields input = some fields) : input = fields.flatMap unary := by
  induction input generalizing fields with
  | nil =>
    simp [readFields] at h
    subst fields
    rfl
  | cons b xs ih =>
    cases b with
    | false =>
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih hy]
      rfl
    | true =>
      simp only [readFields] at h
      obtain ⟨ks, hk, heq⟩ := Option.bind_eq_some_iff.mp h
      cases ks with
      | nil => contradiction
      | cons j ys =>
        change some ((j + 1) :: ys) = some fields at heq
        obtain rfl := Option.some.inj heq
        rw [ih hk]
        rfl

theorem checkFin_canonical {m k : ℕ} {a : Fin m} (h : checkFin m k = some a) :
    k = a.val := by
  unfold checkFin at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · contradiction

theorem readInstruction_canonical {extra : ℕ} {xs tail : List ℕ} {a : Instruction extra}
    (h : readInstruction extra xs = some (a, tail)) : xs = instructionFields a ++ tail := by
  unfold readInstruction at h
  split at h
  · obtain ⟨target, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨first, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨move₁, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨second, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨move₂, hv, eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    simp [instructionFields, checkFin_canonical hq, checkFin_canonical hx,
      checkFin_canonical hu, checkFin_canonical hy, checkFin_canonical hv]
  · contradiction

theorem readBranch_canonical {extra : ℕ} {xs tail : List ℕ} {b : Branches extra}
    (h : readBranch extra xs = some (b, tail)) : xs = branchFields b ++ tail := by
  unfold readBranch at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  · obtain ⟨⟨a, rest⟩, ha, heq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [readInstruction_canonical ha]
    rfl
  · obtain ⟨⟨a, rest⟩, ha, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c, last⟩, hc, heq⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [readInstruction_canonical ha, readInstruction_canonical hc]
    simp [branchFields, List.append_assoc]
  · contradiction

theorem readRows_canonical {extra count : ℕ} {xs tail : List ℕ} {bs : List (Branches extra)}
    (h : readRows extra count xs = some (bs, tail)) : xs = bs.flatMap branchFields ++ tail := by
  induction count generalizing xs bs with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | succ count ih =>
    obtain ⟨⟨b, rest⟩, hb, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rows, last⟩, hr, heq⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [readBranch_canonical hb, ih hr]
    simp [List.flatMap_cons, List.append_assoc]


theorem decodeTable_canonical {bits : Word} {p : Program}
    (h : decodeTable bits = some p) : bits = tableBits p := by
  obtain ⟨fields, hfields, heq⟩ := Option.bind_eq_some_iff.mp h
  rw [readFields_canonical hfields]
  cases fields with
  | nil =>
    change some emptyProgram = some p at heq
    obtain rfl := Option.some.inj heq
    rfl
  | cons k xs =>
    obtain ⟨⟨rows, tail⟩, hrows, hp⟩ := Option.bind_eq_some_iff.mp heq
    cases tail with
    | cons _ _ => contradiction
    | nil =>
      change (if h : rows.length = (k + 1) * 9 then some ⟨k + 1, rows, h⟩ else none) =
        some p at hp
      split at hp
      · obtain rfl := Option.some.inj hp
        simpa [tableBits] using congrArg (fun ns => (k :: ns).flatMap unary)
          (readRows_canonical hrows)
      · contradiction

/-- An input successfully decodes to a given program exactly when it begins with that program's
self-delimiting code. -/
theorem decode_eq_some_iff {input : Word} {p : Program} :
    decode input = some p ↔ ∃ payload, input = programPrefix p ++ payload := by
  constructor
  · intro h
    obtain ⟨⟨len, rest⟩, hlen, hp⟩ := Option.bind_eq_some_iff.mp h
    change (if len ≤ rest.length then decodeTable (rest.take len) else none) = some p at hp
    split at hp
    next hle =>
      have ht := decodeTable_canonical hp
      have hl : (tableBits p).length = len := by simp [← ht, hle]
      refine ⟨rest.drop len, ?_⟩
      rw [readUnary_canonical hlen, programPrefix, hl, List.append_assoc, ← ht,
        List.take_append_drop]
    next => contradiction
  · rintro ⟨payload, rfl⟩
    exact decode_programPrefix p payload

theorem row_fields_length {extra : ℕ} (rows : List (Branches extra)) :
    rows.length ≤ (rows.flatMap branchFields).length := by
  induction rows with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hb : 1 ≤ (branchFields b).length := by cases b <;> simp [branchFields]
    omega

theorem unary_fields_length (fields : List ℕ) :
    fields.length ≤ (fields.flatMap unary).length := by
  induction fields with
  | nil => rfl
  | cons k fields ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, unary,
      List.length_replicate]
    change _ ≤ k + 1 + _
    omega

/-- A nonempty table spends one unary bit per running state in its header and at least nine bits
per running state on its rows. The empty table satisfies the same bound. -/
theorem tableBits_length_ge (p : Program) : 10 * p.extra ≤ (tableBits p).length := by
  by_cases h : p.extra = 0
  · simp [h]
  · have h₁ := row_fields_length p.rows
    have h₂ := unary_fields_length (p.rows.flatMap branchFields)
    rw [p.rows_length] at h₁
    simp only [tableBits, ite_eq_right h, List.flatMap_cons, List.length_append, unary,
      List.length_replicate]
    change _ ≤ p.extra - 1 + 1 + _
    omega

/-- A decoded program occupies a unary-framed prefix of length at least twenty bits per running
state, plus the terminator. -/
theorem decoded_state_bound {p : Program} {input : Word} (h : decode input = some p) :
    20 * p.extra + 1 ≤ input.length := by
  obtain ⟨payload, rfl⟩ := decode_eq_some_iff.mp h
  have htable := tableBits_length_ge p
  simp only [List.length_append, programPrefix, unary, List.length_replicate]
  change _ ≤ (tableBits p).length + 1 + (tableBits p).length + payload.length
  omega

theorem decoded_extra_le_length {p : Program} {input : Word} (h : decode input = some p) :
    p.extra ≤ input.length := by
  have := decoded_state_bound h
  omega

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineDecodeMatch
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_cons _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_nil _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Literal substring tests for the universal machine

The table interpreter tests an encoded field or row at a specified position
in its input. Every bit is checked by an input literal. An empty word can match
at the end of the input, and any test that extends past the input fails.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

def literal {n : ℕ} (i : Fin n) (b : Bool) : Expr (Fin n) :=
  if b then .input i else .not (.input i)

theorem eval_literal {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (literal i b).eval x = true ↔ x i = b := by
  cases b <;> simp [literal, Expr.eval]

/-- Conjunction of the literals of `word`, starting at zero-based position `j`. -/
def matchAt (n j : ℕ) : Word → Expr (Fin n)
  | [] => .const (decide (j ≤ n))
  | b :: word =>
    if hj : j < n then .and (literal ⟨j, hj⟩ b) (matchAt n (j + 1) word)
    else .const false

theorem eval_matchAt_drop {n : ℕ} (x : Fin n → Bool) (j : ℕ) (word : Word) :
    (matchAt n j word).eval x = true ↔ j ≤ n ∧ ∃ t, (List.ofFn x).drop j = word ++ t := by
  induction word generalizing j with
  | nil => simp [matchAt, Expr.eval]
  | cons b word ih =>
    by_cases hj : j < n
    · have hj' : j < (List.ofFn x).length := by simpa using hj
      rw [List.drop_eq_getElem_cons hj']
      simp [matchAt, Expr.eval, hj, eval_literal, ih, hj.le, Nat.succ_le_of_lt hj]
    · have hd : (List.ofFn x).drop j = [] :=
        List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hj)
      simp [matchAt, hj, Expr.eval, hd]

/-- The input contains `word` after a prefix of length `j`. -/
def MatchAt (input : Word) (j : ℕ) (word : Word) : Prop :=
  ∃ s t, input = s ++ word ++ t ∧ s.length = j

theorem matchAt_iff_drop (input : Word) (j : ℕ) (word : Word) :
    MatchAt input j word ↔ j ≤ input.length ∧ ∃ t, input.drop j = word ++ t := by
  constructor
  · rintro ⟨s, t, rfl, rfl⟩
    exact ⟨by simp, t, by simp [List.append_assoc]⟩
  · rintro ⟨hj, t, ht⟩
    exact ⟨input.take j, t, by rw [List.append_assoc, ← ht, List.take_append_drop],
      by simp [hj]⟩

theorem MatchAt.end_le {input word : Word} {j : ℕ} (h : MatchAt input j word) :
    j + word.length ≤ input.length := by
  obtain ⟨s, t, rfl, rfl⟩ := h
  simp

/-- Matching two adjacent words is equivalent to matching their concatenation. -/
theorem matchAt_append_iff (input : Word) (j : ℕ) (a b : Word) :
    MatchAt input j (a ++ b) ↔ MatchAt input j a ∧ MatchAt input (j + a.length) b := by
  constructor
  · rintro ⟨s, t, rfl, rfl⟩
    exact ⟨⟨s, b ++ t, by simp [List.append_assoc], rfl⟩,
      ⟨s ++ a, t, by simp [List.append_assoc], by simp⟩⟩
  · rintro ⟨⟨s, rest, rfl, rfl⟩, hb⟩
    obtain ⟨_, t, ht⟩ := (matchAt_iff_drop _ _ _).mp hb
    have hrest : rest = b ++ t := by
      rw [← List.length_append, List.drop_left] at ht
      exact ht
    exact ⟨s, t, by simp [hrest, List.append_assoc], rfl⟩

/-- Acceptance is exactly occurrence of the specified word after a prefix of length `j`. -/
theorem eval_matchAt {n : ℕ} (x : Fin n → Bool) (j : ℕ) (word : Word) :
    (matchAt n j word).eval x = true ↔ MatchAt (List.ofFn x) j word := by
  rw [eval_matchAt_drop, matchAt_iff_drop, List.length_ofFn]

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineRowCount
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Counting literal machine rows

Each instruction chooses a target state and four ternary fields. A transition
row contains zero, one, or two ordered instructions, and a repeated instruction
in a two-branch row is allowed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

def instructionEquiv (extra : ℕ) :
    Instruction extra ≃ Fin (extra + 2) × Fin 3 × Fin 3 × Fin 3 × Fin 3 where
  toFun a := (a.target, a.firstSymbol, a.firstMove, a.secondSymbol, a.secondMove)
  invFun := fun (q, x, u, y, v) => ⟨q, x, u, y, v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeInstruction (extra : ℕ) : Fintype (Instruction extra) :=
  Fintype.ofEquiv _ (instructionEquiv extra).symm

@[simp] theorem card_instruction (extra : ℕ) :
    Fintype.card (Instruction extra) = (extra + 2) * 81 := by
  rw [Fintype.card_congr (instructionEquiv extra)]
  simp

def branchesEquiv (extra : ℕ) :
    Branches extra ≃ Unit ⊕ Instruction extra ⊕ Instruction extra × Instruction extra where
  toFun
    | .stop => .inl ()
    | .one a => .inr (.inl a)
    | .two a b => .inr (.inr (a, b))
  invFun
    | .inl () => .stop
    | .inr (.inl a) => .one a
    | .inr (.inr (a, b)) => .two a b
  left_inv b := by cases b <;> rfl
  right_inv b := by rcases b with ⟨⟩ | a | ⟨a, c⟩ <;> rfl

instance instFintypeBranches (extra : ℕ) : Fintype (Branches extra) :=
  Fintype.ofEquiv _ (branchesEquiv extra).symm

@[simp] theorem card_branches (extra : ℕ) :
    Fintype.card (Branches extra) = 1 + (extra + 2) * 81 + ((extra + 2) * 81) ^ 2 := by
  rw [Fintype.card_congr (branchesEquiv extra)]
  simp [pow_two, Nat.add_assoc]

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineDecodeRows
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_cons _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_nil _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One row of the table interpreter

For each possible row ending at a specified input position, the expression
tests its literal encoding and the preceding position's reachability wire.
The row predicate can restrict the transition record for a particular lookup.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Concatenated unary fields of one machine row, including the branch count. -/
def rowBits {extra : ℕ} (b : Branches extra) : Word := (branchFields b).flatMap unary

theorem tableBits_rows (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) (h : p.extra ≠ 0) :
    tableBits p = unary (p.extra - 1) ++ p.rows.flatMap rowBits := by
  simp only [tableBits, ite_eq_right h, List.flatMap_cons, List.flatMap_assoc]
  rfl

def rowStart {n : ℕ} (j : Fin (n + 1)) (len : ℕ) : Fin (n + 1) :=
  ⟨j.val - len, lt_of_le_of_lt (Nat.sub_le ..) j.isLt⟩

def rowOption {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) : Expr (Fin n ⊕ Fin (n + 1)) :=
  if keep b = true ∧ (rowBits b).length ≤ j.val then
    let i := rowStart j (rowBits b).length
    .and (.input (.inr i)) ((matchAt n i.val (rowBits b)).rename Sum.inl)
  else .const false

theorem rowOption_eval {n extra : ℕ} (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (b : Branches extra) (x : Fin n → Bool) (prev : Fin (n + 1) → Bool) :
    (rowOption j keep b).eval (Sum.elim x prev) = true ↔
      ∃ i : Fin (n + 1), keep b = true ∧ prev i = true ∧
        i.val + (rowBits b).length = j.val ∧ MatchAt (List.ofFn x) i.val (rowBits b) := by
  by_cases h : keep b = true ∧ (rowBits b).length ≤ j.val
  · simp only [rowOption, ite_eq_left h, Expr.eval, Sum.elim_inr, Expr.eval_rename, Sum.elim_inl,
      Bool.and_eq_true, eval_matchAt]
    constructor
    · rintro ⟨hp, hm⟩
      exact ⟨rowStart j _, h.1, hp, Nat.sub_add_cancel h.2, hm⟩
    · rintro ⟨i, _, hp, hi, hm⟩
      have e : i = rowStart j (rowBits b).length := Fin.ext (by change i.val = j.val - _; omega)
      subst i
      exact ⟨hp, hm⟩
  · simp only [rowOption, ite_eq_right h, Expr.eval, Bool.false_eq_true, false_iff]
    rintro ⟨i, hk, _, hi, _⟩
    exact h ⟨hk, by omega⟩

/-- Reachability of a row endpoint, using the previous layer's start-position wires. -/
noncomputable def rowStep (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool) :
    Expr (Fin n ⊕ Fin (n + 1)) :=
  Expr.disjoin (Finset.univ.toList.map (rowOption j keep))

theorem rowStep_eval (n extra : ℕ) (j : Fin (n + 1)) (keep : Branches extra → Bool)
    (x : Fin n → Bool) (prev : Fin (n + 1) → Bool) :
    (rowStep n extra j keep).eval (Sum.elim x prev) = true ↔
      ∃ (b : Branches extra) (i : Fin (n + 1)), keep b = true ∧ prev i = true ∧
        i.val + (rowBits b).length = j.val ∧ MatchAt (List.ofFn x) i.val (rowBits b) := by
  simp [rowStep, Expr.eval_disjoin_true, rowOption_eval]

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineDecodeWire
attribute [-instance] _root_.OAI.Computability.VPVNP.UniversalMachine.instFintypeBranches _root_.OAI.Computability.VPVNP.UniversalMachine.instFintypeInstruction
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.UniversalMachine.card_branches _root_.OAI.Computability.VPVNP.UniversalMachine.card_instruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The output wires of the coefficient machine's table decoder

A wire can test validity, recognize the empty program, or request a specific instruction at a
specific row and branch. A request records both tape updates and the target state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

/-- The target state and the two symbol-and-motion pairs tested by an instruction query at
input length `n`. -/
abbrev InstructionKey (n : ℕ) := Fin (n + 2) × Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- A decoder output testing validity, the empty program, or the instruction in a specific
transition slot. -/
inductive DecoderWire (n : ℕ)
  | valid
  | empty
  | slot (row : Fin (9 * n)) (branch : Bool) (key : InstructionKey n)
  deriving DecidableEq, Fintype

/-- Read one branch slot of a row. A one-branch row uses the false slot. -/
def rowInstruction {extra : ℕ} : Branches extra → Bool → Option (Instruction extra)
  | .stop, _ => none
  | .one a, false => some a
  | .one _, true => none
  | .two a _, false => some a
  | .two _ b, true => some b

/-- The queried target, writes, and movements all agree with the literal instruction, comparing
target indices by value. -/
def KeyMatches {n extra : ℕ} (k : InstructionKey n) (a : Instruction extra) : Prop :=
  a.target.val = k.1.val ∧ a.firstSymbol = k.2.1 ∧ a.firstMove = k.2.2.1 ∧
    a.secondSymbol = k.2.2.2.1 ∧ a.secondMove = k.2.2.2.2

instance instDecidableKeyMatches {n extra : ℕ} (k : InstructionKey n) (a : Instruction extra) :
    Decidable (KeyMatches k a) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The predicate on a decoded program expressed by a particular decoder output wire. -/
def wireHolds {n : ℕ} (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) : DecoderWire n → Prop
  | .valid => True
  | .empty => p.extra = 0
  | .slot i c k =>
    ∃ row a, p.rows[i.val]? = some row ∧ rowInstruction row c = some a ∧ KeyMatches k a

/-- The global check on the running state count for the requested output. -/
def queryAllowed {n : ℕ} : DecoderWire n → ℕ → Prop
  | .valid, _ => True
  | .empty, extra => extra = 0
  | .slot i _ _, extra => i.val < 9 * extra

instance instDecidableQueryAllowed {n : ℕ} (q : DecoderWire n) (extra : ℕ) : Decidable (queryAllowed q extra) := by
  cases q <;> unfold queryAllowed <;> infer_instance

/-- Local constraint at the indexed row. -/
def keepRow {n extra : ℕ} : DecoderWire n → ℕ → Branches extra → Bool
  | .valid, _, _ | .empty, _, _ => true
  | .slot i c k, j, b => if j = i.val then
      (rowInstruction b c).any fun a => decide (KeyMatches k a)
    else true

/-- Every indexed row passes the requested decoder test, including the queried branch when its
row is reached. -/
def RowsKeep {n extra : ℕ} (q : DecoderWire n) (rows : List (Branches extra)) : Prop :=
  ∀ (i : ℕ) (b : Branches extra), rows[i]? = some b → keepRow q i b = true

theorem query_iff {n : ℕ} (q : DecoderWire n) (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) :
    wireHolds p q ↔ queryAllowed q p.extra ∧ RowsKeep q p.rows := by
  cases q with
  | valid | empty => simp [wireHolds, queryAllowed, RowsKeep, keepRow]
  | slot i c k =>
    constructor
    · rintro ⟨b, a, hrow, ha, hk⟩
      have hi : i.val < p.rows.length := (List.getElem?_eq_some_iff.mp hrow).1
      refine ⟨by simpa [queryAllowed, p.rows_length, Nat.mul_comm] using hi, ?_⟩
      intro j b' hb'
      by_cases hj : j = i.val
      · subst j
        rw [hrow] at hb'
        cases hb'
        simp [keepRow, ha, hk]
      · simp [keepRow, hj]
    · rintro ⟨hi, h⟩
      have hlen : i.val < p.rows.length := by simpa [queryAllowed, p.rows_length, Nat.mul_comm] using hi
      let b := p.rows[i.val]
      have hb : p.rows[i.val]? = some b := List.getElem?_eq_getElem hlen
      have ha := h i.val b hb
      cases hx : rowInstruction b c with
      | none => simp [keepRow, hx] at ha
      | some a =>
        exact ⟨b, a, hb, hx, by simpa [keepRow, hx] using ha⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineDecodeLanguage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A dynamic program for reading the table

Fix the declared table length and the number of running states. After reading each row,
the parser marks the offsets at which the first rows could have ended. A requested slot
constrains just the indexed row. After the prescribed number of rows the marks stay fixed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

/-- Bits preceding the rows of a nonempty table, or the length field for an empty one. -/
def header (len extra : ℕ) : Word :=
  unary len ++ if extra = 0 then [] else unary (extra - 1)

theorem rowsKeep_snoc {n extra : ℕ} (q : DecoderWire n)
    (rows : List (Branches extra)) (b : Branches extra) :
    RowsKeep q (rows ++ [b]) ↔ RowsKeep q rows ∧ keepRow q rows.length b = true := by
  constructor
  · intro h
    refine ⟨?_, h rows.length b (by simp)⟩
    intro i b' hi
    exact h i b' (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1, hi])
  · rintro ⟨h, hlast⟩ i b' hi
    by_cases hlt : i < rows.length
    · exact h i b' (by rwa [List.getElem?_append_left hlt] at hi)
    · have hib := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_append, List.length_singleton] at hib
      have heq : i = rows.length := by omega
      subst i
      simp only [List.getElem?_concat_length, Option.some.injEq] at hi
      exact hi ▸ hlast

/-- Position reached by the first `min t (9*extra)` rows, when their bits agree with the input. -/
def Reach {n : ℕ} (input : Word) (q : DecoderWire n) (len extra t pos : ℕ) : Prop :=
  ∃ rows : List (Branches extra), rows.length = min t (9 * extra) ∧ RowsKeep q rows ∧
    pos = (header len extra ++ rows.flatMap rowBits).length ∧
    MatchAt input 0 (header len extra ++ rows.flatMap rowBits)

theorem Reach_zero {n : ℕ} {input : Word} (q : DecoderWire n) (len extra pos : ℕ) :
    Reach input q len extra 0 pos ↔
      pos = (header len extra).length ∧ MatchAt input 0 (header len extra) := by
  simp [Reach, RowsKeep]

theorem Reach_succ_of_le {n : ℕ} {input : Word} (q : DecoderWire n) (len extra t pos : ℕ)
    (h : 9 * extra ≤ t) :
    Reach input q len extra (t+1) pos ↔ Reach input q len extra t pos := by
  simp only [Reach, min_eq_right h, min_eq_right (Nat.le_succ_of_le h)]

theorem Reach_succ_of_lt {n : ℕ} {input : Word} (q : DecoderWire n) (len extra t pos : ℕ)
    (h : t < 9 * extra) :
    Reach input q len extra (t+1) pos ↔
      ∃ (b : Branches extra) (i : Fin (input.length+1)),
        keepRow q t b = true ∧ Reach input q len extra t i.val ∧
          i.val + (rowBits b).length = pos ∧ MatchAt input i.val (rowBits b) := by
  simp only [Reach, min_eq_left (Nat.succ_le_of_lt h), min_eq_left h.le]
  constructor
  · rintro ⟨allRows, hlen, hkeep, hpos, hword⟩
    obtain rfl | ⟨rows, b, rfl⟩ := List.eq_nil_or_concat' allRows
    · simp at hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hlen : rows.length = t := by omega
    obtain ⟨hrows, hb⟩ := (rowsKeep_snoc q rows b).mp hkeep
    let prefixWord := header len extra ++ rows.flatMap rowBits
    have he : header len extra ++ (rows ++ [b]).flatMap rowBits = prefixWord ++ rowBits b := by
      simp [prefixWord, List.flatMap_append, List.append_assoc]
    rw [he] at hpos hword
    obtain ⟨hp, hm⟩ := (matchAt_append_iff input 0 prefixWord (rowBits b)).mp hword
    have hbound := hp.end_le
    exact ⟨b, ⟨prefixWord.length, by omega⟩, hlen ▸ hb, ⟨rows, hlen, hrows, rfl, hp⟩,
      by simpa using hpos.symm, by simpa using hm⟩
  · rintro ⟨b, i, hb, ⟨rows, hlen, hrows, hi, hp⟩, hpos, hm⟩
    let prefixWord := header len extra ++ rows.flatMap rowBits
    have he : header len extra ++ (rows ++ [b]).flatMap rowBits = prefixWord ++ rowBits b := by
      simp [prefixWord, List.flatMap_append, List.append_assoc]
    refine ⟨rows ++ [b], by simp [hlen], (rowsKeep_snoc q rows b).mpr ⟨hrows, hlen ▸ hb⟩, ?_, ?_⟩
    · rw [he, List.length_append, ← hpos, hi]
    · apply (he ▸ (matchAt_append_iff input 0 prefixWord (rowBits b))).mpr
      exact ⟨hp, by simpa [hi, prefixWord] using hm⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineDecodeFinish
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness of the completed row scan

The final endpoint has to agree with both the number of bits actually scanned and the outer
unary length. Together these checks identify exactly the canonical prefix of a valid machine.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

theorem header_rows (len : ℕ) (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) :
    header len p.extra ++ p.rows.flatMap rowBits = unary len ++ tableBits p := by
  by_cases h : p.extra = 0
  · have hrows : p.rows = [] := List.length_eq_zero_iff.mp (by simp [p.rows_length, h])
    simp [header, h, hrows, tableBits]
  · simp [header, h, tableBits_rows p h, List.append_assoc]

theorem length_programPrefix (p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program) :
    (programPrefix p).length = 2 * (tableBits p).length + 1 := by
  simp [programPrefix, unary]
  omega

/-- Finishing at the end of the announced table length is equivalent to successful decoding
of a program satisfying the requested wire. -/
theorem finished_iff {n : ℕ} (x : Fin n → Bool) (q : DecoderWire n) :
    (∃ len extra : Fin (n + 1), queryAllowed q extra ∧ ∃ pos : Fin (n + 1),
      pos.val = 2 * len.val + 1 ∧ Reach (List.ofFn x) q len extra (9 * n) pos) ↔
      ∃ p, decode (List.ofFn x) = some p ∧ wireHolds p q := by
  constructor
  · rintro ⟨len, extra, hq, pos, hend, rows, hcount, hkeep, hpos, hmatch⟩
    have he : extra.val ≤ n := Nat.lt_succ_iff.mp extra.isLt
    have hr : rows.length = extra.val * 9 := by
      rw [hcount, min_eq_right (Nat.mul_le_mul_left 9 he), Nat.mul_comm]
    let p : _root_.OAI.Computability.VPVNP.UniversalMachine.Program := ⟨extra.val, rows, hr⟩
    have hword : header len extra ++ rows.flatMap rowBits = unary len ++ tableBits p :=
      header_rows len p
    rw [hword, List.length_append] at hpos
    have hul : (unary len).length = len.val + 1 := by simp [unary]
    have hlen : len.val = (tableBits p).length := by omega
    rw [hword, hlen] at hmatch
    obtain ⟨_, payload, hp⟩ := (matchAt_iff_drop _ _ _).mp hmatch
    exact ⟨p, decode_eq_some_iff.mpr ⟨payload, by simpa [programPrefix] using hp⟩,
      (query_iff q p).mpr ⟨hq, hkeep⟩⟩
  · rintro ⟨p, hd, hq⟩
    obtain ⟨payload, hinput⟩ := decode_eq_some_iff.mp hd
    have hprefix : (programPrefix p).length ≤ n := by
      have h := congrArg List.length hinput
      simp only [List.length_ofFn, List.length_append] at h
      omega
    have hbits : (tableBits p).length ≤ n := by rw [length_programPrefix] at hprefix; omega
    have he : p.extra ≤ n := by simpa using decoded_extra_le_length hd
    obtain ⟨hallowed, hkeep⟩ := (query_iff q p).mp hq
    refine ⟨⟨_, Nat.lt_succ_of_le hbits⟩, ⟨_, Nat.lt_succ_of_le he⟩, hallowed,
      ⟨_, Nat.lt_succ_of_le hprefix⟩, length_programPrefix p, p.rows, ?_, hkeep, ?_, ?_⟩
    · rw [p.rows_length, min_eq_right (Nat.mul_le_mul_left 9 he), Nat.mul_comm]
    · rw [header_rows]
      rfl
    · rw [header_rows]
      exact ⟨[], payload, hinput, rfl⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_BooleanTranscript
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boolean gate transcripts

Section 1.1 of *VP and VNP differ over every field* represents a deterministic
Boolean verifier by summing a product of local consistency tests over all gate
values. Each gate in the verifier may reuse any previously computed gate. On
Boolean inputs the product singles out its unique transcript over every field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BooleanTranscript

variable {σ R S : Type*} {n : ℕ}

/-- AND and NOT with topologically ordered references, a complete Boolean gate basis. -/
inductive Gate (σ : Type*) (n : ℕ) where
  | and (a b : Ref Bool σ n)
  | not (a : Ref Bool σ n)

/-- Compute the Boolean result of an AND or NOT gate from its referenced inputs and earlier
wires. -/
def Gate.eval (input : σ → Bool) (wires : Fin n → Bool) : Gate σ n → Bool
  | .and a b => a.read id input wires && b.read id input wires
  | .not a => !(a.read id input wires)

/-- A Boolean program built by adjoining one gate at a time. Each new gate can refer to all
preceding gates. -/
inductive Program (σ : Type*) : ℕ → Type _ where
  | nil : Program σ 0
  | snoc {n : ℕ} (p : Program σ n) (g : Gate σ n) : Program σ (n + 1)

/-- The Boolean value at each gate after running the program on the given inputs. -/
def Program.run (input : σ → Bool) : {n : ℕ} → Program σ n → Fin n → Bool
  | _, .nil => Fin.elim0
  | _, .snoc p g => Fin.snoc (p.run input) (g.eval input (p.run input))

/-- A Boolean program together with the reference whose bit is returned to the verifier. -/
structure Circuit (σ : Type*) (n : ℕ) where
  /-- The ordered gates whose computed bits form the transcript. -/
  program : Program σ n
  /-- The input, Boolean constant, or gate bit chosen as the circuit's result. -/
  output : Ref Bool σ n

/-- Evaluate the program on the Boolean input and read its designated output bit. -/
def Circuit.eval (c : Circuit σ n) (input : σ → Bool) : Bool :=
  c.output.read id input (c.program.run input)

end BooleanTranscript

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineCook
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Fragment.toCircuit_eval _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.toCircuit_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boolean circuits for the gate-transcript verifier

The Cook–Levin compiler uses numbered wires and the AND/OR/NOT basis.
Translate its output to the AND/NOT basis of the VNP transcript construction,
with a bound of four gates per original gate and arbitrary input pinning.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CookCircuit

open BinPackingGames.Foundations.Complexity

variable {σ : Type*}

/-- The translated program and the current translation of each source wire. -/
structure Builder (σ : Type*) where
  size : ℕ
  program : BooleanTranscript.Program σ size
  wire : ℕ → Ref Bool σ size

def Builder.read (b : Builder σ) (x : σ → Bool) (i : ℕ) : Bool :=
  (b.wire i).read id x (b.program.run x)

theorem read_ref (b : Builder σ) (x : σ → Bool) (i : ℕ) :
    (b.wire i).read id x (b.program.run x) = b.read x i := rfl

def weaken {n : ℕ} : Ref Bool σ n → Ref Bool σ (n + 1)
  | .const v => .const v
  | .var i => .var i
  | .gate i => .gate i.castSucc

theorem read_weaken {n : ℕ} (r : Ref Bool σ n) (x : σ → Bool)
    (v : Fin n → Bool) (w : Bool) :
    (weaken r).read id x (Fin.snoc v w) = r.read id x v := by
  cases r <;> simp [weaken, Ref.read]

/-- Write one translated gate at the specified source-wire address. -/
def emit (b : Builder σ) (i : ℕ) (g : BooleanTranscript.Gate σ b.size) :
    Builder σ where
  size := b.size + 1
  program := b.program.snoc g
  wire := Function.update (fun j => weaken (b.wire j)) i (.gate (Fin.last b.size))

theorem emit_read_self (b : Builder σ) (i : ℕ) (g : BooleanTranscript.Gate σ b.size)
    (x : σ → Bool) : (emit b i g).read x i = g.eval x (b.program.run x) := by
  simp [emit, Builder.read, Ref.read, BooleanTranscript.Program.run]

theorem emit_read_other (b : Builder σ) (i j : ℕ) (h : j ≠ i)
    (g : BooleanTranscript.Gate σ b.size) (x : σ → Bool) :
    (emit b i g).read x j = b.read x j := by
  simp [emit, Builder.read, Function.update_of_ne h, BooleanTranscript.Program.run, read_weaken]

/-- Temporary wires of the De Morgan expansion lie above every live source wire. -/
def next (b : Builder σ) (i : ℕ) : CookLevin.Gate → Builder σ
  | .const v => { b with wire := Function.update b.wire i (.const v) }
  | .not a => emit b i (.not (b.wire a))
  | .and a c => emit b i (.and (b.wire a) (b.wire c))
  | .or a c =>
    let p := emit b (i + 1) (.not (b.wire a))
    let q := emit p (i + 2) (.not (p.wire c))
    let r := emit q (i + 3) (.and (q.wire (i + 1)) (q.wire (i + 2)))
    emit r i (.not (r.wire (i + 3)))

theorem next_read_other (b : Builder σ) (g : CookLevin.Gate) (x : σ → Bool)
    {i j : ℕ} (hj : j < i) : (next b i g).read x j = b.read x j := by
  have h0 : j ≠ i := Nat.ne_of_lt hj
  have h1 : j ≠ i + 1 := by omega
  have h2 : j ≠ i + 2 := by omega
  have h3 : j ≠ i + 3 := by omega
  cases g with
  | const v => simp [next, Builder.read, Function.update_of_ne h0]
  | not a | and a c | or a c =>
    simp only [next, emit_read_other _ _ _ h0, emit_read_other _ _ _ h1,
      emit_read_other _ _ _ h2, emit_read_other _ _ _ h3]

theorem next_read_self (b : Builder σ) (g : CookLevin.Gate) (x : σ → Bool)
    (i : ℕ) (hg : g.Bounded i) : (next b i g).read x i = g.eval (b.read x) := by
  cases g with
  | const v => simp [next, Builder.read, Ref.read, CookLevin.Gate.eval]
  | not a | and a c =>
    rw [next, emit_read_self]
    rfl
  | or a c =>
    have hc : c < i := hg.2
    have h1 : c ≠ i + 1 := by omega
    have h2 : i + 1 ≠ i + 2 := by omega
    simp only [next, emit_read_self, BooleanTranscript.Gate.eval, CookLevin.Gate.eval,
      read_ref, emit_read_other _ _ _ h2, emit_read_other _ _ _ h1]
    cases b.read x a <;> cases b.read x c <;> rfl

def compile (start : ℕ) (b : Builder σ) : List CookLevin.Gate → Builder σ
  | [] => b
  | g :: gs => compile (start + 1) (next b start g) gs

theorem compile_correct (gs : List CookLevin.Gate) (start : ℕ) (b : Builder σ)
    (h : CookLevin.Ordered start gs) (x : σ → Bool) (A : ℕ → Bool)
    (ha : ∀ j < start, b.read x j = A j) :
    ∀ j < start + gs.length, (compile start b gs).read x j = CookLevin.run start gs A j := by
  induction gs generalizing start b A with
  | nil => simpa [compile, CookLevin.run] using ha
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := (CookLevin.ordered_cons _ _ _).mp h
    apply fun j hj => ih (start + 1) (next b start g) hgs
      (Function.update A start (g.eval A)) ?_ j (by simp only [List.length_cons] at hj; omega)
    intro j hj
    by_cases he : j = start
    · subst j
      rw [Function.update_self, next_read_self _ _ _ _ hg]
      exact CookLevin.Gate.eval_congr _ hg _ _ ha
    · rw [Function.update_of_ne he, next_read_other _ _ _ (by omega)]
      exact ha _ (by omega)

/-- Each primary source input can be either an input variable or a Boolean constant. -/
def initial {n : ℕ} (pins : Fin n → σ ⊕ Bool) : Builder σ where
  size := 0
  program := .nil
  wire j := if hj : j < n then (pins ⟨j, hj⟩).elim .var .const else .const false

/-- Size of the compiled AND/NOT verifier circuit. -/
def transcriptSize (C : CookLevin.Circuit) : ℕ :=
  (compile C.inputs (initial (fun i : Fin C.inputs => Sum.inl i)) C.gates).size

theorem compile_size_eq {τ : Type*} (gs : List CookLevin.Gate) (start : ℕ)
    (b : Builder σ) (c : Builder τ) (h : b.size = c.size) :
    (compile start b gs).size = (compile start c gs).size := by
  induction gs generalizing start b c with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    cases g <;> simp only [next, emit, h]

/-- Compile an ordered Boolean circuit while substituting inputs or constants. -/
def toTranscriptWith (C : CookLevin.Circuit) (pins : Fin C.inputs → σ ⊕ Bool) :
    BooleanTranscript.Circuit σ (transcriptSize C) :=
  let b := compile C.inputs (initial pins) C.gates
  let he : b.size = transcriptSize C := compile_size_eq C.gates _ _ _ rfl
  he ▸ (⟨b.program, b.wire C.output⟩ : BooleanTranscript.Circuit σ b.size)

theorem eval_cast {n m : ℕ} (h : n = m) (c : BooleanTranscript.Circuit σ n)
    (x : σ → Bool) : ((h ▸ c : BooleanTranscript.Circuit σ m).eval x) = c.eval x := by
  cases h
  rfl

/-- Input pinning and gate translation agree with ordinary Boolean evaluation on every input. -/
theorem toTranscriptWith_eval (C : CookLevin.Circuit) (pins : Fin C.inputs → σ ⊕ Bool)
    (x : σ → Bool) :
    (toTranscriptWith C pins).eval x = C.eval (fun i => (pins i).elim x id) := by
  have hc := compile_correct C.gates C.inputs (initial pins) C.ordered x
    (CookLevin.inputEnv (fun i => (pins i).elim x id)) (by
      intro j hj
      cases hh : pins ⟨j, hj⟩ <;> simp [initial, Builder.read, CookLevin.inputEnv, hj, hh, Ref.read])
    C.output C.output.isLt
  exact (eval_cast _ _ x).trans hc

end CookCircuit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineNetwork
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling finite arrays of local Boolean formulas

The coefficient verifier in §1.1 parses a table and then simulates one chosen transition
per clock tick. This interface indexes the existing Cook–Levin circuit compiler by named
finite types, so that table fields, tape cells, and input bits can be used directly as wire
indices. A layer preserves sharing between all previous gates.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

/-- Boolean expressions over the live wires of a verifier circuit. -/
abbrev Expr := StatementCircuit.Expr

/-- An array of live wire references in a circuit whose free inputs are indexed by `σ`. -/
structure Frame (σ τ : Type*) [Fintype σ] [Fintype τ] where
  /-- The gate fragment and its live wire references, with the input and output index types
  enumerated by finite ordinals. -/
  core : CircuitBatch.Frame (Fintype.card σ) (Fintype.card τ)

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Read the value of a chosen live wire under an assignment to the free inputs. -/
noncomputable def eval (f : Frame σ τ) (x : σ → Bool) (i : τ) : Bool :=
  f.core.eval (x ∘ (Fintype.equivFin σ).symm) (Fintype.equivFin τ i)

/-- Number of gates already emitted into the frame's circuit fragment. -/
def size (f : Frame σ τ) : ℕ := f.core.fragment.gates.length

/-- The gate-free frame that selects its live wires directly from the inputs. -/
noncomputable def initial (wire : τ → σ) : Frame σ τ :=
  ⟨CircuitBatch.Frame.initial (Fintype.equivFin σ ∘ wire ∘ (Fintype.equivFin τ).symm)⟩

@[simp] theorem initial_eval (wire : τ → σ) (x : σ → Bool) (i : τ) :
    (initial wire).eval x i = x (wire i) := by simp [initial, eval]

@[simp] theorem initial_size (wire : τ → σ) : (initial wire).size = 0 := rfl

/-- Append a batch of Boolean expressions over the current live wires and expose their outputs
as the next frame. -/
noncomputable def step (f : Frame σ τ) (es : ρ → Expr τ) : Frame σ ρ :=
  ⟨f.core.step (fun i => (es ((Fintype.equivFin ρ).symm i)).rename (Fintype.equivFin τ))⟩

@[simp] theorem step_eval (f : Frame σ τ) (es : ρ → Expr τ) (x : σ → Bool) (i : ρ) :
    (f.step es).eval x i = (es i).eval (f.eval x) := by
  simp [step, eval, CircuitBatch.Frame.step_eval]
  rfl

/-- Perform a sequence of indexed expression batches, retaining all previously emitted gates. -/
noncomputable def steps (f : Frame σ τ) (es : ℕ → τ → Expr τ) : ℕ → Frame σ τ
  | 0 => f
  | t + 1 => (steps f es t).step (es t)

@[simp] theorem steps_zero (f : Frame σ τ) (es : ℕ → τ → Expr τ) : f.steps es 0 = f := rfl

theorem steps_succ (f : Frame σ τ) (es : ℕ → τ → Expr τ) (t : ℕ) :
    f.steps es (t + 1) = (f.steps es t).step (es t) := rfl

/-- Select live outputs without emitting any gates. -/
noncomputable def select (f : Frame σ τ) (wire : ρ → τ) : Frame σ ρ :=
  ⟨⟨f.core.fragment, f.core.wires ∘ Fintype.equivFin τ ∘ wire ∘ (Fintype.equivFin ρ).symm⟩⟩

@[simp] theorem select_size (f : Frame σ τ) (wire : ρ → τ) : (f.select wire).size = f.size := rfl

@[simp] theorem select_eval (f : Frame σ τ) (wire : ρ → τ) (x : σ → Bool) (i : ρ) :
    (f.select wire).eval x i = f.eval x (wire i) := by
  simp [select, eval, CircuitBatch.Frame.eval]

/-- Retain free inputs alongside a block's outputs for later layers. -/
noncomputable def withInput (f : Frame σ τ) : Frame σ (σ ⊕ τ) :=
  ⟨⟨f.core.fragment, fun j => ((Fintype.equivFin (σ ⊕ τ)).symm j).elim
    (fun i => Fin.castLE (Nat.le_add_right _ _) (Fintype.equivFin σ i))
    (fun i => f.core.wires (Fintype.equivFin τ i))⟩⟩

@[simp] theorem withInput_size (f : Frame σ τ) : f.withInput.size = f.size := rfl

@[simp] theorem withInput_eval_inl (f : Frame σ τ) (x : σ → Bool) (i : σ) :
    f.withInput.eval x (.inl i) = x i := by
  simp [withInput, eval, CircuitBatch.Frame.eval, CircuitBatch.Fragment.evalWires_input]

@[simp] theorem withInput_eval_inr (f : Frame σ τ) (x : σ → Bool) (i : τ) :
    f.withInput.eval x (.inr i) = f.eval x i := by
  simp [withInput, eval, CircuitBatch.Frame.eval]

/-- Designate a live wire as the output of the AND/NOT transcript circuit. -/
noncomputable def circuitSize (f : Frame σ τ) (out : τ) : ℕ :=
  CookCircuit.transcriptSize (f.core.toCircuit (Fintype.equivFin τ out))

/-- Compile one selected output of the gate fragment as a single-output Boolean transcript
circuit. -/
noncomputable def circuit (f : Frame σ τ) (out : τ) :
    BooleanTranscript.Circuit σ (f.circuitSize out) :=
  CookCircuit.toTranscriptWith (f.core.toCircuit (Fintype.equivFin τ out))
    (Sum.inl ∘ (Fintype.equivFin σ).symm)

@[simp] theorem circuit_eval (f : Frame σ τ) (out : τ) (x : σ → Bool) :
    (f.circuit out).eval x = f.eval x out :=
  CookCircuit.toTranscriptWith_eval _ _ _

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineDecodeNetwork
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boolean circuit for decoding a literal transition table

The circuit simultaneously tests candidate lengths and state counts. For each output
query it stores a bit at each possible endpoint of the prefix parsed so far. One
layer consumes a complete transition row. Once a candidate has consumed all its
rows, later layers copy its bits. The final disjunction checks the endpoint against
the outer length header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

abbrev Offset (n : ℕ) := Fin (n + 1)

abbrev DecodeState (n : ℕ) :=
  Fin n ⊕ (DecoderWire n × Offset n × Offset n × Offset n)

def beginExpr (n : ℕ) : DecodeState n → Expr (Fin n)
  | .inl i => .input i
  | .inr (_, len, extra, pos) =>
    if pos.val = (header len extra).length then matchAt n 0 (header len extra) else .const false

noncomputable def nextExpr (n t : ℕ) : DecodeState n → Expr (DecodeState n)
  | .inl i => .input (.inl i)
  | .inr (q, len, extra, pos) =>
    if t < 9 * extra.val then
      (rowStep n extra pos (keepRow q t)).rename
        (Sum.elim Sum.inl (fun i => .inr (q, len, extra, i)))
    else .input (.inr (q, len, extra, pos))

noncomputable def parse (n t : ℕ) : Frame (Fin n) (DecodeState n) :=
  ((Frame.initial id).step (beginExpr n)).steps (nextExpr n) t

theorem parse_eval {n : ℕ} (x : Fin n → Bool) (t : ℕ) :
    (∀ i, (parse n t).eval x (.inl i) = x i) ∧
    (∀ (q : DecoderWire n) (len extra pos : Offset n),
      (parse n t).eval x (.inr (q, len, extra, pos)) = true ↔
        Reach (List.ofFn x) q len extra t pos) := by
  induction t with
  | zero =>
    have hx : (Frame.initial id : Frame (Fin n) (Fin n)).eval x = x := by
      funext i
      simp
    constructor
    · intro i
      simp [parse, beginExpr, Expr.eval, hx]
    · intro q len extra pos
      rw [Reach_zero]
      by_cases hp : pos.val = (header len extra).length <;>
        simp [parse, beginExpr, hp, hx, Expr.eval, eval_matchAt]
  | succ t ih =>
    have hstep : parse n (t + 1) = (parse n t).step (nextExpr n t) := rfl
    constructor
    · intro i
      simpa [hstep, nextExpr, Expr.eval] using ih.1 i
    · intro q len extra pos
      rw [hstep, Frame.step_eval]
      by_cases ht : t < 9 * extra.val
      · have he : (fun i : Fin n ⊕ Offset n =>
              (parse n t).eval x (Sum.elim Sum.inl (fun j => .inr (q, len, extra, j)) i)) =
            Sum.elim x (fun j => (parse n t).eval x (.inr (q, len, extra, j))) := by
          funext i
          cases i with
          | inl i => exact ih.1 i
          | inr i => rfl
        simp only [nextExpr, ite_eq_left ht, Expr.eval_rename, he, rowStep_eval, ih.2]
        rw [Reach_succ_of_lt q len extra t pos ht]
        constructor <;> rintro ⟨b, i, hb, hi, hp, hm⟩ <;>
          exact ⟨b, ⟨i.val, by simpa using i.isLt⟩, hb, hi, hp, hm⟩
      · simpa only [nextExpr, ite_eq_right ht, Expr.eval,
          Reach_succ_of_le q len extra t pos (Nat.le_of_not_gt ht)] using ih.2 q len extra pos

def endpointExpr {n : ℕ} (q : DecoderWire n) :
    Offset n × Offset n × Offset n → Expr (DecodeState n)
  | (len, extra, pos) =>
    if queryAllowed q extra ∧ pos.val = 2 * len.val + 1 then .input (.inr (q, len, extra, pos))
    else .const false

noncomputable def finishExpr {n : ℕ} (q : DecoderWire n) : Expr (DecodeState n) :=
  Expr.disjoin (Finset.univ.toList.map (endpointExpr q))

theorem finishExpr_eval {n : ℕ} (q : DecoderWire n) (s : DecodeState n → Bool) :
    (finishExpr q).eval s = true ↔
    ∃ len extra : Offset n, queryAllowed q extra ∧
      ∃ pos : Offset n, pos.val = 2 * len.val + 1 ∧ s (.inr (q, len, extra, pos)) = true := by
  simp only [finishExpr, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨⟨len, extra, pos⟩, h⟩
    simp only [endpointExpr] at h
    split at h
    · rename_i hp
      exact ⟨len, extra, hp.1, pos, hp.2, h⟩
    · contradiction
  · rintro ⟨len, extra, hq, pos, hp, h⟩
    exact ⟨⟨len, extra, pos⟩, by simpa [endpointExpr, hq, hp, Expr.eval] using h⟩

/-- Decode every output bit of the literal table from the same input fragment. -/
noncomputable def decoder (n : ℕ) : Frame (Fin n) (DecoderWire n) :=
  (parse n (9 * n)).step finishExpr

/-- Every accepted bit describes the unique program parsed from the input. -/
theorem decoder_eval_iff {n : ℕ} (x : Fin n → Bool) (q : DecoderWire n) :
    (decoder n).eval x q = true ↔ ∃ p, decode (List.ofFn x) = some p ∧ wireHolds p q := by
  simp only [decoder, Frame.step_eval, finishExpr_eval, (parse_eval x (9 * n)).2]
  exact finished_iff x q

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineSimulation
attribute [-instance] _root_.OAI.Computability.VPVNP.UniversalMachine.instFintypeBranches _root_.OAI.Computability.VPVNP.UniversalMachine.instFintypeInstruction _root_.OAI.Computability.VPVNP.VerifierMachineDecode.instDecidableKeyMatches
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.UniversalMachine.card_branches _root_.OAI.Computability.VPVNP.UniversalMachine.card_instruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite tape windows for the coefficient verifier

For a run of at most `r` steps, keep `2*r+1` cells of each tape centered at its
current head. A move shifts this array by one, reading a blank at the outside
edge. The cells with distance at most the remaining running time continue to
agree with the unbounded two-way tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- A cell of the finite tape window of radius `r`, numbered from the left edge. -/
abbrev WindowCell (r : ℕ) := Fin (2 * r + 1)
/-- The symbol stored at each cell of a finite head-centered tape window. -/
abbrev WindowTape (r : ℕ) := WindowCell r → Symbol

/-- The cell scanned by the head in a radius-`r` window. -/
def windowCenter (r : ℕ) : WindowCell r := ⟨r, by omega⟩

/-- The old cell which moves into a given position after a head motion. -/
def shiftSource {r : ℕ} (move : Fin 3) (i : WindowCell r) : Option (WindowCell r) :=
  match move.val with
  | 0 => some i
  | 1 => if i.val = 0 then none else some ⟨i.val - 1, by have := i.isLt; omega⟩
  | _ => if h : i.val + 1 < 2 * r + 1 then some ⟨i.val + 1, h⟩ else none

/-- Write the head cell, then move the head and shift the whole window. -/
def windowUpdate {r : ℕ} (old : WindowTape r) (write move : Fin 3) (i : WindowCell r) : Symbol :=
  match shiftSource move i with
  | none => 0
  | some j => if j = windowCenter r then write else old j

/-- A machine configuration restricted to the two tape windows used by the bounded verifier. -/
structure WindowConfig (extra r : ℕ) where
  /-- Current running or halting state in the window simulation. -/
  state : Fin (extra + 2)
  /-- The head-centered window of the input tape. -/
  firstTape : WindowTape r
  /-- The head-centered window of the work tape. -/
  secondTape : WindowTape r

/-- State bits, followed by the symbol bits of the two finite tape windows. -/
abbrev WindowRegister (n r : ℕ) := Fin (n + 2) ⊕ (Bool × WindowCell r × Symbol)

/-- Boolean tests for the current state at each candidate state index and for each candidate
symbol at every represented cell of either tape. -/
def registerEncoding {n e r : ℕ} (c : WindowConfig e r) : WindowRegister n r → Bool
  | .inl q => decide (c.state.val = q.val)
  | .inr (false, i, s) => decide (c.firstTape i = s)
  | .inr (true, i, s) => decide (c.secondTape i = s)

/-- Look up the literal transition row using the current state and the symbols at both window
centers. -/
def windowBranches {r : ℕ} (p : Program) (c : WindowConfig p.extra r) : Branches p.extra :=
  p.rows[(c.state.val - 2) * 9 + (c.firstTape (windowCenter r)).val * 3 +
    (c.secondTape (windowCenter r)).val]?.getD .stop

/-- Select a branch using the path bit. A deterministic row accepts only the false choice bit. -/
def chosenInstruction {extra : ℕ} (row : Branches extra) (bit : Bool) :
    Option (Instruction extra) :=
  match row with
  | .stop => none
  | .one a => if bit then none else some a
  | .two a b => some (if bit then b else a)

/-- Select the next instruction of a running configuration from the literal table and path bit. -/
def windowInstruction {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bit : Bool) :
    Option (Instruction p.extra) :=
  if 2 ≤ c.state.val then chosenInstruction (windowBranches p c) bit else none

/-- Apply one instruction, updating the state and recentering both finite tape windows after
their head moves. -/
def windowAdvance {extra r : ℕ} (c : WindowConfig extra r) (a : Instruction extra) :
    WindowConfig extra r where
  state := a.target
  firstTape := windowUpdate c.firstTape a.firstSymbol a.firstMove
  secondTape := windowUpdate c.secondTape a.secondSymbol a.secondMove

/-- One deterministic step, including rejection of invalid choices and nonzero padding. -/
def windowStep {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bit : Bool) :
    WindowConfig p.extra r :=
  match windowInstruction p c bit with
  | some a => windowAdvance c a
  | none => { c with state := if c.state.val = 1 ∧ bit = false then 1 else 0 }

/-- Signed displacement of a window cell from the head. -/
def windowOffset {r : ℕ} (i : WindowCell r) : ℤ := (i.val : ℤ) - r

/-- Agreement on all cells reachable in the remaining `t` transitions. -/
def TapeAgrees {r : ℕ} (t : ℕ) (w : WindowTape r) (c : Turing.Tape Symbol) : Prop :=
  ∀ i, -(t : ℤ) ≤ windowOffset i → windowOffset i ≤ t → w i = c.nth (windowOffset i)

/-- The finite and unbounded configurations have the same state, and their two tapes agree at
every represented offset between minus t and t, inclusive. -/
structure WindowAgrees {extra r : ℕ} (t : ℕ) (w : WindowConfig extra r) (c : Config extra) :
    Prop where
  state : w.state = c.state
  first : TapeAgrees t w.firstTape c.firstTape
  second : TapeAgrees t w.secondTape c.secondTape

theorem TapeAgrees.head {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees t w c) : w (windowCenter r) = c.head := by
  simpa [windowOffset, windowCenter] using h (windowCenter r) (by simp [windowOffset, windowCenter])
    (by simp [windowOffset, windowCenter])

theorem TapeAgrees.mono {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees (t + 1) w c) : TapeAgrees t w c :=
  fun i hlo hhi => h i (by omega) (by omega)

theorem shiftSource_inside {r t : ℕ} (hr : t + 1 ≤ r) (m : Fin 3) (i : WindowCell r)
    (hlo : -(t : ℤ) ≤ windowOffset i) (hhi : windowOffset i ≤ t) :
    ∃ j, shiftSource m i = some j ∧
      windowOffset j = windowOffset i + (if m.val = 0 then 0 else if m.val = 1 then -1 else 1) := by
  unfold windowOffset at *
  have hi := i.isLt
  rcases m with ⟨m, hm⟩
  match m with
  | 0 => exact ⟨i, rfl, by simp⟩
  | 1 =>
    have hpos : i.val ≠ 0 := by omega
    exact ⟨⟨i.val - 1, by omega⟩, by simp [shiftSource, hpos], by simp; omega⟩
  | m + 2 =>
    have hlt : i.val + 1 < 2 * r + 1 := by omega
    exact ⟨⟨i.val + 1, hlt⟩, by simp [shiftSource, hlt], by simp; omega⟩

theorem windowBranches_eq {r t : ℕ} (p : Program) {w : WindowConfig p.extra r}
    {c : Config p.extra} (h : WindowAgrees t w c) : windowBranches p w = branches p c := by
  simp [windowBranches, branches, h.state, h.first.head, h.second.head]


theorem updateTape_nth (c : Turing.Tape Symbol) (b m : Fin 3) (i : ℤ) :
    (updateTape c b m).nth i =
      (c.write b).nth (i + (if m.val = 0 then 0 else if m.val = 1 then -1 else 1)) := by
  rcases m with ⟨m, hm⟩
  match m with
  | 0 => simp [updateTape]
  | 1 => simp [updateTape, sub_eq_add_neg]
  | m + 2 => simp [updateTape]

theorem TapeAgrees.update {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees (t + 1) w c) (hr : t + 1 ≤ r) (b m : Fin 3) :
    TapeAgrees t (windowUpdate w b m) (updateTape c b m) := by
  intro i hlo hhi
  obtain ⟨j, hj, hoff⟩ := shiftSource_inside hr m i hlo hhi
  have hlo' : -(↑(t + 1 : ℕ) : ℤ) ≤ windowOffset j := by
    rw [hoff]
    split_ifs <;> omega
  have hhi' : windowOffset j ≤ (t + 1 : ℕ) := by
    rw [hoff]
    split_ifs <;> omega
  have hc : j = windowCenter r ↔ windowOffset j = 0 := by
    rw [Fin.ext_iff]
    simp only [windowCenter, windowOffset]
    omega
  rw [updateTape_nth, ← hoff, Turing.Tape.write_nth]
  simp only [windowUpdate, hj, hc, h j hlo' hhi']

theorem WindowAgrees.advance {r t extra : ℕ}
    {w : WindowConfig extra r} {c : Config extra}
    (h : WindowAgrees (t + 1) w c) (hr : t + 1 ≤ r) (a : Instruction extra) :
    WindowAgrees t (windowAdvance w a) (advance c a) :=
  ⟨rfl, h.first.update hr _ _, h.second.update hr _ _⟩

/-- One tick preserves agreement on the portion of the tape reachable by future ticks. -/
theorem windowStep_agrees {r t : ℕ} (p : Program) {w : WindowConfig p.extra r}
    {c : Config p.extra} (h : WindowAgrees (t + 1) w c) (hr : t + 1 ≤ r) (bit : Bool) :
    WindowAgrees t (windowStep p w bit) (choiceStep p c bit) := by
  have hw := windowBranches_eq p h
  by_cases ha : c.state.val = 1
  · cases bit <;> simp [windowStep, windowInstruction, choiceStep, h.state, ha] <;>
      exact ⟨by apply Fin.ext; simp [reject, ha], h.first.mono, h.second.mono⟩
  by_cases hz : c.state.val = 0
  · simp [windowStep, windowInstruction, choiceStep, h.state, hz]
    exact ⟨by apply Fin.ext; simp [hz], h.first.mono, h.second.mono⟩
  have hrun : 2 ≤ c.state.val := by omega
  simp only [windowStep, windowInstruction, choiceStep, h.state, hw, hrun, ha, hz, ite_true, if_true,
    ite_false, if_false, false_and]
  cases hb : branches p c with
  | stop => exact ⟨rfl, h.first.mono, h.second.mono⟩
  | one a =>
    cases bit
    · exact h.advance hr a
    · exact ⟨rfl, h.first.mono, h.second.mono⟩
  | two a b => exact h.advance hr _

/-- Run the machine on a finite window, consuming one bit per step. -/
def windowRun {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bits : List Bool) :
    WindowConfig p.extra r :=
  bits.foldl (windowStep p) c

theorem windowRun_agrees {r : ℕ} (p : Program) (bits : List Bool) (hr : bits.length ≤ r)
    (w : WindowConfig p.extra r) (c : Config p.extra) (h : WindowAgrees bits.length w c) :
    WindowAgrees 0 (windowRun p w bits) (bits.foldl (choiceStep p) c) := by
  induction bits generalizing w c with
  | nil => exact h
  | cons b bs ih =>
    exact ih (by simp at hr; omega) _ _ (windowStep_agrees p h hr b)

/-- Load input bits on and to the right of the first tape head. -/
def windowInitial {n : ℕ} (p : Program) (r : ℕ) (x : Fin n → Bool) :
    WindowConfig p.extra r where
  state := if h : p.extra = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  firstTape := fun i =>
    if h : r ≤ i.val ∧ i.val - r < n then if x ⟨i.val - r, h.2⟩ then 2 else 1 else 0
  secondTape := fun _ => 0

theorem tape_nth_mk₁ (xs : List Symbol) (i : ℤ) :
    (Turing.Tape.mk₁ xs).nth i = if 0 ≤ i then xs[i.toNat]?.getD 0 else 0 := by
  cases i with
  | ofNat k =>
    change (Turing.Tape.mk' (Turing.ListBlank.mk []) (Turing.ListBlank.mk xs)).nth (k : ℤ) = _
    simp [Turing.ListBlank.nth_mk]
    rw [← List.getD_default_eq_getI, List.getD_eq_getElem?_getD]
    rfl
  | negSucc k =>
    change (Turing.ListBlank.mk ([] : List Symbol)).nth k = _
    simp [Turing.ListBlank.nth_mk]

theorem windowInitial_agrees {n : ℕ} (p : Program) (r t : ℕ) (x : Fin n → Bool) :
    WindowAgrees t (windowInitial p r x) (initial p (List.ofFn x)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i _ _
    change (if h : r ≤ i.val ∧ i.val - r < n then if x ⟨i.val - r, h.2⟩ then 2 else 1 else 0)
      = (Turing.Tape.mk₁ ((List.ofFn x).map fun b => if b then (2 : Symbol) else 1)).nth (windowOffset i)
    rw [tape_nth_mk₁]
    have hto : (windowOffset i).toNat = i.val - r := by unfold windowOffset; omega
    have hnonneg : 0 ≤ windowOffset i ↔ r ≤ i.val := by unfold windowOffset; omega
    simp only [hto, hnonneg]
    by_cases hlo : r ≤ i.val
    · by_cases hhi : i.val - r < n
      · simp [hlo, hhi]
      · simp [hlo, hhi]
    · simp [hlo]
  · intro i _ _
    change 0 = (Turing.Tape.mk₁ []).nth (windowOffset i)
    simp [tape_nth_mk₁]

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineInitial
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_cons _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_nil _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count _root_.OAI.Computability.VPVNP.VerifierNetwork.Frame.step_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading the coefficient machine's Boolean registers

An initial state bit reads the decoder's empty-program flag or its complement.
At a first-tape input position the symbol-two register reads the input bit, and
the symbol-one register reads its complement.
All other cells initially contain the blank symbol.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {ι : Type*} {n r : ℕ}

/-- Initialize each one-hot register using at most a single input and a negation. -/
def initialRegisterExpr (input : Fin n → ι) (empty : ι) : WindowRegister n r → Expr ι
  | .inl q =>
    if 1 = q.val then .input empty else if 2 = q.val then .not (.input empty) else .const false
  | .inr (true, _, s) => .const (decide ((0 : Symbol) = s))
  | .inr (false, i, s) =>
    if h : r ≤ i.val ∧ i.val - r < n then
      let j : Fin n := ⟨i.val - r, h.2⟩
      if (2 : Symbol) = s then .input (input j) else if (1 : Symbol) = s then .not (.input (input j)) else .const false
    else .const (decide ((0 : Symbol) = s))

theorem initialRegisterExpr_eval (input : Fin n → ι) (empty : ι) (v : ι → Bool) (x : Fin n → Bool)
    (p : Program) (hx : ∀ i, v (input i) = x i) (he : v empty = decide (p.extra = 0))
    (j : WindowRegister n r) :
    (initialRegisterExpr input empty j).eval v = registerEncoding (windowInitial p r x) j := by
  cases j with
  | inl q =>
    have hs : (windowInitial p r x).state.val = if p.extra = 0 then 1 else 2 := by
      unfold windowInitial
      split <;> rfl
    simp only [registerEncoding, hs]
    by_cases h : p.extra = 0 <;> by_cases h₁ : 1 = q.val <;> by_cases h₂ : 2 = q.val <;>
      simp [initialRegisterExpr, h, h₁, h₂, Expr.eval, he]
    omega
  | inr reg =>
    rcases reg with ⟨b,i,s⟩
    cases b with
    | true => rfl
    | false =>
      by_cases h : r ≤ i.val ∧ i.val - r < n
      · cases hb : x ⟨i.val - r, h.2⟩ <;> by_cases h₁ : (1 : Symbol) = s <;> by_cases h₂ : (2 : Symbol) = s <;>
          simp [initialRegisterExpr, registerEncoding, windowInitial, h, h₁, h₂, Expr.eval, hx,
            hb]
        exact (by decide : (1 : Symbol) ≠ 2) (h₁.trans h₂.symm)
      · simp [initialRegisterExpr, registerEncoding, windowInitial, h, Expr.eval]

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineCell
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_cons _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_nil _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count _root_.OAI.Computability.VPVNP.VerifierNetwork.Frame.step_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One tape cell in the Boolean coefficient verifier

For a fixed candidate move, the destination reads a blank at the boundary, the written
symbol at the old head, and the old symbol at every other source. A disjunction over the
three moves selects this candidate, and a multiplexer preserves the tape on halted branches.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {ι : Type*} {r : ℕ}

/-- The symbol bit at a destination for a fixed candidate move. -/
def movedCell (old : WindowCell r → Symbol → Expr ι) (write : Symbol → Expr ι)
    (d : Fin 3) (i : WindowCell r) (s : Symbol) : Expr ι :=
  match shiftSource d i with
  | none => .const (decide ((0 : Symbol) = s))
  | some j => if j = windowCenter r then write s else old j s

/-- The new one-hot bit for symbol `s` at tape cell `i`. -/
def cellNext (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) : Expr ι :=
  Expr.mux present
    (Expr.disjoin (List.ofFn fun d => Expr.and (move d) (movedCell old write d i s)))
    (old i s)

theorem cellNext_eval_none (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (x : ι → Bool)
    (hp : present.eval x = false) :
    (cellNext old present write move i s).eval x = (old i s).eval x := by
  simp [cellNext, hp]

theorem movedCell_eval (old : WindowCell r → Symbol → Expr ι)
    (write : Symbol → Expr ι) (d : Fin 3) (i : WindowCell r) (s : Symbol)
    (x : ι → Bool) (tape : WindowTape r) (w : Symbol)
    (ho : ∀ j a, (old j a).eval x = decide (tape j = a))
    (hw : ∀ a, (write a).eval x = decide (w = a)) :
    (movedCell old write d i s).eval x = decide (windowUpdate tape w d i = s) := by
  cases h : shiftSource d i with
  | none => simp [movedCell, windowUpdate, h, Expr.eval]
  | some j =>
    by_cases hc : j = windowCenter r <;> simp [movedCell, windowUpdate, h, hc, ho, hw]

theorem cellNext_eval_some (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (x : ι → Bool)
    (tape : WindowTape r) (w d : Fin 3)
    (hp : present.eval x = true)
    (ho : ∀ j a, (old j a).eval x = decide (tape j = a))
    (hw : ∀ a, (write a).eval x = decide (w = a))
    (hm : ∀ k, (move k).eval x = decide (d = k)) :
    (cellNext old present write move i s).eval x = decide (windowUpdate tape w d i = s) := by
  simp only [cellNext, Expr.eval_mux, hp, ite_true, if_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and, Expr.eval,
    Bool.and_eq_true, hm, decide_eq_true_eq, movedCell_eval old write _ i s x tape w ho hw]
  simp

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineSelector
attribute [-instance] _root_.OAI.Computability.VPVNP.UniversalMachine.instFintypeBranches _root_.OAI.Computability.VPVNP.UniversalMachine.instFintypeInstruction
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_cons _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_nil _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count _root_.OAI.Computability.VPVNP.UniversalMachine.card_branches _root_.OAI.Computability.VPVNP.UniversalMachine.card_instruction _root_.OAI.Computability.VPVNP.VerifierNetwork.Frame.step_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selecting one transition from the decoded program

The current state and the two symbols under the heads determine a row. The next witness
bit selects its branch. The disjunction tests every possible instruction in that slot
against a Boolean predicate on its fields. It returns false for a halted state, a missing
branch, or an instruction failing the predicate.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierMachineDecode

/-- Represent an instruction in the fixed range allocated for an input of length `n`. -/
def instructionKey {e n : ℕ} (h : e ≤ n) (a : Instruction e) : InstructionKey n :=
  (a.target.castLE (by omega), a.firstSymbol, a.firstMove, a.secondSymbol, a.secondMove)

theorem keyMatches_iff {e n : ℕ} (h : e ≤ n) (a : Instruction e) (k : InstructionKey n) :
    KeyMatches k a ↔ instructionKey h a = k := by
  rcases k with ⟨q, x, u, y, v⟩
  simp [KeyMatches, instructionKey, Prod.mk.injEq, Fin.ext_iff]

abbrev SelectIndex (n : ℕ) := Fin n × Symbol × Symbol × InstructionKey n

def SelectIndex.state {n : ℕ} (z : SelectIndex n) : Fin (n + 2) :=
  ⟨z.1.val + 2, by have := z.1.isLt; omega⟩

def SelectIndex.row {n : ℕ} (z : SelectIndex n) : Fin (9 * n) :=
  ⟨z.1.val * 9 + z.2.1.val * 3 + z.2.2.1.val, by
    have := z.1.isLt
    have := z.2.1.isLt
    have := z.2.2.1.isLt
    omega⟩

variable {ι : Type*} {n r : ℕ}
variable (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
variable (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (f : InstructionKey n → Bool)

def selectTerm (z : SelectIndex n) : Expr ι :=
  .and (reg (.inl z.state))
    (.and (reg (.inr (false, windowCenter r, z.2.1)))
      (.and (reg (.inr (true, windowCenter r, z.2.2.1)))
        (.and (.const (f z.2.2.2))
          (Expr.mux choice (slots z.row true z.2.2.2) (slots z.row false z.2.2.2)))))

/-- Test whether the instruction selected by the current state, scanned symbols, and branch bit
satisfies the supplied predicate. -/
noncomputable def selectedExpr : Expr ι :=
  Expr.disjoin (Finset.univ.toList.map (selectTerm slots reg choice f))

def currentRow {e : ℕ} (c : WindowConfig e r) : ℕ :=
  (c.state.val - 2) * 9 + (c.firstTape (windowCenter r)).val * 3 +
    (c.secondTape (windowCenter r)).val

theorem rowInstruction_eq_chosen {e : ℕ} (row : Branches e) (bit : Bool) :
    rowInstruction row bit = chosenInstruction row bit := by
  cases row <;> cases bit <;> rfl

theorem windowInstruction_some (p : Program) (c : WindowConfig p.extra r)
    (bit : Bool) (a : Instruction p.extra) :
    windowInstruction p c bit = some a ↔ 2 ≤ c.state.val ∧
      ∃ row, p.rows[currentRow c]? = some row ∧ rowInstruction row bit = some a := by
  by_cases h : 2 ≤ c.state.val
  · simp only [windowInstruction, h, ite_true, if_true, true_and, ← rowInstruction_eq_chosen]
    change rowInstruction (p.rows[currentRow c]?.getD .stop) bit = some a ↔ _
    cases hr : p.rows[currentRow c]? with
    | none => simp [rowInstruction]
    | some b => simp
  · simp [windowInstruction, h]

theorem eval_selectTerm (z : SelectIndex n) (input : ι → Bool) (p : Program)
    (c : WindowConfig p.extra r) (bit : Bool)
    (hslot : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hreg : ∀ i, (reg i).eval input = registerEncoding c i) (hchoice : choice.eval input = bit) :
    (selectTerm slots reg choice f z).eval input = true ↔
      c.state.val = z.1.val + 2 ∧ c.firstTape (windowCenter r) = z.2.1 ∧
      c.secondTape (windowCenter r) = z.2.2.1 ∧ f z.2.2.2 = true ∧
      wireHolds p (.slot z.row bit z.2.2.2) := by
  cases bit <;>
    simp [selectTerm, Expr.eval, Expr.eval_mux, hreg, hchoice, hslot, registerEncoding,
      SelectIndex.state]

theorem eval_selectedExpr (input : ι → Bool) (p : Program) (h : p.extra ≤ n)
    (c : WindowConfig p.extra r) (bit : Bool)
    (hslot : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hreg : ∀ i, (reg i).eval input = registerEncoding c i) (hchoice : choice.eval input = bit) :
    (selectedExpr slots reg choice f).eval input =
      (windowInstruction p c bit).any (fun a => f (instructionKey h a)) := by
  apply Bool.eq_iff_iff.mpr
  rw [selectedExpr, Expr.eval_disjoin_true, Option.any_eq_true]
  constructor
  · rintro ⟨t, ht, ht'⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hq, hx, hy, hf, row, a, hrow, ha, hk⟩ :=
      (eval_selectTerm slots reg choice f z input p c bit hslot hreg hchoice).mp ht'
    have hr : currentRow c = z.row.val := by simp [currentRow, SelectIndex.row, hq, hx, hy]
    exact ⟨a, (windowInstruction_some p c bit a).mpr
      ⟨by omega, row, hr ▸ hrow, ha⟩, (keyMatches_iff h a _).mp hk ▸ hf⟩
  · rintro ⟨a, ha, hf⟩
    obtain ⟨hrun, row, hrow, hbranch⟩ := (windowInstruction_some p c bit a).mp ha
    let q : Fin n := ⟨c.state.val - 2, by have := c.state.isLt; omega⟩
    let z : SelectIndex n :=
      (q, c.firstTape (windowCenter r), c.secondTape (windowCenter r), instructionKey h a)
    refine ⟨selectTerm slots reg choice f z, List.mem_map.mpr ⟨z, by simp, rfl⟩,
      (eval_selectTerm slots reg choice f z input p c bit hslot hreg hchoice).mpr ?_⟩
    exact ⟨by change c.state.val = c.state.val - 2 + 2; omega, rfl, rfl, hf,
      row, a, hrow, hbranch, (keyMatches_iff h a _).mpr rfl⟩

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineRegisters
attribute [-instance] _root_.OAI.Computability.VPVNP.UniversalMachine.instFintypeInstruction
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_cons _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.cost_nil _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.gates_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Batch.roots_length _root_.OAI.BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame.step_gate_count _root_.OAI.Computability.VPVNP.UniversalMachine.card_instruction _root_.OAI.Computability.VPVNP.VerifierNetwork.Frame.step_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boolean register transitions for the coefficient machine

Each register tests one state or one symbol in a cell of one of the two tapes.
The decoder supplies one bit per transition record. A Boolean choice selects the
branch of the current row, including its write and motion fields. A missing
branch rejects, except for canonical zero padding after an accepting halt.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierMachineDecode

variable {ι : Type*} {n r : ℕ}

def fallbackState (accept choice : Expr ι) (q : Fin (n + 2)) : Expr ι :=
  Expr.mux (.and accept (.not choice)) (.const (decide (1 = q.val))) (.const (decide (0 = q.val)))

theorem fallbackState_eval (input : ι → Bool) {e : ℕ} (c : WindowConfig e r) (bit : Bool)
    (accept choice : Expr ι) (ha : accept.eval input = decide (c.state.val = 1))
    (hb : choice.eval input = bit) (q : Fin (n + 2)) :
    (fallbackState accept choice q).eval input =
      decide ((if c.state.val = 1 ∧ bit = false then (1 : Fin (e + 2)) else 0).val = q.val) := by
  by_cases h : c.state.val = 1 <;> cases bit <;>
    simp [fallbackState, Expr.eval_mux, Expr.eval, ha, hb, h]

def keyWrite (tape : Bool) (k : InstructionKey n) : Symbol :=
  if tape then k.2.2.2.1 else k.2.1

def keyMove (tape : Bool) (k : InstructionKey n) : Fin 3 :=
  if tape then k.2.2.2.2 else k.2.2.1

/-- Formula for one output register, using shared input wires for the decoded table
and the previous configuration. -/
noncomputable def registerStepExpr
    (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) :
    WindowRegister n r → Expr ι
  | .inl q =>
    let sel := selectedExpr slots reg choice
    Expr.mux (sel fun _ => true) (sel fun k => decide (k.1 = q))
      (fallbackState (reg (.inl ⟨1, by omega⟩)) choice q)
  | .inr (t, i, s) =>
    let sel := selectedExpr slots reg choice
    cellNext (fun j a => reg (.inr (t, j, a))) (sel fun _ => true)
      (fun a => sel fun k => decide (keyWrite t k = a))
      (fun d => sel fun k => decide (keyMove t k = d)) i s

/-- Evaluating the next Boolean register gives the corresponding bit of the machine step. -/
theorem registerStepExpr_eval (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (input : ι → Bool)
    (p : Program) (h : p.extra ≤ n) (c : WindowConfig p.extra r) (bit : Bool)
    (hs : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hr : ∀ i, (reg i).eval input = registerEncoding c i)
    (hb : choice.eval input = bit) (j : WindowRegister n r) :
    (registerStepExpr slots reg choice j).eval input = registerEncoding (windowStep p c bit) j := by
  have sel (f : InstructionKey n → Bool) :=
    eval_selectedExpr slots reg choice f input p h c bit hs hr hb
  rcases j with q | ⟨t, i, s⟩
  · cases ha : windowInstruction p c bit with
    | none =>
      simp only [registerStepExpr, Expr.eval_mux, sel, ha, Option.any_none, Bool.false_eq_true,
        ite_false, if_false, windowStep, registerEncoding]
      exact fallbackState_eval input c bit _ _ (hr _) hb q
    | some a =>
      simp only [registerStepExpr, Expr.eval_mux, sel, ha, Option.any_some, ite_true, if_true, windowStep,
        windowAdvance, registerEncoding]
      simp [Fin.ext_iff, instructionKey]
  · cases ha : windowInstruction p c bit with
    | none =>
      rw [registerStepExpr, cellNext_eval_none _ _ _ _ _ _ _ (by simp [sel, ha]), hr]
      cases t <;> simp [windowStep, ha, registerEncoding]
    | some a =>
      cases t <;>
        simp only [registerStepExpr, windowStep, ha, windowAdvance, registerEncoding] <;>
        apply cellNext_eval_some <;> first
          | exact fun j b => hr _
          | intro k; rw [sel, ha]; rfl
          | simp only [sel, ha, Option.any_some]

end UniversalMachine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineIteration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterating the universal verifier on its bounded tape window

One circuit layer consumes the next choice bit and computes the next configuration.
The decoded table and the input and choice bits remain accessible by wire references
at every layer. After exactly `T` layers the circuit tests validity and the accepting state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineIteration

open UniversalMachine VerifierMachineDecode
open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Inputs and choices, decoded table flags, and configuration registers for a radius-`r` window. -/
abbrev Slice (n T r : ℕ) := (Fin n ⊕ Fin T) ⊕ (DecoderWire n ⊕ WindowRegister n r)

variable {n T r : ℕ} {σ : Type*} [Fintype σ]

def choiceAt (t : ℕ) : Expr (Slice n T r) :=
  if h : t < T then .input (.inl (.inr ⟨t, h⟩)) else .const false

def slotWire (i : Fin (9 * n)) (b : Bool) (k : InstructionKey n) : Expr (Slice n T r) :=
  .input (.inr (.inl (.slot i b k)))

def regWire (j : WindowRegister n r) : Expr (Slice n T r) := .input (.inr (.inr j))

noncomputable def layer (t : ℕ) : Slice n T r → Expr (Slice n T r)
  | .inl i => .input (.inl i)
  | .inr (.inl d) => .input (.inr (.inl d))
  | .inr (.inr j) => registerStepExpr slotWire regWire (choiceAt t) j

/-- Append exactly one Boolean circuit layer per choice bit, in order. -/
noncomputable def simulate (f : Frame σ (Slice n T r)) : Frame σ (Slice n T r) := f.steps layer T

theorem steps_eval_input (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (i : Fin n ⊕ Fin T) (t : ℕ) : (f.steps layer t).eval input (.inl i) = f.eval input (.inl i) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Frame.steps_succ, layer, Expr.eval] using ih

theorem steps_eval_decoder (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (d : DecoderWire n) (t : ℕ) :
    (f.steps layer t).eval input (.inr (.inl d)) = f.eval input (.inr (.inl d)) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Frame.steps_succ, layer, Expr.eval] using ih

/-- All bounded configuration bits after `T` layers encode the run on the supplied choices. -/
theorem simulate_eval_register (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (p : UniversalMachine.Program) (hp : p.extra ≤ n) (c : WindowConfig p.extra r) (w : Fin T → Bool)
    (hslots : ∀ i b k, f.eval input (.inr (.inl (.slot i b k))) = true ↔
      wireHolds p (.slot i b k))
    (hreg : ∀ j, f.eval input (.inr (.inr j)) = registerEncoding c j)
    (hw : ∀ i, f.eval input (.inl (.inr i)) = w i) (j : WindowRegister n r) :
    (simulate f).eval input (.inr (.inr j)) = registerEncoding (windowRun p c (List.ofFn w)) j := by
  have run (t : ℕ) (ht : t ≤ T) (a : WindowRegister n r) :
      (f.steps layer t).eval input (.inr (.inr a)) =
        registerEncoding (windowRun p c ((List.ofFn w).take t)) a := by
    induction t generalizing a with
    | zero => simpa [windowRun] using hreg a
    | succ t ih =>
      have hlt : t < T := ht
      have hlen : t < (List.ofFn w).length := by simpa using hlt
      rw [Frame.steps_succ, Frame.step_eval, List.take_succ_eq_append_getElem hlen]
      simp only [layer, windowRun, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_ofFn]
      refine registerStepExpr_eval _ _ _ _ p hp _ _ ?_ ?_ ?_ a
      · intro i b k
        simpa only [slotWire, Expr.eval, steps_eval_decoder] using hslots i b k
      · intro i
        exact ih (by omega) i
      · simpa [choiceAt, hlt, Expr.eval, steps_eval_input] using hw ⟨t, hlt⟩
  have hfull : (List.ofFn w).take T = List.ofFn w := List.take_of_length_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  simpa only [simulate, hfull] using run T le_rfl j

def acceptanceBit : Fin (n + 2) := ⟨1, by omega⟩

def outputExpr (_ : Unit) : Expr (Slice n T r) :=
  .and (.input (.inr (.inl .valid))) (.input (.inr (.inr (.inl acceptanceBit))))

/-- Circuit output after executing the entire witness and checking that its table was valid. -/
noncomputable def accept (f : Frame σ (Slice n T r)) : Frame σ Unit := (simulate f).step outputExpr

theorem accept_eval_invalid (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (hv : f.eval input (.inr (.inl .valid)) = false) : (accept f).eval input () = false := by
  simp [accept, outputExpr, Expr.eval, simulate, steps_eval_decoder, hv]

theorem accept_eval_valid (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (p : UniversalMachine.Program) (hp : p.extra ≤ n) (c : WindowConfig p.extra r) (w : Fin T → Bool)
    (hv : f.eval input (.inr (.inl .valid)) = true)
    (hslots : ∀ i b k, f.eval input (.inr (.inl (.slot i b k))) = true ↔
      wireHolds p (.slot i b k))
    (hreg : ∀ j, f.eval input (.inr (.inr j)) = registerEncoding c j)
    (hw : ∀ i, f.eval input (.inl (.inr i)) = w i) :
    (accept f).eval input () = decide ((windowRun p c (List.ofFn w)).state.val = 1) := by
  have hv' : (simulate f).eval input (.inr (.inl .valid)) = true :=
    (steps_eval_decoder f input .valid T).trans hv
  simp only [accept, Frame.step_eval, outputExpr, Expr.eval, hv', Bool.true_and]
  exact simulate_eval_register f input p hp c w hslots hreg hw (.inl acceptanceBit)

end VerifierMachineIteration

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_VerifierMachineSplice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution of compiled Boolean networks

Feeding all outputs of one circuit block into another takes the disjoint union of their
gate lists. Wires of the second block either select an output of the first block or
reference a gate in the appended list. This allows a verifier to use a compiled subroutine
more than once while sharing intermediate wires within each invocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

def renameGate (wire : ℕ → ℕ) : Gate → Gate
  | .const b => .const b
  | .not i => .not (wire i)
  | .and i j => .and (wire i) (wire j)
  | .or i j => .or (wire i) (wire j)

theorem renameGate_eval (wire : ℕ → ℕ) (g : Gate) (A : ℕ → Bool) :
    (renameGate wire g).eval A = g.eval (A ∘ wire) := by
  cases g <;> rfl

theorem renameGate_bounded (wire : ℕ → ℕ) (g : Gate) {a b : ℕ}
    (h : g.Bounded a) (hw : ∀ j < a, wire j < b) : (renameGate wire g).Bounded b := by
  cases g with
  | const => trivial
  | not i => exact hw i h
  | and i j => exact ⟨hw i h.1, hw j h.2⟩
  | or i j => exact ⟨hw i h.1, hw j h.2⟩

def relocate {p n : ℕ} (g : CircuitBatch.Frame p n) (j : ℕ) : ℕ :=
  if h : j < n then g.wires ⟨j, h⟩ else p + g.fragment.gates.length + (j - n)

theorem relocate_lt {p n : ℕ} (g : CircuitBatch.Frame p n) {i j : ℕ}
    (hj : j < n + i) : relocate g j < p + g.fragment.gates.length + i := by
  unfold relocate
  split
  · next h => exact lt_of_lt_of_le (g.wires ⟨j, h⟩).isLt (Nat.le_add_right _ _)
  · omega

theorem relocate_ordered {p n : ℕ} (g : CircuitBatch.Frame p n)
    (f : CircuitBatch.Fragment n) :
    Ordered (p + g.fragment.gates.length) (f.gates.map (renameGate (relocate g))) := by
  intro i hi
  have hi' : i < f.gates.length := by simpa using hi
  rw [List.getElem_map]
  exact renameGate_bounded _ _ (f.ordered i hi') (fun _ hj => relocate_lt g hj)

def spliceCore {p n m : ℕ} (f : CircuitBatch.Frame n m)
    (g : CircuitBatch.Frame p n) : CircuitBatch.Frame p m where
  fragment := g.fragment.append (f.fragment.gates.map (renameGate (relocate g)))
    (relocate_ordered g f.fragment)
  wires := fun i => ⟨relocate g (f.wires i), by
    simpa [CircuitBatch.Fragment.append, Nat.add_assoc] using relocate_lt g (f.wires i).isLt⟩

theorem spliceCore_eval {p n m : ℕ} (f : CircuitBatch.Frame n m)
    (g : CircuitBatch.Frame p n) (x : Fin p → Bool) (i : Fin m) :
    (spliceCore f g).eval x i = f.eval (g.eval x) i := by
  let A := (spliceCore f g).fragment.evalWires x
  let gs := f.fragment.gates.map (renameGate (relocate g))
  have hc : Consistent (p + g.fragment.gates.length) gs A :=
    ((consistent_append p g.fragment.gates gs A).mp
      ((spliceCore f g).fragment.evalWires_consistent x)).2
  have hf : Consistent n f.fragment.gates (A ∘ relocate g) := by
    intro k hk
    have h := hc k (by simpa [gs] using hk)
    simp only [gs, List.getElem_map, renameGate_eval] at h
    simpa [Function.comp_apply, relocate] using h
  have hx : ∀ j < n, inputEnv (g.eval x) j = (A ∘ relocate g) j := by
    intro j hj
    simp only [inputEnv, dite_eq_left hj, Function.comp_apply, relocate]
    exact (g.fragment.evalWires_append_old gs (relocate_ordered g f.fragment) x
      (g.wires ⟨j, hj⟩) (g.wires ⟨j, hj⟩).isLt).symm
  exact (run_unique n f.fragment.gates _ _ f.fragment.ordered hf hx _ (f.wires i).isLt).symm

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Substitute a compiled network for the free inputs of another. -/
def subst (f : Frame σ τ) (g : Frame ρ σ) : Frame ρ τ :=
  ⟨spliceCore f.core g.core⟩

@[simp] theorem subst_size (f : Frame σ τ) (g : Frame ρ σ) :
    (f.subst g).size = g.size + f.size := by
  simp [subst, size, spliceCore, CircuitBatch.Fragment.append]

@[simp] theorem subst_eval (f : Frame σ τ) (g : Frame ρ σ) (x : ρ → Bool) (i : τ) :
    (f.subst g).eval x i = f.eval (g.eval x) i := by
  simp [subst, eval, spliceCore_eval, Function.comp_def]

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_SignedVerifier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Verifying the sign of a universal path

The decoder and transition layers are shared with the exact-circuit verifier.
At the signed clock we read both the accepting state and the symbol at the work
head. This yields one Boolean output for each of the two possible nonzero signs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace SignedVerifier

open VPVNP VPVNP.UniversalMachine VPVNP.VerifierMachineDecode
open VPVNP.VerifierMachineIteration VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)

abbrev Inputs (n T : ℕ) := Fin n ⊕ Fin T
abbrev Decoded (n T : ℕ) := Inputs n T ⊕ DecoderWire n

noncomputable def parse (n T : ℕ) : Frame (Inputs n T) (Decoded n T) :=
  ((decoder n).subst (Frame.initial Sum.inl)).withInput

def initExpr (n T : ℕ) : Slice n T T → Expr (Decoded n T)
  | .inl i => .input (.inl i)
  | .inr (.inl d) => .input (.inr d)
  | .inr (.inr j) => initialRegisterExpr (fun i => .inl (.inl i)) (.inr .empty) j

noncomputable def start (n T : ℕ) := (parse n T).step (initExpr n T)

theorem parse_word {n T : ℕ} (x : Fin n → Bool) (w : Fin T → Bool) :
    (Frame.initial Sum.inl : Frame (Inputs n T) (Fin n)).eval (Sum.elim x w) = x := by
  funext i
  simp

theorem start_decode {n T : ℕ} (x : Fin n → Bool) (w : Fin T → Bool) (d : DecoderWire n) :
    (start n T).eval (Sum.elim x w) (.inr (.inl d)) = (decoder n).eval x d := by
  simp [start, initExpr, Expr.eval, parse, parse_word]

def workHead (n T : ℕ) : Slice n T T :=
  .inr (.inr (.inr (true, windowCenter T, 2)))

def readSign (negative : Bool) (n T : ℕ) (_ : Unit) : Expr (Slice n T T) :=
  let accepted : Expr (Slice n T T) := .and (.input (.inr (.inl .valid))) (.input (.inr (.inr (.inl ⟨1, by omega⟩))))
  let minus : Expr (Slice n T T) := .input (workHead n T)
  .and accepted (if negative then minus else .not minus)

noncomputable def signFrame (negative : Bool) (n T : ℕ) : Frame (Inputs n T) Unit :=
  (simulate (start n T)).step (readSign negative n T)

theorem signFrame_eval {n T : ℕ} (negative : Bool) (x : Fin n → Bool) (w : Fin T → Bool) :
    (signFrame negative n T).eval (Sum.elim x w) () =
      ((accept (start n T)).eval (Sum.elim x w) () &&
        ((simulate (start n T)).eval (Sum.elim x w) (workHead n T) == negative)) := by
  cases negative <;> cases h : (simulate (start n T)).eval (Sum.elim x w) (workHead n T) <;>
    simp [signFrame, readSign, accept, Expr.eval, h] <;> rfl

theorem frame_eval_sign {n : ℕ} (negative : Bool) (x : Fin n → Bool)
    (w : Fin (n ^ 100) → Bool) :
    (signFrame negative n (n ^ 100)).eval (Sum.elim x w) () =
      decide (signedWitness x w = if negative then -1 else 1) := by
  let T := n ^ 100
  rw [signFrame_eval]
  cases hd : decode (List.ofFn x) with
  | none =>
    have hv : (start n T).eval (Sum.elim x w) (.inr (.inl .valid)) = false := by
      rw [start_decode, Bool.eq_false_iff]
      simp [decoder_eval_iff, hd]
    rw [accept_eval_invalid _ _ hv, Bool.false_and]
    cases negative <;> simp [signedWitness, hd]
  | some p =>
    have hp : p.extra ≤ n := by simpa using decoded_extra_le_length hd
    have decodeBits (q : DecoderWire n) : (decoder n).eval x q = true ↔ wireHolds p q := by
      simp [decoder_eval_iff, hd]
    have hv : (start n T).eval (Sum.elim x w) (.inr (.inl .valid)) = true := by
      rw [start_decode, decodeBits]; trivial
    have hs (i b k) : (start n T).eval (Sum.elim x w) (.inr (.inl (.slot i b k))) = true ↔
        wireHolds p (.slot i b k) := by rw [start_decode, decodeBits]
    have hr (j : WindowRegister n T) :
        (start n T).eval (Sum.elim x w) (.inr (.inr j)) = registerEncoding (windowInitial p T x) j := by
      rw [start, Frame.step_eval]
      dsimp only [initExpr]
      apply initialRegisterExpr_eval _ _ _ x p
      · intro i; simp [parse]
      · simp only [parse, Frame.withInput_eval_inr, Frame.subst_eval, parse_word]
        exact Bool.eq_iff_iff.mpr (by simpa [wireHolds] using decodeBits .empty)
    have hw (i : Fin T) : (start n T).eval (Sum.elim x w) (.inl (.inr i)) = w i := by
      simp [start, initExpr, Expr.eval, parse]
    let full := (List.ofFn w).foldl (choiceStep p) (initial p (List.ofFn x))
    let win := windowRun p (windowInitial p T x) (List.ofFn w)
    have agrees : WindowAgrees 0 win full := windowRun_agrees p (List.ofFn w) (by simp [T])
      _ _ (windowInitial_agrees p T _ x)
    have headEq : win.secondTape (windowCenter T) = full.secondTape.head := by
      simpa [windowOffset, windowCenter] using agrees.second (windowCenter T)
        (by simp [windowOffset, windowCenter]) (by simp [windowOffset, windowCenter])
    have headBit : (simulate (start n T)).eval (Sum.elim x w) (workHead n T) =
        decide (full.secondTape.head = 2) := by
      rw [workHead, simulate_eval_register _ _ p hp _ w hs hr hw]
      change decide (win.secondTape (windowCenter T) = 2) = _
      rw [headEq]
    rw [accept_eval_valid _ _ p hp _ w hv hs hr hw, headBit]
    change (decide (win.state.val = 1) && (decide (full.secondTape.head = 2) == negative)) = _
    rw [agrees.state]
    simp only [signedWitness, hd, haltOutput]
    change (decide (full.state.val = 1) && (decide (full.secondTape.head = 2) == negative)) =
      decide ((if full.state.val = 1 then if full.secondTape.head = 2 then -1 else 1 else 0 : ℤ) =
        if negative then -1 else 1)
    by_cases ha : full.state.val = 1 <;> by_cases hm : full.secondTape.head = 2 <;>
      cases negative <;> simp [ha, hm]

/-- Gate count of the compiled test for the indicated sign. -/
noncomputable def size (negative : Bool) (n : ℕ) := (signFrame negative n (n ^ 100)).circuitSize ()

/-- The compiled AND/NOT verifier tests for minus when `negative` is true, and plus otherwise. -/
noncomputable def circuit (negative : Bool) (n : ℕ) :
    BooleanTranscript.Circuit (Fin n ⊕ Fin (n ^ 100)) (size negative n) :=
  (signFrame negative n (n ^ 100)).circuit ()

/-- Evaluation of the Boolean gates agrees with the signed outcome on the full, unbounded tapes. -/
theorem circuit_eval {n : ℕ} (negative : Bool) (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    (circuit negative n).eval (Sum.elim x w) = decide (signedWitness x w = if negative then -1 else 1) :=
  (Frame.circuit_eval ..).trans (frame_eval_sign negative x w)

end SignedVerifier

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_ExactOneFirst
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selecting the first satisfied literal

Each literal occurrence is indexed by its position. In a satisfied clause, the
first match is unique even when the same literal occurs at several positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

variable {m : ℕ}

/-- A true bit with no earlier true bit. -/
def firstMatch (f : Fin m → Bool) (i : Fin m) : Bool :=
  decide (f i = true ∧ ∀ j < i, f j = false)

theorem firstMatch_iff (f : Fin m → Bool) (i : Fin m) :
    firstMatch f i = true ↔ f i = true ∧ ∀ j < i, f j = false := by
  simp [firstMatch]

theorem firstMatch_unique (f : Fin m → Bool) {i j : Fin m}
    (hi : firstMatch f i = true) (hj : firstMatch f j = true) : i = j := by
  rw [firstMatch_iff] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (by simpa [hi.1] using hj.2 i h)
  · exact h
  · exact False.elim (by simpa [hj.1] using hi.2 j h)

theorem existsUnique_firstMatch (f : Fin m → Bool) (hf : ∃ i, f i = true) :
    ∃! i, firstMatch f i = true := by
  let s := Finset.univ.filter (fun i => f i = true)
  have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using hf
  let i := s.min' hs
  have hi : firstMatch f i = true := by
    rw [firstMatch_iff]
    refine ⟨by simpa [s] using s.min'_mem hs, fun j hj => ?_⟩
    cases h : f j with
    | false => rfl
    | true => exact (not_le_of_gt hj (s.min'_le j (by simp [s, h]))).elim
  exact ⟨i, hi, fun j hj => firstMatch_unique f hj hi⟩

theorem countP_finRange_eq_one (f : Fin m → Bool) :
    (List.finRange m).countP f = 1 ↔ ∃! i, f i = true := by
  have h := (List.nodup_finRange m).card_eq_countP (P := fun i => f i = true)
  simp only [Bool.decide_eq_true] at h
  rw [← h, Finset.card_eq_one_iff_existsUnique]
  simp

end ExactOne

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_HardnessCNF
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling a CNF test into a finite query program

The payload assigns one bit to each Boolean variable. Each occurrence of a literal
becomes one read state. A matching literal skips the rest of its clause, and an
exhausted clause goes directly to the rejecting halt.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

/-- The bit must equal the indicated polarity for this literal to hold. -/
abbrev Literal (k : ℕ) := Fin k × Bool

/-- A list of clauses over `k` Boolean variables. Each clause is a disjunction of signed
literals. -/
abbrev CNF (k : ℕ) := List (List (Literal k))

/-- Number of literal occurrences, counting repetitions within or across clauses. -/
def literalCount {k : ℕ} (φ : CNF k) : ℕ := (φ.map List.length).sum

/-- An assignment satisfies the formula when every clause contains a literal whose required bit
matches the assignment. -/
def Satisfies {k : ℕ} (φ : CNF k) (x : Fin k → Bool) : Prop :=
  ∀ clause ∈ φ, ∃ l ∈ clause, x l.1 = l.2

end HardnessCNF

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_ExactOneClauses
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact-one clauses for a CNF verifier

Each clause selects one literal occurrence. Its selector requires that occurrence
to be true and all earlier occurrences to be false. Each implication uses one
filler bit in an exact-one triple. Pairs outside the triangular part of the table
receive a singleton constraint fixing their filler to false.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF
variable {k : ℕ}

/-- An exact-one constraint counts literal occurrences, including repetitions. -/
def Holds (φ : CNF k) (x : Fin k → Bool) : Prop :=
  ∀ c ∈ φ, c.countP (fun l => x l.1 == l.2) = 1

/-- A literal occurrence identified by its clause and its position within that clause. -/
abbrev Occ (φ : CNF k) := Σ c : Fin φ.length, Fin (φ[c].length)

/-- An ordered pair of literal occurrences in the same clause, including pairs with equal
positions. -/
abbrev PairOcc (φ : CNF k) := Σ c : Fin φ.length, Fin (φ[c].length) × Fin (φ[c].length)

/-- Variables of the exact-one encoding, partitioned into original data bits, occurrence
selectors, and pair fillers. -/
abbrev Slot (φ : CNF k) := Fin k ⊕ (Occ φ ⊕ PairOcc φ)

/-- Total number of Boolean variables in the exact-one encoding of the formula. -/
def width (φ : CNF k) := Fintype.card (Slot φ)

/-- Number the three kinds of exact-one variables by finite ordinals. -/
noncomputable def index (φ : CNF k) : Slot φ ≃ Fin (width φ) := Fintype.equivFin _

/-- Variable index in the exact-one encoding that carries the original Boolean variable `v`. -/
noncomputable def data (φ : CNF k) (v : Fin k) : Fin (width φ) := index φ (.inl v)

/-- Variable index marking occurrence `i` as the selected literal in clause `c`. -/
noncomputable def selector (φ : CNF k) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    Fin (width φ) := index φ (.inr (.inl ⟨c,i⟩))

/-- Variable index for the filler attached to ordered positions `i,j` in clause `c`. -/
noncomputable def filler (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    Fin (width φ) := index φ (.inr (.inr ⟨c,i,j⟩))

/-- Recover the original assignment from an assignment to the enlarged exact-one variable set. -/
noncomputable def original (φ : CNF k) (x : Fin (width φ) → Bool) : Fin k → Bool :=
  x ∘ data φ

/-- Bit required by selector `i` when testing occurrence `j ≤ i`. -/
def needed (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    Bool :=
  let l := φ[c][j]
  if j = i then y l.1 == l.2 else !(y l.1 == l.2)

/-- Clause of positive occurrence selectors requiring exactly one selected position in the
original clause. -/
noncomputable def selectorClause (φ : CNF k) (c : Fin φ.length) : List (Literal (width φ)) :=
  (List.finRange (φ[c].length)).map fun i => (selector φ c i, true)

/-- Exact-one constraint comparing a candidate selector at `i` with occurrence `j`, with a
filler bit making the choice canonical. -/
noncomputable def pairClause (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    List (Literal (width φ)) :=
  let l := φ[c][j]
  if j ≤ i then [(selector φ c i, true), (data φ l.1, if j = i then !l.2 else l.2),
    (filler φ c i j, true)]
  else [(filler φ c i j, false)]

/-- The selector clause and all ordered-pair constraints for one clause of the original
formula. -/
noncomputable def rows (φ : CNF k) (c : Fin φ.length) : CNF (width φ) :=
  selectorClause φ c :: (List.finRange (φ[c].length)).flatMap fun i =>
    (List.finRange (φ[c].length)).map (pairClause φ c i)

/-- Polynomial-size exact-one CNF with original, selector and filler variables. -/
noncomputable def augment (φ : CNF k) : CNF (width φ) :=
  (List.finRange φ.length).flatMap (rows φ)

/-- Exactly one occurrence selector in clause `c` is true under assignment `x`. -/
noncomputable def selectedOnce (φ : CNF k) (x : Fin (width φ) → Bool) (c : Fin φ.length) : Prop :=
  (List.finRange (φ[c].length)).countP (fun i => x (selector φ c i)) = 1

def exactlyOne {n : ℕ} (x : Fin n → Bool) (c : List (Literal n)) : Prop :=
  c.countP (fun l => x l.1 == l.2) = 1

theorem exactlyOne_selector (φ : CNF k) (x : Fin (width φ) → Bool)
    (c : Fin φ.length) : exactlyOne x (selectorClause φ c) ↔ selectedOnce φ x c := by
  simp [exactlyOne, selectorClause, selectedOnce, List.countP_map, Function.comp_def]

theorem triple (a b f : Bool) :
    ((if f then 1 else 0) + (if !b then 1 else 0) + (if a then 1 else 0) = 1) ↔
      (a = true → b = true) ∧ f = (b && !a) := by
  cases a <;> cases b <;> cases f <;> decide

theorem exactlyOne_pair (φ : CNF k) (x : Fin (width φ) → Bool)
    (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    exactlyOne x (pairClause φ c i j) ↔
      if j ≤ i then
        (x (selector φ c i) = true → needed φ (original φ x) c i j = true) ∧
        x (filler φ c i j) = (needed φ (original φ x) c i j && !(x (selector φ c i)))
      else x (filler φ c i j) = false := by
  by_cases hji : j ≤ i
  · have complement :
        (x (data φ (φ[c][j]).1) == (if j = i then !(φ[c][j]).2 else (φ[c][j]).2)) =
          !(needed φ (original φ x) c i j) := by
      unfold needed original
      simp only [Function.comp_apply]
      split <;> cases h : x (data φ (φ[c][j]).1) <;> cases hp : (φ[c][j]).2 <;> rfl
    simp only [exactlyOne, pairClause, ite_eq_left hji, List.countP_cons, List.countP_nil,
      Nat.zero_add, complement, beq_iff_eq]
    exact triple _ _ _
  · cases hx : x (filler φ c i j) <;> simp [exactlyOne, pairClause, hji, hx]

/-- Exact-one satisfaction determines one selector per clause, forces the tested
literal or its negation when that selector is true, and determines every filler bit. -/
theorem holds_augment_iff (φ : CNF k) (x : Fin (width φ) → Bool) :
    Holds (augment φ) x ↔ (∀ c, selectedOnce φ x c) ∧ ∀ c i j,
      if j ≤ i then
        (x (selector φ c i) = true → needed φ (original φ x) c i j = true) ∧
        x (filler φ c i j) = (needed φ (original φ x) c i j && !(x (selector φ c i)))
      else x (filler φ c i j) = false := by
  change (∀ row ∈ augment φ, exactlyOne x row) ↔ _
  have hh : (∀ row ∈ augment φ, exactlyOne x row) ↔
      ∀ c, exactlyOne x (selectorClause φ c) ∧ ∀ i j, exactlyOne x (pairClause φ c i j) := by
    simp only [augment, rows, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.mem_map, forall_exists_index, or_imp, forall_and]
    aesop
  rw [hh]
  simp only [exactlyOne_selector, exactlyOne_pair, forall_and]

end ExactOne

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_ExactOneSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size of the exact-one verifier

A clause with `m` occurrences has `m` selector bits and `m²` filler bits.
The selector clause has `m` literals, and each of its `m²` pair clauses has at
most three literals. Summing over the original clauses gives quadratic bounds
in the total number of literal occurrences, even in the presence of empty clauses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

/-- Sum of the clause lengths in their indexed presentation. -/
theorem sum_lengths (φ : CNF k) : (∑ c : Fin φ.length, φ[c].length) = literalCount φ := by
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map φ List.length)

end ExactOne

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_ExactOneOccurrences
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Flattening exact-one literal occurrences for the graph reductions

The graph for Hamiltonian cycles and the graph for cycle covers have one indexed
occurrence per literal position. Each occurrence retains its variable, clause,
and polarity. Multiple occurrences of the same literal stay distinct.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

theorem card_occ (φ : CNF k) : Fintype.card (Occ φ) = literalCount φ := by
  simp only [Occ, Fintype.card_sigma, Fintype.card_fin, sum_lengths]

/-- The graph may number occurrences by any bijection. -/
noncomputable def occurrenceIndex (φ : CNF k) : Fin (literalCount φ) ≃ Occ φ :=
  (Fintype.equivFinOfCardEq (card_occ φ)).symm

/-- The variable, clause and satisfying bit of occurrence `j`. -/
noncomputable def occurrences (φ : CNF k) (j : Fin (literalCount φ)) :
    Fin k × Fin φ.length × Bool :=
  let z := occurrenceIndex φ j
  let lit := φ[z.1][z.2]
  (lit.1, z.1, lit.2)

end ExactOne

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_Hamiltonian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directed Hamiltonian cycles as binary matrices

Section 1.1 of *VP and VNP differ over every field* projects the pair of
variables encoding an edge bit to `(1, X e)`. This gives one monomial for
each accepted adjacency matrix. The identity below identifies their sum,
as a formal polynomial, with the sum indexed by single-cycle permutations.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

/-- Single directed cycles on all vertices. A loop is a cycle of order one. -/
noncomputable def spanningCycles (m : ℕ) : Finset (Equiv.Perm (Fin m)) := by
  classical
  exact Finset.univ.filter (fun π => 0 < m ∧ π.IsCycleOn Set.univ)

/-- The directed Hamiltonian-cycle polynomial in matrix indeterminates. -/
noncomputable def hamiltonianCyclePolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  ∑ π ∈ spanningCycles m, ∏ i, X (i, π i)

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_HardnessWeights
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating polynomials of satisfying assignments

Weights may live in any commutative semiring. When each weight is a variable or
a scalar, the literal CNF test realizes this polynomial by a projection of the
universal integer family. Its source index is polynomial when the number of
Boolean variables and the total number of literals are polynomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

open MvPolynomial
open scoped Classical

/-- Sum of assignment weights over the satisfying assignments of a CNF. -/
noncomputable def weightedCNF {R : Type*} [CommSemiring R] {k : ℕ}
    (φ : CNF k) (weight : Fin k → R) : R :=
  ∑ x, if Satisfies φ x then ∏ i, if x i then weight i else 1 else 0

end HardnessCNF

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_CNFNormalization
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounding the number of clauses by the number of literals

A single empty clause rejects every assignment. Replacing an inconsistent
formula containing an empty clause by that clause alone controls its clause
count even when the input length bound counts only literal occurrences.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

variable {k : ℕ}

/-- Keep a single empty clause when the input contains one. -/
def normalizeClauses (φ : CNF k) : CNF k :=
  if [] ∈ φ then [[]] else φ

@[simp] theorem satisfies_normalizeClauses (φ : CNF k) (x : Fin k → Bool) :
    Satisfies (normalizeClauses φ) x ↔ Satisfies φ x := by
  by_cases h : [] ∈ φ
  · have hfalse : ¬ Satisfies φ x := fun hs => by simpa using hs [] h
    rw [iff_false_intro hfalse, normalizeClauses, ite_eq_left h]
    simp [Satisfies]
  · simp [normalizeClauses, h]

@[simp] theorem weightedCNF_normalizeClauses {R : Type*} [CommSemiring R] (φ : CNF k)
    (w : Fin k → R) : weightedCNF (normalizeClauses φ) w = weightedCNF φ w := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Satisfies φ x
  · rw [ite_eq_left ((satisfies_normalizeClauses φ x).mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx ((satisfies_normalizeClauses φ x).mp h)), ite_eq_right hx]

end HardnessCNF

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_PermanentPadding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diagonal padding for the permanent

Section 15.1 of *VP and VNP differ over every field* pads a matrix of
indeterminates by adjoining one diagonal entry equal to one and setting all
other entries in its new row and column to zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Equiv MvPolynomial

/-- The permanent of the generic `m` by `m` matrix. -/
noncomputable def permanentPolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  Matrix.permanent (Matrix.of fun i j => X (i, j))

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_CompleteFieldDescent
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniformity across fields of a fixed characteristic

Section 15.1 of *VP and VNP differ over every field* proves its bounds for the
Hamiltonian cycle and permanent over an algebraic closure of the prime field.
The sums defining these polynomials commute with coefficient maps. Thus the
same threshold and exponent in a bound over that closure apply to every field
of the given characteristic, even when circuits use arbitrary constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

@[simp] theorem map_hamiltonianCyclePolynomial (f : R →+* S) (m : ℕ) :
    map f (hamiltonianCyclePolynomial R m) = hamiltonianCyclePolynomial S m := by
  simp only [hamiltonianCyclePolynomial, map_sum, map_prod, map_X]

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_ExactOneSolutions
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The parsimonious conversion from CNF to exact-one constraints

For a satisfying assignment, the selector in each clause marks its first
satisfied literal. This fixes the filler of every implication. Conversely an
assignment meeting the exact-one constraints must use these same selectors
and fillers. Restricting to the input bits therefore gives a bijection.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

def hit (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    Bool := y (φ[c][i]).1 == (φ[c][i]).2

theorem satisfies_iff_hits (φ : CNF k) (y : Fin k → Bool) :
    Satisfies φ y ↔ ∀ c : Fin φ.length, ∃ i, hit φ y c i = true := by
  simp only [Satisfies, List.forall_mem_iff_get, List.exists_mem_iff_get, hit, beq_iff_eq]
  rfl

theorem firstMatch_iff_needed (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i : Fin (φ[c].length)) :
    firstMatch (hit φ y c) i = true ↔ ∀ j ≤ i, needed φ y c i j = true := by
  rw [firstMatch_iff]
  constructor
  · rintro ⟨hi, hprefix⟩ j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simpa [needed, hit] using hi
    · have h := hprefix j hlt
      simpa [needed, hit, hlt.ne] using h
  · intro h
    refine ⟨by simpa [needed, hit] using h i le_rfl, fun j hj => ?_⟩
    simpa [needed, hit, hj.ne] using h j hj.le

/-- The unique extension of a satisfying assignment sets the first-match selectors
and the complementary filler in each active implication. -/
noncomputable def encode (φ : CNF k) (y : Fin k → Bool) : Fin (width φ) → Bool :=
  fun v => ((index φ).symm v).elim y (Sum.elim
    (fun ⟨c, i⟩ => firstMatch (hit φ y c) i)
    (fun ⟨c, i, j⟩ => if j ≤ i then needed φ y c i j && !(firstMatch (hit φ y c) i) else false))

@[simp] theorem encode_data (φ : CNF k) (y : Fin k → Bool) (v : Fin k) :
    encode φ y (data φ v) = y v := by simp [encode, data]

@[simp] theorem original_encode (φ : CNF k) (y : Fin k → Bool) :
    original φ (encode φ y) = y := by funext i; exact encode_data _ _ i

@[simp] theorem encode_selector (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i : Fin (φ[c].length)) : encode φ y (selector φ c i) = firstMatch (hit φ y c) i := by
  simp [encode, selector]

@[simp] theorem encode_filler (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i j : Fin (φ[c].length)) :
    encode φ y (filler φ c i j) =
      if j ≤ i then needed φ y c i j && !(firstMatch (hit φ y c) i) else false := by
  simp [encode, filler]

theorem holds_encode (φ : CNF k) (y : Fin k → Bool) (hy : Satisfies φ y) :
    Holds (augment φ) (encode φ y) := by
  apply (holds_augment_iff φ _).2
  refine ⟨fun c => ?_, fun c i j => ?_⟩
  · simp only [selectedOnce, encode_selector, countP_finRange_eq_one]
    exact existsUnique_firstMatch _ ((satisfies_iff_hits φ y).1 hy c)
  · simp only [original_encode, encode_selector, encode_filler]
    by_cases hji : j ≤ i
    · simp only [hji, ite_true, if_true, and_true]
      exact fun hs => (firstMatch_iff_needed φ y c i).1 hs j hji
    · simp [hji]

theorem selector_is_first (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    x (selector φ c i) = firstMatch (hit φ (original φ x) c) i := by
  obtain ⟨honce, hpairs⟩ := (holds_augment_iff φ x).1 hx
  have hfirst (a : Fin (φ[c].length)) (ha : x (selector φ c a) = true) :
      firstMatch (hit φ (original φ x) c) a = true := by
    apply (firstMatch_iff_needed _ _ _ _).2
    intro j hj
    have hp := hpairs c a j
    simp only [hj, ite_true, if_true] at hp
    exact hp.1 ha
  apply Bool.eq_iff_iff.mpr
  refine ⟨hfirst i, fun hi => ?_⟩
  obtain ⟨a, ha, _⟩ := (countP_finRange_eq_one _).1 (honce c)
  exact firstMatch_unique _ (hfirst a ha) hi ▸ ha

theorem satisfies_original (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) : Satisfies φ (original φ x) := by
  apply (satisfies_iff_hits _ _).2
  intro c
  obtain ⟨i, hi, _⟩ :=
    (countP_finRange_eq_one _).1 (((holds_augment_iff φ x).1 hx).1 c)
  rw [selector_is_first _ _ hx] at hi
  exact ⟨i, ((firstMatch_iff _ _).1 hi).1⟩

theorem encode_original (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) : encode φ (original φ x) = x := by
  funext v
  obtain ⟨s, rfl⟩ := (index φ).surjective v
  rcases s with v | ⟨c, i⟩ | ⟨c, i, j⟩
  · exact encode_data φ (original φ x) v
  · exact (encode_selector φ (original φ x) c i).trans (selector_is_first φ x hx c i).symm
  · change encode φ (original φ x) (filler φ c i j) = x (filler φ c i j)
    rw [encode_filler, ← selector_is_first φ x hx]
    have hf := ((holds_augment_iff φ x).1 hx).2 c i j
    by_cases hji : j ≤ i
    · simp only [hji, ite_true, if_true] at hf ⊢
      exact hf.2.symm
    · simp only [hji, ite_false, if_false] at hf ⊢
      exact hf.symm

/-- Each satisfying input has exactly one extension to the exact-one formula. -/
noncomputable def solutionsEquiv (φ : CNF k) :
    {x : Fin (width φ) → Bool // Holds (augment φ) x} ≃
      {y : Fin k → Bool // Satisfies φ y} where
  toFun x := ⟨original φ x.val, satisfies_original _ _ x.property⟩
  invFun y := ⟨encode φ y.val, holds_encode _ _ y.property⟩
  left_inv x := Subtype.ext (encode_original _ _ x.property)
  right_inv y := Subtype.ext (original_encode φ y.val)

@[simp] theorem solutionsEquiv_apply (φ : CNF k) (x) :
    (solutionsEquiv φ x).val = original φ x.val := rfl

end ExactOne

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_ExactOneWeights
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weighted exact-one reduction

The original variables retain their weights. Every selector and filler has
weight one, so the unique extension of an assignment preserves its contribution
over any commutative semiring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF MvPolynomial
open scoped Classical

variable {k : ℕ} {R : Type*}

/-- Weighted generating function of assignments meeting each clause exactly once. -/
noncomputable def weightedExactOne [CommSemiring R] (φ : CNF k) (w : Fin k → R) : R :=
  ∑ x, if Holds φ x then ∏ i, if x i then w i else 1 else 0

/-- A selector or filler receives the supplied neutral label. -/
noncomputable def extendLabels {A : Type*} (φ : CNF k) (w : Fin k → A) (neutral : A)
    (i : Fin (width φ)) : A :=
  ((index φ).symm i).elim w (fun _ => neutral)

/-- Extend the weights to all Boolean variables of the exact-one instance. -/
noncomputable def augmentWeight [One R] (φ : CNF k) (w : Fin k → R) : Fin (width φ) → R :=
  extendLabels φ w 1

/-- The extension also preserves variable-or-constant projection labels. -/
noncomputable def augmentProjection {τ : Type*} [One R] (φ : CNF k)
    (w : Projection R (Fin k) τ) : Projection R (Fin (width φ)) τ :=
  extendLabels φ w (.inr 1)

end ExactOne

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_ExactOnePadding
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A dummy variable for exact-one instances

The Hamiltonian graph needs at least one variable track. Adding a final variable
and a singleton negative clause gives each old assignment a unique extension
with the same weight, including when the original instance has no variables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF MvPolynomial
open scoped Classical

variable {k : ℕ} {R τ : Type*}

/-- Embed the old variables as the initial coordinates and force the final one to false. -/
def pad (φ : CNF k) : CNF (k + 1) :=
  [(Fin.last k, false)] :: φ.map (List.map fun l => (l.1.castSucc, l.2))

/-- The forced coordinate carries the unit label. -/
def padProjection [One R] (w : Projection R (Fin k) τ) : Projection R (Fin (k + 1)) τ :=
  Fin.snoc (α := fun _ => τ ⊕ R) w (.inr 1)

@[simp] theorem length_pad (φ : CNF k) : (pad φ).length = φ.length + 1 := by simp [pad]

@[simp] theorem literalCount_pad (φ : CNF k) : literalCount (pad φ) = literalCount φ + 1 := by
  simp [pad, literalCount, List.map_map, Function.comp_def, Nat.add_comm]

end ExactOne

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_HamiltonianGadget
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directed Hamiltonian-cycle graph for exact-one clauses

Each variable has a track with endpoints, one pair of ports per occurrence slot, and a
buffer between successive pairs. At the slot belonging to a literal, the directed
crossing for the literal's true value passes through its clause vertex. The opposite
crossing uses the edge between the ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

/-- The Hamiltonian reduction has a track for each variable, ports for literal occurrences,
separators between tracks, and one vertex per clause. -/
inductive Vertex (k h c : ℕ) where
  | sep (i : Fin k)
  | endpoint (i : Fin k) (side : Bool)
  | buffer (i : Fin k) (j : Fin (h + 1))
  | port (i : Fin k) (j : Fin h) (side : Bool)
  | clause (a : Fin c)
  deriving DecidableEq, Fintype

variable {k h c : ℕ}

/-- Left neighbor of a buffer in the linear order on its track. -/
def prevPort (i : Fin k) (j : Fin (h + 1)) : Vertex k h c :=
  Fin.cases (.endpoint i false) (fun s => .port i s true) j

/-- Right neighbor of a buffer in the linear order on its track. -/
def nextPort (i : Fin k) (j : Fin (h + 1)) : Vertex k h c :=
  Fin.lastCases (.endpoint i true) (fun s => .port i s false) j

/-- Each port has exactly one adjacent buffer along its track. -/
def portBuffer (i : Fin k) (j : Fin h) (b : Bool) : Vertex k h c :=
  .buffer i (if b then j.succ else j.castSucc)

@[simp] theorem prevPort_zero (i : Fin k) : prevPort (h := h) (c := c) i 0 = .endpoint i false := rfl

@[simp] theorem prevPort_succ (i : Fin k) (j : Fin h) :
    prevPort (c := c) i j.succ = .port i j true := by simp [prevPort]

@[simp] theorem nextPort_last (i : Fin k) :
    nextPort (c := c) i (Fin.last h) = .endpoint i true := by simp [nextPort]

@[simp] theorem nextPort_castSucc (i : Fin k) (j : Fin h) :
    nextPort (c := c) i j.castSucc = .port i j false := by simp [nextPort]

/-- Allowed directed edges. The occurrence data give the variable, clause and
satisfying variable value of each slot. -/
inductive Allowed (occ : Fin h → Fin k × Fin c × Bool) : Vertex k h c → Vertex k h c → Prop
  | bufferPrev (i : Fin k) (j : Fin (h + 1)) : Allowed occ (.buffer i j) (prevPort i j)
  | prevBuffer (i : Fin k) (j : Fin (h + 1)) : Allowed occ (prevPort i j) (.buffer i j)
  | bufferNext (i : Fin k) (j : Fin (h + 1)) : Allowed occ (.buffer i j) (nextPort i j)
  | nextBuffer (i : Fin k) (j : Fin (h + 1)) : Allowed occ (nextPort i j) (.buffer i j)
  | enterTrack (i : Fin k) (b : Bool) : Allowed occ (.sep i) (.endpoint i b)
  | exitTrack (i : Fin k) (b : Bool) : Allowed occ (.endpoint i b) (.sep (finRotate k i))
  | cross (i : Fin k) (j : Fin h) (b : Bool) (inactive : (occ j).1 ≠ i ∨ (occ j).2.2 = b) :
      Allowed occ (.port i j b) (.port i j (!b))
  | enterClause (j : Fin h) : Allowed occ (.port (occ j).1 j (!(occ j).2.2)) (.clause (occ j).2.1)
  | exitClause (j : Fin h) : Allowed occ (.clause (occ j).2.1) (.port (occ j).1 j (occ j).2.2)

/-- The graph uses polynomially many vertices, including for empty occurrence lists. -/
theorem card_vertex (k h c : ℕ) : Fintype.card (Vertex k h c) = k * (3 * h + 4) + c := by
  rw [← Fintype.card_congr (proxy_equiv% (Vertex k h c))]
  simp
  ring


variable {occ : Fin h → Fin k × Fin c × Bool}
variable {i : Fin k} {j : Fin (h + 1)} {a : Fin c} {v : Vertex k h c}

def isPortOrEndpoint : Vertex k h c → Bool
  | .port .. | .endpoint .. => true
  | _ => false

theorem prevPort_kind (i : Fin k) (j : Fin (h + 1)) :
    isPortOrEndpoint (prevPort (c := c) i j) = true := by
  cases j using Fin.cases <;> simp [isPortOrEndpoint]

theorem nextPort_kind (i : Fin k) (j : Fin (h + 1)) :
    isPortOrEndpoint (nextPort (c := c) i j) = true := by
  cases j using Fin.lastCases <;> simp [isPortOrEndpoint]

theorem ne_prevPort_of_kind_false (u : Vertex k h c) (i : Fin k)
    (j : Fin (h + 1)) (hu : isPortOrEndpoint u = false) : u ≠ prevPort i j := by
  intro e
  have he := congrArg isPortOrEndpoint e
  simp only [hu, prevPort_kind] at he
  contradiction

theorem ne_nextPort_of_kind_false (u : Vertex k h c) (i : Fin k)
    (j : Fin (h + 1)) (hu : isPortOrEndpoint u = false) : u ≠ nextPort i j := by
  intro e
  have he := congrArg isPortOrEndpoint e
  simp only [hu, nextPort_kind] at he
  contradiction

theorem allowed_from_buffer_iff :
    Allowed occ (.buffer i j) v ↔ v = prevPort i j ∨ v = nextPort i j := by
  constructor
  · intro e
    generalize hv : Vertex.buffer i j = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro (rfl | rfl)
    · exact .bufferPrev i j
    · exact .bufferNext i j

theorem allowed_to_buffer_iff :
    Allowed occ v (.buffer i j) ↔ v = prevPort i j ∨ v = nextPort i j := by
  constructor
  · intro e
    generalize hv : Vertex.buffer i j = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro (rfl | rfl)
    · exact .prevBuffer i j
    · exact .nextBuffer i j

theorem allowed_to_clause_iff :
    Allowed occ v (.clause a) ↔ ∃ j, (occ j).2.1 = a ∧ v = .port (occ j).1 j (!(occ j).2.2) := by
  constructor
  · intro e
    generalize hv : Vertex.clause a = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨j, rfl, rfl⟩
    exact .enterClause j

end HCGadget

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_HCForward
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directed traversal determined by an exact-one assignment

The bit of each variable orients its entire track. At a satisfied occurrence
the traversal visits the clause vertex, then continues at the other port of
the same slot. The unique satisfied occurrence determines the outgoing arc
from each clause.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv

variable {k h c : ℕ}
variable (occ : Fin h → Fin k × Fin c × Bool) (x : Fin k → Bool)

/-- Occurrences are distinct slots, including repeated literals within a clause. -/
def Exact : Prop :=
  ∀ a : Fin c, ∃! j : Fin h, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2

variable (hx : Exact occ x)

/-- The unique satisfied occurrence at the clause. -/
noncomputable def chosen (a : Fin c) : Fin h := (hx a).exists.choose

theorem chosen_spec (a : Fin c) :
    (occ (chosen occ x hx a)).2.1 = a ∧
      x (occ (chosen occ x hx a)).1 = (occ (chosen occ x hx a)).2.2 :=
  (hx a).exists.choose_spec

theorem chosen_eq {a : Fin c} {j : Fin h}
    (hj : (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2) : chosen occ x hx a = j :=
  (hx a).unique (chosen_spec occ x hx a) hj

/-- The next vertex along the cycle specified by the assignment. -/
noncomputable def nextVertex : Vertex k h c → Vertex k h c
  | .sep i => .endpoint i (!x i)
  | .endpoint i b => if b = x i then .sep (finRotate k i)
      else .buffer i (if b then Fin.last h else 0)
  | .buffer i j => if x i then nextPort i j else prevPort i j
  | .port i j b => if b = x i then portBuffer i j b
      else if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1
      else .port i j (x i)
  | .clause a =>
    let j := chosen occ x hx a
    .port (occ j).1 j (occ j).2.2

theorem nextVertex_prevPort {i : Fin k} (hi : x i = true) (j : Fin (h + 1)) :
    nextVertex occ x hx (prevPort i j) = .buffer i j := by
  cases j using Fin.cases <;> simp [nextVertex, hi, portBuffer]

theorem nextVertex_nextPort {i : Fin k} (hi : x i = false) (j : Fin (h + 1)) :
    nextVertex occ x hx (nextPort i j) = .buffer i j := by
  cases j using Fin.lastCases <;> simp [nextVertex, hi, portBuffer]

theorem nextVertex_ingress (i : Fin k) (j : Fin h) :
    nextVertex occ x hx (.port i j (!x i)) =
      if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1 else .port i j (x i) := by
  cases hi : x i <;> simp [nextVertex, hi]

theorem nextVertex_clause_of_active {i : Fin k} {j : Fin h}
    (ha : (occ j).1 = i ∧ (occ j).2.2 = x i) :
    nextVertex occ x hx (.clause (occ j).2.1) = .port i j (x i) := by
  have hc := chosen_eq occ x hx (a := (occ j).2.1) (j := j) ⟨rfl, by rw [ha.1, ha.2]⟩
  simp [nextVertex, hc, ha.1, ha.2]

theorem nextVertex_surjective : Function.Surjective (nextVertex occ x hx) := by
  intro v
  cases v with
  | sep i =>
    let q := (finRotate k).symm i
    exact ⟨.endpoint q (x q), by simp only [nextVertex, ite_true, if_true, q, Equiv.apply_symm_apply]⟩
  | endpoint i b =>
    cases hb : b <;> cases hi : x i
    · exact ⟨.buffer i 0, by simp [nextVertex, hi]⟩
    · exact ⟨.sep i, by simp [nextVertex, hi]⟩
    · exact ⟨.sep i, by simp [nextVertex, hi]⟩
    · exact ⟨.buffer i (Fin.last h), by simp [nextVertex, hi]⟩
  | buffer i j =>
    cases hi : x i with
    | false => exact ⟨nextPort i j, nextVertex_nextPort occ x hx hi j⟩
    | true => exact ⟨prevPort i j, nextVertex_prevPort occ x hx hi j⟩
  | port i j b =>
    by_cases hb : b = x i
    · subst b
      by_cases ha : (occ j).1 = i ∧ (occ j).2.2 = x i
      · exact ⟨.clause (occ j).2.1, nextVertex_clause_of_active occ x hx ha⟩
      · exact ⟨.port i j (!x i), by rw [nextVertex_ingress, ite_eq_right ha]⟩
    · cases b <;> cases hi : x i <;> simp [hi] at hb
      · exact ⟨.buffer i j.castSucc, by simp [nextVertex, hi]⟩
      · exact ⟨.buffer i j.succ, by simp [nextVertex, hi]⟩
  | clause a =>
    let j := chosen occ x hx a
    obtain ⟨hc, hp⟩ := chosen_spec occ x hx a
    refine ⟨.port (occ j).1 j (!x (occ j).1), ?_⟩
    rw [nextVertex_ingress, ite_eq_left ⟨rfl, hp.symm⟩, hc]

/-- The traversal uses every vertex once as a successor. -/
noncomputable def cycleOfAssignment : Perm (Vertex k h c) :=
  Equiv.ofBijective (nextVertex occ x hx)
    ⟨Finite.injective_iff_surjective.mpr (nextVertex_surjective occ x hx),
      nextVertex_surjective occ x hx⟩

@[simp] theorem cycleOfAssignment_apply (v : Vertex k h c) :
    cycleOfAssignment occ x hx v = nextVertex occ x hx v := rfl

theorem nextVertex_allowed (v : Vertex k h c) :
    Allowed occ v (nextVertex occ x hx v) := by
  cases v with
  | sep i => exact .enterTrack _ _
  | endpoint i b =>
    by_cases hb : b = x i
    · simpa [nextVertex, hb] using Allowed.exitTrack (occ := occ) i b
    · cases b
      · simpa [nextVertex, hb] using Allowed.prevBuffer (occ := occ) i (0 : Fin (h + 1))
      · simpa [nextVertex, hb] using Allowed.nextBuffer (occ := occ) i (Fin.last h)
  | buffer i j =>
    cases hi : x i
    · simpa [nextVertex, hi] using Allowed.bufferPrev (occ := occ) i j
    · simpa [nextVertex, hi] using Allowed.bufferNext (occ := occ) i j
  | port i j b =>
    by_cases hb : b = x i
    · rw [nextVertex, ite_eq_left hb]
      cases b
      · simpa [portBuffer] using Allowed.nextBuffer (occ := occ) i j.castSucc
      · simpa [portBuffer] using Allowed.prevBuffer (occ := occ) i j.succ
    · have hn : (!b) = x i := by cases b <;> cases hi : x i <;> simp [hi] at *
      by_cases ha : (occ j).1 = i ∧ (occ j).2.2 = x i
      · have hs : (!(occ j).2.2) = b := by rw [ha.2, ← hn]; simp
        rw [nextVertex, ite_eq_right hb, ite_eq_left ha]
        have he := Allowed.enterClause (occ := occ) j
        rw [ha.1, hs] at he
        exact he
      · have inactive : (occ j).1 ≠ i ∨ (occ j).2.2 = b := by
          by_cases he : (occ j).1 = i
          · right
            have hs : (occ j).2.2 ≠ x i := fun H => ha ⟨he, H⟩
            cases b <;> cases hp : (occ j).2.2 <;> cases hi : x i <;> simp [hi, hp] at *
          · exact Or.inl he
        simpa [nextVertex, hb, ha, hn] using Allowed.cross (occ := occ) i j b inactive
  | clause a =>
    have he := Allowed.exitClause (occ := occ) (chosen occ x hx a)
    rw [(chosen_spec occ x hx a).1] at he
    exact he

end HCGadget

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_HCGadgetSpanning
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.HCGadget.cycleOfAssignment_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Connectivity of the directed Hamiltonian-cycle gadget

If each pair of ports and each buffer belongs to the same permutation cycle as its
neighbors, the whole variable track lies in one cycle. The separators join the tracks
in cyclic order, and a single incident port suffices to attach each clause.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv.Perm

variable {k h c : ℕ}

/-- The local connectivity conditions for variable tracks, separators and clause
vertices suffice to make the permutation a Hamiltonian cycle. -/
theorem isCycleOn_of_track_connections (π : Equiv.Perm (Vertex k h c)) (hk : 0 < k)
    (buffers : ∀ i j, π.SameCycle (prevPort i j) (.buffer i j) ∧
      π.SameCycle (.buffer i j) (nextPort i j))
    (pairs : ∀ i j, π.SameCycle (.port i j false) (.port i j true))
    (entries : ∀ i, ∃ b, π.SameCycle (.sep i) (.endpoint i b))
    (exits : ∀ i, ∃ b, π.SameCycle (.endpoint i b) (.sep (finRotate k i)))
    (clauses : ∀ a, ∃ i j b, π.SameCycle (.port i j b) (.clause a)) :
    π.IsCycleOn Set.univ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have toBuffer (i : Fin (k + 1)) (j : Fin (h + 1)) :
      π.SameCycle (.endpoint i false) (.buffer i j) := by
    induction j using Fin.induction with
    | zero => simpa using (buffers i 0).1
    | succ j ih =>
      have left : π.SameCycle (.buffer i j.castSucc) (.port i j false) := by
        simpa using (buffers i j.castSucc).2
      have right : π.SameCycle (.port i j true) (.buffer i j.succ) := by
        simpa using (buffers i j.succ).1
      exact ((ih.trans left).trans (pairs i j)).trans right
  have toEndpoint (i : Fin (k + 1)) (b : Bool) :
      π.SameCycle (.endpoint i false) (.endpoint i b) := by
    cases b with
    | false => exact SameCycle.rfl
    | true => simpa using (toBuffer i (Fin.last h)).trans (buffers i (Fin.last h)).2
  have fromSep (i : Fin (k + 1)) : π.SameCycle (.sep i) (.endpoint i false) := by
    obtain ⟨b, hb⟩ := entries i
    exact hb.trans (toEndpoint i b).symm
  have toSep (i : Fin (k + 1)) : π.SameCycle (.sep 0) (.sep i) := by
    induction i using Fin.induction with
    | zero => exact SameCycle.rfl
    | succ i ih =>
      obtain ⟨b, hb⟩ := exits i.castSucc
      have rot : finRotate (k + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [rot] at hb
      exact ((ih.trans (fromSep i.castSucc)).trans (toEndpoint i.castSucc b)).trans hb
  have track (i : Fin (k + 1)) : π.SameCycle (.sep 0) (.endpoint i false) :=
    (toSep i).trans (fromSep i)
  have port (i : Fin (k + 1)) (j : Fin h) (b : Bool) : π.SameCycle (.sep 0) (.port i j b) := by
    have left : π.SameCycle (.buffer i j.castSucc) (.port i j false) := by
      simpa using (buffers i j.castSucc).2
    have first := ((track i).trans (toBuffer i j.castSucc)).trans left
    cases b with
    | false => exact first
    | true => exact first.trans (pairs i j)
  have all (v : Vertex (k + 1) h c) : π.SameCycle (.sep 0) v := by
    cases v with
    | sep i => exact toSep i
    | endpoint i b => exact (track i).trans (toEndpoint i b)
    | buffer i j => exact (track i).trans (toBuffer i j)
    | port i j b => exact port i j b
    | clause a =>
      obtain ⟨i, j, b, hab⟩ := clauses a
      exact (port i j b).trans hab
  exact ⟨π.bijective.bijOn_univ, fun x _ y _ => (all x).symm.trans (all y)⟩

end HCGadget

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_HCForwardSpanning
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The assignment traversal connects all track and clause vertices in one directed cycle. -/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv.Perm

variable {k h c : ℕ} (occ : Fin h → Fin k × Fin c × Bool) (x : Fin k → Bool) (hx : Exact occ x)

theorem same_of_step {a b : Vertex k h c} (e : nextVertex occ x hx a = b) :
    (cycleOfAssignment occ x hx).SameCycle a b := by
  change cycleOfAssignment occ x hx a = b at e
  rw [← e]
  exact (SameCycle.refl _ _).apply_right

theorem cycleOfAssignment_buffers (i : Fin k) (j : Fin (h+1)) :
    (cycleOfAssignment occ x hx).SameCycle (prevPort i j) (.buffer i j) ∧
      (cycleOfAssignment occ x hx).SameCycle (.buffer i j) (nextPort i j) := by
  cases hi : x i with
  | false =>
    refine ⟨(same_of_step occ x hx ?_).symm,
      (same_of_step occ x hx (nextVertex_nextPort occ x hx hi j)).symm⟩
    simp [nextVertex, hi]
  | true =>
    refine ⟨same_of_step occ x hx (nextVertex_prevPort occ x hx hi j), same_of_step occ x hx ?_⟩
    simp [nextVertex, hi]

theorem cycleOfAssignment_slots (i : Fin k) (j : Fin h) :
    (cycleOfAssignment occ x hx).SameCycle (.port i j false) (.port i j true) := by
  have cross : (cycleOfAssignment occ x hx).SameCycle (.port i j (!x i)) (.port i j (x i)) := by
    by_cases ha : (occ j).1 = i ∧ (occ j).2.2 = x i
    · have hin : nextVertex occ x hx (.port i j (!x i)) = .clause (occ j).2.1 := by
        rw [nextVertex_ingress, ite_eq_left ha]
      exact (same_of_step occ x hx hin).trans (same_of_step occ x hx (nextVertex_clause_of_active occ x hx ha))
    · exact same_of_step occ x hx (by rw [nextVertex_ingress, ite_eq_right ha])
  cases hi : x i
  · simpa [hi] using cross.symm
  · simpa [hi] using cross

theorem cycleOfAssignment_enter (i : Fin k) :
    ∃ b, (cycleOfAssignment occ x hx).SameCycle (.sep i) (.endpoint i b) :=
  ⟨!x i, same_of_step occ x hx rfl⟩

theorem cycleOfAssignment_exit (i : Fin k) :
    ∃ b, (cycleOfAssignment occ x hx).SameCycle (.endpoint i b) (.sep (finRotate k i)) :=
  ⟨x i, same_of_step occ x hx (by simp [nextVertex])⟩

theorem cycleOfAssignment_clauses (a : Fin c) :
    ∃ i j b, (cycleOfAssignment occ x hx).SameCycle (.port i j b) (.clause a) := by
  let j := chosen occ x hx a
  have hc := chosen_spec occ x hx a
  refine ⟨(occ j).1, j, !x (occ j).1, same_of_step occ x hx ?_⟩
  rw [nextVertex_ingress, ite_eq_left ⟨rfl, hc.2.symm⟩, hc.1]

/-- Every exact-one assignment yields a spanning directed cycle using allowed arcs. -/
theorem cycleOfAssignment_spanning (hk : 0 < k) :
    (cycleOfAssignment occ x hx).IsCycleOn Set.univ :=
  isCycleOn_of_track_connections _ hk (cycleOfAssignment_buffers occ x hx)
    (cycleOfAssignment_slots occ x hx) (cycleOfAssignment_enter occ x hx)
    (cycleOfAssignment_exit occ x hx) (cycleOfAssignment_clauses occ x hx)

end HCGadget

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_GadgetPorts
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.HCGadget.cycleOfAssignment_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Port neighborhoods of the exact-one Hamiltonian-cycle graph -/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

variable {k h c : ℕ} {occ : Fin h → Fin k × Fin c × Bool}

theorem prevPort_buffer {i i' : Fin k} {j : Fin h} {b : Bool}
    (t : Fin (h + 1)) (he : prevPort (c := c) i' t = .port i j b) :
    .buffer i' t = portBuffer (c := c) i j b := by
  induction t using Fin.cases with
  | zero => simp at he
  | succ t => simp only [prevPort_succ, Vertex.port.injEq] at he; rcases he with ⟨rfl,rfl,rfl⟩; rfl

theorem nextPort_buffer {i i' : Fin k} {j : Fin h} {b : Bool}
    (t : Fin (h + 1)) (he : nextPort (c := c) i' t = .port i j b) :
    .buffer i' t = portBuffer (c := c) i j b := by
  induction t using Fin.lastCases with
  | last => simp at he
  | cast t => simp only [nextPort_castSucc, Vertex.port.injEq] at he; rcases he with ⟨rfl,rfl,rfl⟩; rfl

theorem Allowed.from_port {i : Fin k} {j : Fin h} {b : Bool} {v : Vertex k h c}
    (edge : Allowed occ (.port i j b) v) :
    v = portBuffer i j b ∨ (v = .port i j (!b) ∧ ((occ j).1 ≠ i ∨ (occ j).2.2 = b)) ∨
      (v = .clause (occ j).2.1 ∧ (occ j).1 = i ∧ b = !(occ j).2.2) := by
  generalize hs : Vertex.port i j b = u at edge
  cases edge with
  | prevBuffer i' t => exact Or.inl (prevPort_buffer t hs.symm)
  | nextBuffer i' t => exact Or.inl (nextPort_buffer t hs.symm)
  | cross i' j' b' hcross => cases hs; exact Or.inr (Or.inl ⟨rfl, hcross⟩)
  | enterClause j' => cases hs; simp
  | _ => cases hs

theorem Allowed.to_port {i : Fin k} {j : Fin h} {b : Bool} {u : Vertex k h c}
    (edge : Allowed occ u (.port i j b)) :
    u = portBuffer i j b ∨ (u = .port i j (!b) ∧ ((occ j).1 ≠ i ∨ (occ j).2.2 = !b)) ∨
      (u = .clause (occ j).2.1 ∧ (occ j).1 = i ∧ b = (occ j).2.2) := by
  generalize hs : Vertex.port i j b = v at edge
  cases edge with
  | bufferPrev i' t => exact Or.inl (prevPort_buffer t hs.symm)
  | bufferNext i' t => exact Or.inl (nextPort_buffer t hs.symm)
  | cross i' j' b' hcross => cases hs; exact Or.inr (Or.inl (by simpa using hcross))
  | exitClause j' => cases hs; simp
  | _ => cases hs

/-- The buffer next to an endpoint, indexed by its side of the track. -/
def endpointBuffer (i : Fin k) (b : Bool) : Vertex k h c :=
  .buffer i (if b then Fin.last h else 0)

theorem prevEndpoint_buffer {i i' : Fin k} {b : Bool}
    (t : Fin (h + 1)) (he : prevPort (c := c) i' t = .endpoint i b) :
    .buffer i' t = endpointBuffer (c := c) i b := by
  induction t using Fin.cases with
  | zero => simp only [prevPort_zero, Vertex.endpoint.injEq] at he; rcases he with ⟨rfl,rfl⟩; rfl
  | succ t => simp at he

theorem nextEndpoint_buffer {i i' : Fin k} {b : Bool}
    (t : Fin (h + 1)) (he : nextPort (c := c) i' t = .endpoint i b) :
    .buffer i' t = endpointBuffer (c := c) i b := by
  induction t using Fin.lastCases with
  | last => simp only [nextPort_last, Vertex.endpoint.injEq] at he; rcases he with ⟨rfl,rfl⟩; rfl
  | cast t => simp at he

theorem Allowed.from_endpoint {i : Fin k} {b : Bool} {v : Vertex k h c}
    (edge : Allowed occ (.endpoint i b) v) :
    v = endpointBuffer i b ∨ v = .sep (finRotate k i) := by
  generalize hs : Vertex.endpoint i b = u at edge
  cases edge with
  | prevBuffer i' t => exact Or.inl (prevEndpoint_buffer t hs.symm)
  | nextBuffer i' t => exact Or.inl (nextEndpoint_buffer t hs.symm)
  | exitTrack i' b' => cases hs; exact Or.inr rfl
  | _ => cases hs

theorem Allowed.to_endpoint {i : Fin k} {b : Bool} {u : Vertex k h c}
    (edge : Allowed occ u (.endpoint i b)) : u = endpointBuffer i b ∨ u = .sep i := by
  generalize hs : Vertex.endpoint i b = v at edge
  cases edge with
  | bufferPrev i' t => exact Or.inl (prevEndpoint_buffer t hs.symm)
  | bufferNext i' t => exact Or.inl (nextEndpoint_buffer t hs.symm)
  | enterTrack i' b' => cases hs; exact Or.inr rfl
  | _ => cases hs

/-- A spanning permutation cannot contain a 2-cycle: a track has at least four vertices. -/
theorem no_two_cycle (π : Equiv.Perm (Vertex k h c)) (cycle : π.IsCycleOn Set.univ)
    (i : Fin k) (v : Vertex k h c) : π (π v) ≠ v := by
  intro hv
  have hcy : π.IsCycleOn (Finset.univ : Finset (Vertex k h c)) := by simpa using cycle
  have hdiv := (hcy.pow_apply_eq (Finset.mem_univ v) (n := 2)).mp
    (by simpa [pow_two] using hv)
  rw [Finset.card_univ, card_vertex] at hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have hi : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hmul := Nat.le_mul_of_pos_left (3*h+4) hi
  omega

/-- A tour passes through each degree-two buffer from one side to the other. -/
theorem buffer_directions (π : Equiv.Perm (Vertex k h c)) (cycle : π.IsCycleOn Set.univ)
    (allowed : ∀ v, Allowed occ v (π v)) (i : Fin k) (t : Fin (h + 1)) :
    (π (.buffer i t) = nextPort i t ∧ π (prevPort i t) = .buffer i t) ∨
    (π (.buffer i t) = prevPort i t ∧ π (nextPort i t) = .buffer i t) := by
  obtain ⟨v, hv⟩ := π.surjective (.buffer i t)
  have he := allowed v
  rw [hv] at he
  have hin := allowed_to_buffer_iff.mp he
  have hout := allowed_from_buffer_iff.mp (allowed (.buffer i t))
  have hne := no_two_cycle π cycle i v
  rw [hv] at hne
  rcases hin with rfl | rfl
  · exact Or.inl ⟨hout.resolve_left hne, hv⟩
  · exact Or.inr ⟨hout.resolve_right hne, hv⟩

end HCGadget

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_HCReadback
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading an assignment from a spanning cycle of the exact-one graph

At a buffer, the predecessor and successor must lie on opposite sides. Two
consecutive buffers must point in the same direction: otherwise both intervening
ports would have to send edges to the same clause vertex, or both would need
incoming edges from it. Thus a single bit determines the direction of each track.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv

variable {k h c : ℕ} {occ : Fin h → Fin k × Fin c × Bool} {π : Perm (Vertex k h c)}

theorem cannot_return (cyc : π.IsCycleOn Set.univ) (i : Fin k) {u v : Vertex k h c}
    (go : π u = v) : π v ≠ u := by
  simpa only [go] using no_two_cycle π cyc i u

theorem allowed_predecessor (edge : ∀ v, Allowed occ v (π v)) (v : Vertex k h c) :
    Allowed occ (π.symm v) v := by simpa using edge (π.symm v)

theorem no_two_incoming_buffers (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h)
    (arrive : ∀ b, π (portBuffer i j b) = .port i j b) : False := by
  have out (b : Bool) : π (.port i j b) = .clause (occ j).2.1 := by
    rcases (edge (.port i j b)).from_port with hb | ⟨hc, _⟩ | ⟨hcl, _⟩
    · exact (cannot_return cyc i (arrive b) hb).elim
    · have he := π.injective (hc.trans (arrive (!b)).symm)
      simp [portBuffer] at he
    · exact hcl
  have he := π.injective ((out false).trans (out true).symm)
  simp at he

theorem no_two_outgoing_buffers (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h)
    (depart : ∀ b, π (.port i j b) = portBuffer i j b) : False := by
  have src (b : Bool) : π.symm (.port i j b) = .clause (occ j).2.1 := by
    rcases (allowed_predecessor edge (.port i j b)).to_port with hb | ⟨hc, _⟩ | ⟨hcl, _⟩
    · have hback := (π.symm_apply_eq.mp hb).symm
      exact (cannot_return cyc i (depart b) hback).elim
    · have he := (π.symm_apply_eq.mp hc).trans (depart (!b))
      simp [portBuffer] at he
    · exact hcl
  have he := π.symm.injective ((src false).trans (src true).symm)
  simp at he

/-- The two edges of a cycle incident to a buffer have the direction indicated
by the variable bit. -/
def trackDirection (π : Perm (Vertex k h c)) (i : Fin k) (j : Fin (h + 1))
    (bit : Bool) : Prop :=
  if bit then π (.buffer i j) = nextPort i j ∧ π (prevPort i j) = .buffer i j
  else π (.buffer i j) = prevPort i j ∧ π (nextPort i j) = .buffer i j

theorem trackDirection_step (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h) (bit : Bool)
    (here : trackDirection π i j.castSucc bit)
    (options : trackDirection π i j.succ true ∨ trackDirection π i j.succ false) :
    trackDirection π i j.succ bit := by
  cases bit with
  | false =>
    rcases options with right | left
    · have dep : ∀ b, π (.port i j b) = portBuffer i j b := by
        intro b
        cases b
        · simpa [portBuffer] using (show _ ∧ _ from here).2
        · simpa [portBuffer] using (show _ ∧ _ from right).2
      exact (no_two_outgoing_buffers cyc edge i j dep).elim
    · exact left
  | true =>
    rcases options with right | left
    · exact right
    · have arr : ∀ b, π (portBuffer i j b) = .port i j b := by
        intro b
        cases b
        · simpa [portBuffer] using (show _ ∧ _ from here).1
        · simpa [portBuffer] using (show _ ∧ _ from left).1
      exact (no_two_incoming_buffers cyc edge i j arr).elim

theorem trackDirections (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) :
    ∃ x : Fin k → Bool, ∀ i t, trackDirection π i t (x i) := by
  classical
  have options (i : Fin k) (t : Fin (h + 1)) :
      trackDirection π i t true ∨ trackDirection π i t false :=
    buffer_directions π cyc edge i t
  let x (i : Fin k) := decide (trackDirection π i 0 true)
  refine ⟨x, fun i t => ?_⟩
  induction t using Fin.induction with
  | zero =>
    by_cases hi : trackDirection π i 0 true
    · simp [x, hi]
    · simpa [x, hi] using (options i 0).resolve_left hi
  | succ j ih =>
    exact trackDirection_step cyc edge i j (x i) ih (options i j.succ)

theorem aligned_port_buffers {x : Fin k → Bool}
    (align : ∀ i t, trackDirection π i t (x i)) (i : Fin k) (j : Fin h) :
    π (portBuffer i j (!x i)) = .port i j (!x i) ∧
    π (.port i j (x i)) = portBuffer i j (x i) := by
  have left := align i j.castSucc
  have right := align i j.succ
  cases hx : x i <;> simp [trackDirection, hx] at left right <;> simp [portBuffer, left, right]

theorem aligned_endpoint_buffers {x : Fin k → Bool}
    (align : ∀ i t, trackDirection π i t (x i)) (i : Fin k) :
    π (endpointBuffer i (x i)) = .endpoint i (x i) ∧
    π (.endpoint i (!x i)) = endpointBuffer i (!x i) := by
  have left := align i 0
  have right := align i (Fin.last h)
  cases hx : x i <;> simp [trackDirection, hx] at left right <;> simp [endpointBuffer, left, right]

theorem aligned_ingress {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) (j : Fin h) :
    π (.port i j (!x i)) =
      if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1 else .port i j (x i) := by
  rcases (edge (.port i j (!x i))).from_port with hb | ⟨direct, hinactive⟩ | ⟨detour, hi, hb⟩
  · exact (cannot_return cyc i (aligned_port_buffers align i j).1 hb).elim
  · have h : ¬ ((occ j).1 = i ∧ (occ j).2.2 = x i) := by
      rintro ⟨hi, hb⟩
      rcases hinactive with hn | hn
      · exact hn hi
      · simp [hb] at hn
    simpa [h] using direct
  · have h : (occ j).1 = i ∧ (occ j).2.2 = x i := ⟨hi, by simpa using (congrArg Bool.not hb).symm⟩
    simpa [h] using detour

theorem aligned_detour_exit {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) (j : Fin h) (active : (occ j).1 = i ∧ (occ j).2.2 = x i) :
    π (.clause (occ j).2.1) = .port i j (x i) := by
  rcases (allowed_predecessor edge (.port i j (x i))).to_port with hb | ⟨cross, _⟩ | ⟨detour, _⟩
  · exact (cannot_return cyc i (aligned_port_buffers align i j).2
      (π.symm_apply_eq.mp hb).symm).elim
  · have depart := aligned_ingress cyc edge align i j
    rw [ite_eq_left active] at depart
    have he := (π.symm_apply_eq.mp cross).trans depart
    cases he
  · exact (π.symm_apply_eq.mp detour).symm

theorem aligned_track_end {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) :
    π (.sep i) = .endpoint i (!x i) ∧ π (.endpoint i (x i)) = .sep (finRotate k i) := by
  obtain ⟨arrive, depart⟩ := aligned_endpoint_buffers align i
  constructor
  · rcases (allowed_predecessor edge (.endpoint i (!x i))).to_endpoint with hb | hs
    · exact (cannot_return cyc i depart (π.symm_apply_eq.mp hb).symm).elim
    · exact (π.symm_apply_eq.mp hs).symm
  · exact (edge (.endpoint i (x i))).from_endpoint.resolve_left (cannot_return cyc i arrive)

theorem aligned_exact {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i)) :
    Exact occ x := by
  intro a
  obtain ⟨j, hcl, hpred⟩ := allowed_to_clause_iff.mp (allowed_predecessor edge (.clause a))
  have toClause := (π.symm_apply_eq.mp hpred).symm
  have active : x (occ j).1 = (occ j).2.2 := by
    by_contra h
    have he : (!(occ j).2.2) = x (occ j).1 := by
      cases ha : (occ j).2.2 <;> cases hx : x (occ j).1 <;> simp_all
    rw [he, (aligned_port_buffers align (occ j).1 j).2] at toClause
    cases toClause
  refine ⟨j, ⟨hcl, active⟩, ?_⟩
  rintro s ⟨hs, hv⟩
  have from_s := aligned_ingress cyc edge align (occ s).1 s
  rw [ite_eq_left ⟨rfl, hv.symm⟩, hs] at from_s
  have he := π.injective (from_s.trans toClause.symm)
  exact (Vertex.port.inj he).2.1

theorem read_aligned_cycle {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (exactly : Exact occ x) (v : Vertex k h c) : π v = nextVertex occ x exactly v := by
  cases v with
  | sep i => exact (aligned_track_end cyc edge align i).1
  | endpoint i b =>
    by_cases hb : b = x i
    · subst b
      simpa [nextVertex] using (aligned_track_end cyc edge align i).2
    · have he : b = !(x i) := by cases b <;> cases hx : x i <;> simp_all
      rw [nextVertex, ite_eq_right hb, he]
      exact (aligned_endpoint_buffers align i).2
  | buffer i j =>
    have atBuffer := align i j
    cases hi : x i <;> simp [trackDirection, hi] at atBuffer <;> simp [nextVertex, hi, atBuffer]
  | port i j b =>
    by_cases hb : b = x i
    · subst b
      simpa [nextVertex] using (aligned_port_buffers align i j).2
    · have he : b = !(x i) := by cases b <;> cases hx : x i <;> simp_all
      rw [he, nextVertex_ingress]
      exact aligned_ingress cyc edge align i j
  | clause a =>
    let j := chosen occ x exactly a
    obtain ⟨hcl, hv⟩ := chosen_spec occ x exactly a
    have he := aligned_detour_exit cyc edge align (occ j).1 j ⟨rfl, hv.symm⟩
    change π (.clause a) = .port (occ j).1 j (occ j).2.2
    simpa only [j, hcl, hv] using he

/-- Every allowed spanning cycle is precisely the traversal constructed from
an assignment satisfying every exact-one constraint. -/
theorem exists_exact_assignment (cyc : π.IsCycleOn Set.univ) (edge : ∀ v, Allowed occ v (π v)) :
    ∃ (x : Fin k → Bool) (hx : Exact occ x), π = cycleOfAssignment occ x hx := by
  obtain ⟨x, align⟩ := trackDirections cyc edge
  let hx := aligned_exact cyc edge align
  exact ⟨x, hx, Equiv.ext (read_aligned_cycle cyc edge align hx)⟩

/-- The outgoing arc at each separator recovers its track bit, so distinct
satisfying assignments give distinct tours. -/
theorem cycleOfAssignment_injective (occ : Fin h → Fin k × Fin c × Bool) :
    Function.Injective (fun x : {x : Fin k → Bool // Exact occ x} =>
      cycleOfAssignment occ x.val x.property) := by
  intro x y he
  apply Subtype.ext
  funext i
  have e := Equiv.congr_fun he (.sep i)
  have hb := (Vertex.endpoint.inj (show Vertex.endpoint (h := h) (c := c) i (!(x.val i)) =
    .endpoint i (!(y.val i)) from e)).2
  simpa using congrArg Bool.not hb

end HCGadget

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_HCWeighted
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact-one generating polynomials as Hamiltonian-cycle projections

Each satisfying assignment yields one allowed spanning cycle. Its entry arcs
record the selected variable weights. Summing the weights of these cycles
therefore gives the weighted exact-one polynomial over any commutative ring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open MvPolynomial Equiv
open scoped Classical

variable {R τ : Type*} [CommSemiring R] {k h c : ℕ}
variable (occ : Fin h → Fin k × Fin c × Bool)

/-- The entering arc records a true bit by its variable or scalar weight. All
other allowed arcs carry one. -/
def arcWeight (w : Projection R (Fin k) τ) : Vertex k h c → Vertex k h c → τ ⊕ R
  | .sep i, .endpoint _ false => w i
  | _, _ => .inr 1

/-- Spanning cycles in the exact-one gadget that follow an allowed directed edge at every
vertex. -/
abbrev Admissible (occ : Fin h → Fin k × Fin c × Bool) :=
  {π : Perm (Vertex k h c) // π.IsCycleOn Set.univ ∧ ∀ v, Allowed occ v (π v)}

/-- Turn an exact satisfying assignment into its directed spanning cycle through the variable
tracks and clause vertices. -/
noncomputable def toCycle (hk : 0 < k) (x : {x : Fin k → Bool // Exact occ x}) : Admissible occ :=
  ⟨cycleOfAssignment occ x x.2, cycleOfAssignment_spanning occ x x.2 hk, nextVertex_allowed occ x x.2⟩

/-- The weight-preserving encoding of exact-one assignments as allowed Hamiltonian tours. -/
noncomputable def assignmentsEquiv (hk : 0 < k) :
    {x : Fin k → Bool // Exact occ x} ≃ Admissible occ :=
  Equiv.ofBijective (toCycle occ hk) ⟨
    fun _ _ e => cycleOfAssignment_injective occ (congrArg Subtype.val e),
    fun π => by
      obtain ⟨x, hx, he⟩ := exists_exact_assignment π.2.1 π.2.2
      exact ⟨⟨x, hx⟩, Subtype.ext he.symm⟩⟩

end HCGadget

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_PermanentCoefficient
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The permanent as a squarefree column coefficient

In a product of row forms, a summand chooses one column in each row. It contributes
to the monomial using every column once precisely when the choices form a permutation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]

/-- One occurrence of each column. -/
noncomputable def fullDegree (V : Type*) [Fintype V] : V →₀ ℕ :=
  ∑ j : V, Finsupp.single j 1

@[simp] theorem fullDegree_apply (j : V) : fullDegree V j = 1 := by
  simp [fullDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The product of the row forms over an arbitrary finite index type. -/
noncomputable def rowProduct (M : Matrix V V R) : MvPolynomial V R :=
  ∏ i, ∑ j, C (M i j) * X j

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_PermanentEquality
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An equality gadget for the permanent

The three internal rows have column weights `(-b,-b,b)`, `(-1,-1,1)`,
and `(1,1,1)`. The first two rows can also exit with weights `A` and `B`.
Taking the coefficient that fills every internal column exactly once
cancels the choices that use only one incoming port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Product of the three internal row forms, including the two possible exits. -/
noncomputable def equalityRows (b A B : R) : MvPolynomial (Fin 3) R :=
  (-C b * X 0 - C b * X 1 + C b * X 2 + C A) *
    (-X 0 - X 1 + X 2 + C B) * (X 0 + X 1 + X 2)

/-- Weights of the internal directed edges, in port order. -/
def equalityMatrix (b : R) : Matrix (Fin 3) (Fin 3) R :=
  !![-b, -b, b; -1, -1, 1; 1, 1, 1]

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_PermanentRings
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Variable rings in the permanent reduction

Each row of a variable ring chooses its own column or the next column cyclically.
Covering all columns exactly once forces a common choice throughout each ring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open scoped BigOperators

/-- One ring of length `m + 2` for each of the `k` variables. -/
abbrev RingRow (k m : ℕ) := Fin k × Fin (m + 2)

variable {k m : ℕ}

/-- The false edge stays in the column of its row. The true edge advances cyclically. -/
def ringTarget (u : RingRow k m) (b : Bool) : RingRow k m :=
  (u.1, if b then u.2 + 1 else u.2)

/-- Reading the orientation at position zero identifies consistent choices with
Boolean assignments to the variables. -/
def ringChoicesEquiv (k m : ℕ) :
    {b : RingRow k m → Bool // ∀ v j, b (v, j) = b (v, 0)} ≃ (Fin k → Bool) where
  toFun b v := b.1 (v, 0)
  invFun x := ⟨fun u => x u.1, fun _ _ => rfl⟩
  left_inv b := Subtype.ext (funext fun u => (b.2 u.1 u.2).symm)
  right_inv _ := rfl

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_PermanentGraph
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The cycle-cover graph for exact-one clauses

For each occurrence `g` there are three internal vertices. Its first port meets the
arc of the variable ring corresponding to the satisfying literal. Its second port
meets the loop of its clause. Separate occurrence gadgets distinguish all parallel
clause loops. One unmarked row on each ring carries the weight of a true assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

/-- Vertices outside the equality gadgets, consisting of variable-ring rows and clause
vertices. -/
abbrev Exterior (k m c : ℕ) := RingRow k m ⊕ Fin c
/-- The three internal vertices of each literal occurrence's equality gadget. -/
abbrev Interior (m : ℕ) := Fin m × Fin 3
/-- The full index set of the permanent matrix, including the equality gadgets, rings, and
clauses. -/
abbrev Vertex (k m c : ℕ) := Interior m ⊕ Exterior k m c

variable {k m c : ℕ} (occ : Fin m → Fin k × Fin c × Bool)

/-- The ring row assigned to an occurrence, on the ring of that occurrence's variable. -/
def markedPosition (g : Fin m) : RingRow k m := ((occ g).1, ⟨g.val, by omega⟩)

/-- The marked arc exists only on the ring of the occurrence's variable and only in
its satisfying direction. -/
def markedPort (u : RingRow k m) (choice : Bool) : Option (Fin m) :=
  if h : u.2.val < m then
    let g : Fin m := ⟨u.2.val, h⟩
    if (occ g).1 = u.1 ∧ choice = (occ g).2.2 then some g else none
  else none

/-- Destination of a ring arc, before the gadget's internal rows are expanded. -/
def ringEntry (u : RingRow k m) (a : Bool) : Vertex k m c :=
  (markedPort occ u a).elim (.inr (.inl (ringTarget u a))) (fun g => .inl (g, 0))

/-- The exterior ring vertex reached when an occurrence gadget takes the satisfying ring
direction. -/
def ringExit (g : Fin m) : Exterior k m c := .inl (ringTarget (markedPosition occ g) (occ g).2.2)

/-- The clause vertex connected to the outgoing clause port of this occurrence. -/
def clauseExit (g : Fin m) : Exterior k m c := .inr (occ g).2.1

/-- A true ring direction uses a variable label only on the dedicated row `m`. -/
def ringLabel {F : Type*} [One F] (u : RingRow k m) (a : Bool) : Fin k ⊕ F :=
  if a = true ∧ u.2.val = m then .inl u.1 else .inr 1

/-- Evaluate a ring arc at the supplied weights. Only the true direction on the dedicated row
`m` contributes the variable weight. -/
def ringWeight {R : Type*} [One R] (w : Fin k → R) (u : RingRow k m) (a : Bool) : R :=
  (ringLabel u a).elim w id

/-- Every adjacency entry is a single variable or a single scalar. -/
def graphLabels {F : Type*} [CommRing F] (b : F) : Vertex k m c → Vertex k m c → Fin k ⊕ F
  | .inl (g, i), .inl (h, j) => .inr (if g = h then equalityMatrix b i j else 0)
  | .inl (g, i), .inr v => .inr (if (i = 0 ∧ v = ringExit occ g) ∨
      (i = 1 ∧ v = clauseExit occ g) then 1 else 0)
  | .inr (.inl u), v => if v = ringEntry occ u false then ringLabel u false else
      if v = ringEntry occ u true then ringLabel u true else .inr 0
  | .inr (.inr a), .inl (g, j) => .inr (if (occ g).2.1 = a ∧ j = 1 then 1 else 0)
  | .inr (.inr _), .inr _ => .inr 0

/-- The matrix obtained by evaluating all arc labels of the permanent gadget at the specified
weights and equality-gadget parameter. -/
def graphMatrix {R : Type*} [CommRing R] (w : Fin k → R) (b : R) : Matrix (Vertex k m c) (Vertex k m c) R :=
  fun u v => (graphLabels occ b u v).elim w id

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_PermanentDirect
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct ring edges

An unmarked edge contributes its destination column immediately. A marked edge
acquires its exterior column when the occurrence gadget uses its ring exit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

/-- Product of the exterior column variables contributed by direct ring edges. -/
noncomputable def directProduct {k m c : ℕ} {R : Type*} [CommSemiring R]
    (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool) :
    MvPolynomial (Exterior k m c) R :=
  ∏ u, if (markedPort occ u (a u)).isSome then 1 else X (.inl (ringTarget u (a u)))

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_PermanentClauseChoices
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

/-- Each clause chooses an occurrence which belongs to it. -/
def ownerOK (occ : Fin m → Fin k × Fin c × Bool) (y : Fin c → Fin m) : Prop :=
  ∀ a, (occ (y a)).2.1 = a

/-- The occurrence numbered `j` is the choice of its clause. -/
def selected (occ : Fin m → Fin k × Fin c × Bool) (y : Fin c → Fin m) (j : Fin m) : Prop :=
  y (occ j).2.1 = j

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_PermanentExpandedTerm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding the rows outside the equality gadgets

A term chooses a direction in each variable-ring row and an occurrence in
each clause row. The internal gadget rows are kept together until their
three squarefree column coefficients are extracted.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {k m c : ℕ} {R : Type*} [CommRing R]

/-- The summand associated to the choices in all exterior rows. -/
noncomputable def expandedTerm (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R) :=
  (∏ g, rename (Prod.mk g) (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
    (∏ u, C (C (ringWeight w u (a u))) *
      sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u)))) *
    (∏ i, if (occ (y i)).2.1 = i then X (y i, 1) else 0)

end PermanentReduction

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_TransferIntegerGraph
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform projections from an integer weighted CNF

The graph sizes in §12 depend only on the clauses. We construct the Hamiltonian
projection over the integers and the permanent projection over the localization
of the integers at two. Changing the coefficient ring then preserves the same
source sizes and the same choices of variable labels.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP VPVNP.HardnessCNF MvPolynomial

variable {R S σ τ : Type*} [CommSemiring R] [CommSemiring S] {k : ℕ}

/-- Keep the variable labels of a projection and apply a ring homomorphism to its scalars. -/
def castProjection (f : R →+* S) (w : Projection R σ τ) : Projection S σ τ :=
  fun i => (w i).map id f

/-- The only coefficient inversion used by the permanent graph is that of two. -/
abbrev DyadicIntegers := Localization.Away (2 : ℤ)

/-- Specialization of the dyadic scalar labels to any field whose characteristic differs
from two, including characteristic zero. -/
noncomputable def dyadicToField (F : Type*) [Field F] (q : ℕ) [CharP F q] (hq : q ≠ 2) :
    DyadicIntegers →+* F :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom F)
    (by simpa using (Ring.two_ne_zero (by simpa [ringChar.eq F q] using hq) : (2 : F) ≠ 0).isUnit)

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.VPVNP_MatchClauses
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.ExactOne.solutionsEquiv_apply _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses _root_.OAI.Computability.VPVNP.ExactOne.encode_data _root_.OAI.Computability.VPVNP.ExactOne.encode_filler _root_.OAI.Computability.VPVNP.ExactOne.encode_selector _root_.OAI.Computability.VPVNP.ExactOne.original_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Boolean flags for matching finite words

Each match flag is equivalent to a conjunction of prescribed bit values.
There is one binary implication per bit and one clause for the converse.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

open scoped Classical

variable {k : ℕ} {I : Type*} [Fintype I]

noncomputable def indices (I : Type*) [Fintype I] : List I :=
  (List.finRange _).map (Fintype.equivFin I).symm

@[simp] theorem mem_indices (i : I) : i ∈ indices I := by
  simp [indices]
  exact (Fintype.equivFin I).symm.surjective i

@[simp] theorem length_indices : (indices I).length = Fintype.card I := by
  simp [indices]

/-- Conjunction over a finite index type. -/
noncomputable def meetCNF (c : I → CNF k) : CNF k := (indices I).flatMap c

theorem satisfies_meetCNF (c : I → CNF k) (x : Fin k → Bool) :
    Satisfies (meetCNF c) x ↔ ∀ i, Satisfies (c i) x := by
  simp [Satisfies, meetCNF]
  aesop

/-- A flag is set exactly when the payload bits match the specified word. -/
noncomputable def matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool) : CNF k :=
  ((flag, true) :: (indices I).map (fun i => (bit i, !(target i)))) ::
    (indices I).map (fun i => [(flag, false), (bit i, target i)])

theorem satisfies_matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool)
    (x : Fin k → Bool) :
    Satisfies (matchClauses flag bit target) x ↔ (x flag = true ↔ ∀ i, x (bit i) = target i) := by
  have hneg (i : I) : (x (bit i) = !target i) ↔ x (bit i) ≠ target i := by
    cases x (bit i) <;> cases target i <;> decide
  simp only [Satisfies, matchClauses, List.forall_mem_cons, List.forall_mem_map,
    List.exists_mem_cons_iff, mem_indices, forall_const, List.not_mem_nil, false_and,
    exists_false, or_false]
  have hreverse : (∃ l ∈ (indices I).map (fun i => (bit i, !target i)), x l.1 = l.2) ↔
      ∃ i, x (bit i) ≠ target i := by
    constructor
    · rintro ⟨_, hm, hx⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨i, (hneg i).mp hx⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, List.mem_map.mpr ⟨i, mem_indices _, rfl⟩, (hneg i).mpr hi⟩
  rw [hreverse]
  cases x flag <;> simp

end HardnessCNF

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.BorderVNP_UnsignedTranscript
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.Computability.VPVNP.ExactOne.length_pad _root_.OAI.Computability.VPVNP.ExactOne.literalCount_pad _root_.OAI.Computability.VPVNP.ExactOne.solutionsEquiv_apply _root_.OAI.Computability.VPVNP.HardnessCNF.satisfies_normalizeClauses _root_.OAI.Computability.VPVNP.HardnessCNF.weightedCNF_normalizeClauses _root_.OAI.Computability.VPVNP.ExactOne.encode_data _root_.OAI.Computability.VPVNP.ExactOne.encode_filler _root_.OAI.Computability.VPVNP.ExactOne.encode_selector _root_.OAI.Computability.VPVNP.ExactOne.original_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clause constraints for the signed path transcript

The unsigned tabular verifier reads a proposed transcript. Each gate contributes
at most seven literals. The two constant slots are pinned to their Boolean values
by the caller. Thus the proof applies even when a gate references a constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TranscriptCNF

open VPVNP VPVNP.BooleanTranscript VPVNP.HardnessCNF

variable {k g : ℕ} {σ : Type*}

/-- The payload slot supplying a constant, input, or earlier gate. -/
def address (constant : Bool → Fin k) (input : σ → Fin k) (wire : Fin g → Fin k) :
    Ref Bool σ g → Fin k
  | .const b => constant b
  | .var i => input i
  | .gate j => wire j

/-- Reading the slot agrees with reading the reference after the constants have been pinned. -/
theorem address_read (constant : Bool → Fin k) (input : σ → Fin k) (wire : Fin g → Fin k)
    (x : Fin k → Bool) (hc : ∀ b, x (constant b) = b) (r : Ref Bool σ g) :
    x (address constant input wire r) = r.read id (x ∘ input) (x ∘ wire) := by
  cases r with
  | const b => exact hc b
  | var | gate => rfl

noncomputable def gateClauses (a : Ref Bool σ g → Fin k) (o : Fin k) : Gate σ g → CNF k
  | .and u v => matchClauses o (fun b : Bool => if b then a v else a u) (fun _ => true)
  | .not u => matchClauses o (fun _ : Unit => a u) (fun _ => false)

theorem gateClauses_correct (c : Bool → Fin k) (i : σ → Fin k) (w : Fin g → Fin k)
    (o : Fin k) (h : Gate σ g) (x : Fin k → Bool) (hc : ∀ b, x (c b) = b) :
    Satisfies (gateClauses (address c i w) o h) x ↔ x o = h.eval (x ∘ i) (x ∘ w) := by
  cases h with
  | and a b =>
    rw [gateClauses, satisfies_matchClauses]
    rw [Bool.eq_iff_iff (a := x o) (b := (Gate.and a b).eval (x ∘ i) (x ∘ w))]
    simp [Gate.eval, address_read _ _ _ _ hc]
  | not a =>
    rw [gateClauses, satisfies_matchClauses]
    rw [Bool.eq_iff_iff (a := x o) (b := (Gate.not a).eval (x ∘ i) (x ∘ w))]
    simp [Gate.eval, address_read _ _ _ _ hc]

/-- Conjunction of the gate clauses splits at a list concatenation. -/
theorem satisfies_append (a b : CNF k) (x : Fin k → Bool) :
    Satisfies (a ++ b) x ↔ Satisfies a x ∧ Satisfies b x := by
  exact List.forall_mem_append

/-- The local truth-table clauses of a shared Boolean program. -/
noncomputable def programClauses (constant : Bool → Fin k) (input : σ → Fin k) :
    {g : ℕ} → Program σ g → (Fin g → Fin k) → CNF k
  | _, .nil, _ => []
  | j+1, .snoc p h, w =>
    programClauses constant input p (w ∘ Fin.castSucc) ++
      gateClauses (address constant input (w ∘ Fin.castSucc)) (w (Fin.last j)) h

/-- The only satisfying assignment to the gate slots is the computed transcript. -/
theorem satisfies_programClauses (constant : Bool → Fin k) (input : σ → Fin k)
    (p : Program σ g) (wire : Fin g → Fin k) (x : Fin k → Bool) (hc : ∀ b, x (constant b) = b) :
    Satisfies (programClauses constant input p wire) x ↔ x ∘ wire = p.run (x ∘ input) := by
  induction p with
  | nil => simpa [programClauses, Satisfies] using (Subsingleton.elim (x ∘ wire) (Program.nil.run (x ∘ input)))
  | @snoc j p h ih =>
    rw [programClauses, satisfies_append, ih, gateClauses_correct _ _ _ _ _ _ hc]
    change (Fin.init (x ∘ wire) = p.run (x ∘ input) ∧
      x (wire (Fin.last j)) = h.eval (x ∘ input) (Fin.init (x ∘ wire))) ↔
      x ∘ wire = Fin.snoc (p.run (x ∘ input)) (h.eval (x ∘ input) (p.run (x ∘ input)))
    constructor
    · rintro ⟨hw,hl⟩
      rw [← hw, ← hl]
      exact (Fin.snoc_init_self (x ∘ wire)).symm
    · intro e
      have hw := congrArg Fin.init e
      have hl := congrFun e (Fin.last j)
      simp only [Fin.init_snoc] at hw
      exact ⟨hw, by simpa only [hw, Fin.snoc_last, Function.comp_apply] using hl⟩

end TranscriptCNF

end BorderVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_Basic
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

def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y

universe u


end HyperbolicObstruction


end
end
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_CATZero
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

theorem segment_spec (h : CATZero X) (x y : X) :
    IsSegment (segment h x y) x y := (h x y).choose_spec.1

theorem segment_cn (h : CATZero X) (x y z : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist z (segment h x y t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (h x y).choose_spec.2 z t ht

theorem segment_left (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist x (segment h x y t) = t * dist x y := by
  have hs := (segment_spec h x y).2.2 0 (by norm_num) t ht
  rw [(segment_spec h x y).1] at hs
  simpa only [zero_sub, abs_neg, abs_of_nonneg ht.1] using hs

theorem segment_right (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h x y t) y = (1 - t) * dist x y := by
  have hs := (segment_spec h x y).2.2 t ht 1 (by norm_num)
  rw [(segment_spec h x y).2.1] at hs
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at hs
  simpa only [neg_sub] using hs

/-- CAT(0) comparison applies to any point with the prescribed division
    distances, rather than just to the initially chosen segment. -/
theorem eq_segment_of_dist (h : CATZero X) {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : dist x p = t * dist x y)
    (hy : dist p y = (1 - t) * dist x y) :
    p = segment h x y t := by
  have hc := segment_cn h x y p ht
  rw [dist_comm p x, hx, hy] at hc
  have hz : dist p (segment h x y t) ^ 2 ≤ 0 := by nlinarith [hc]
  have hn : 0 ≤ dist p (segment h x y t) := dist_nonneg
  exact dist_eq_zero.mp (by nlinarith)

/-- Metric midpoint, available without completeness or properness. -/
def mid (h : CATZero X) (x y : X) : X := segment h x y (1 / 2)

theorem dist_left_mid (h : CATZero X) (x y : X) :
    dist x (mid h x y) = dist x y / 2 := by
  simpa [mid, div_eq_mul_inv, mul_comm] using segment_left h x y (t := 1 / 2) (by norm_num)

theorem dist_mid_right (h : CATZero X) (x y : X) :
    dist (mid h x y) y = dist x y / 2 := by
  have hs := segment_right h x y (t := 1 / 2) (by norm_num)
  norm_num at hs
  simpa [mid, div_eq_mul_inv, mul_comm] using hs

theorem mid_cn (h : CATZero X) (x y z : X) :
    dist z (mid h x y) ^ 2 ≤
      (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have hc := segment_cn h x y z (t := 1 / 2) (by norm_num)
  dsimp [mid]
  linarith [hc]

/-- Source Lemma `energy:quadrilateral`, with its midpoint error retained. -/
theorem quadrilateral (h : CATZero X) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 + 4 * dist (mid h a c) (mid h b d) ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have hb := mid_cn h a c b
  have hd := mid_cn h a c d
  have hm := mid_cn h b d (mid h a c)
  rw [dist_comm b (mid h a c), dist_comm b a] at hb
  rw [dist_comm d (mid h a c), dist_comm d c] at hd
  linarith

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction

/-- The metric description of nonnegative radial dilations in a Euclidean
cone, with the angular cosine eliminated by polarization. No linear or
associative addition is included. -/
structure ConeData (X : Type*) [MetricSpace X] where
  vertex : X
  scale : ℝ → X → X
  scale_zero : ∀ x, scale 0 x = vertex
  scale_one : ∀ x, scale 1 x = x
  radial_metric : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ x y : X,
    dist (scale r x) (scale s y) ^ 2 =
      (r ^ 2 - r * s) * dist vertex x ^ 2 +
      (s ^ 2 - r * s) * dist vertex y ^ 2 + r * s * dist x y ^ 2

namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

def normSq (x : X) : ℝ := dist T.vertex x ^ 2

def pairing (x y : X) : ℝ := (T.normSq x + T.normSq y - dist x y ^ 2) / 2

@[simp] theorem pairing_self (x : X) : T.pairing x x = T.normSq x := by
  simp [pairing]

@[simp] theorem normSq_vertex : T.normSq T.vertex = 0 := by simp [normSq]

@[simp] theorem pairing_vertex (x : X) : T.pairing T.vertex x = 0 := by
  simp [pairing, normSq]


@[simp] theorem normSq_eq_zero (x : X) : T.normSq x = 0 ↔ x = T.vertex := by
  simp [normSq, dist_eq_zero, eq_comm]

/-- The manuscript's two-vector cone addition (not an associative operation). -/
def add (h : CATZero X) (x y : X) : X := T.scale 2 (CATZero.mid h x y)

/-- Equal-length opposite points of a cone. The zero pair is permitted. -/
def Opposite (c d : X) : Prop :=
  T.normSq c = T.normSq d ∧ T.pairing c d = -T.normSq c

/-- The zero set of the sum of the two Busemann coordinates of an axis.
All splitting identities used below are proved from CN, not assumed. -/
def Parallel (c d x : X) : Prop := T.pairing c x + T.pairing d x = 0

def translate (h : CATZero X) (c : X) (t : ℝ) (x : X) : X :=
  T.add h x (T.scale t c)

end ConeData
end HyperbolicObstruction

end
end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_TangentRay
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]

theorem segment_dist (h : CATZero X) (x y : X) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h x y s) (segment h x y t) = |s - t| * dist x y :=
  (segment_spec h x y).2.2 s hs t ht

theorem segment_mul (h : CATZero X) (x y : X) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segment h x (segment h x y t) s = segment h x y (s * t) := by
  have hst : s * t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1, by nlinarith [ht.2, mul_nonneg (sub_nonneg.mpr hs.2) ht.1]⟩
  symm
  apply eq_segment_of_dist h hs
  · rw [segment_left h x y hst, segment_left h x y ht]
    ring
  · rw [segment_dist h x y hst ht, segment_left h x y ht,
      abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) ht.1])]
    ring

/-- Radial contraction, used in the construction of the tangent pseudometric. -/
theorem radial_contraction (h : CATZero X) (o x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h o x t) (segment h o y t) ≤ t * dist x y := by
  have ha := segment_cn h o y (segment h o x t) ht
  have hb := segment_cn h o x y ht
  rw [dist_comm (segment h o x t) o, segment_left h o x ht,
    dist_comm (segment h o x t) y] at ha
  rw [dist_comm y o, dist_comm y x] at hb
  have hab : dist (segment h o x t) (segment h o y t) ^ 2 ≤ t ^ 2 * dist x y ^ 2 := by
    nlinarith [mul_nonneg ht.1
      (show 0 ≤ (1 - t) * dist o y ^ 2 + t * dist x y ^ 2 -
        t * (1 - t) * dist o x ^ 2 - dist y (segment h o x t) ^ 2 by linarith)]
  nlinarith [dist_nonneg (x := segment h o x t) (y := segment h o y t),
    mul_nonneg ht.1 (dist_nonneg (x := x) (y := y))]

/-- A comparison scalar product at two positive positions on radial segments.
Its supremum as the positions decrease is the tangent scalar product. -/
def radialPairing (h : CATZero X) (o x y : X) (a b : ℝ) : ℝ :=
  (a ^ 2 * dist o x ^ 2 + b ^ 2 * dist o y ^ 2 -
    dist (segment h o x a) (segment h o y b) ^ 2) / (2 * a * b)

theorem radialPairing_comm (h : CATZero X) (o x y : X) (a b : ℝ) :
    radialPairing h o x y a b = radialPairing h o y x b a := by
  unfold radialPairing
  rw [dist_comm (segment h o x a) (segment h o y b)]
  ring

theorem radialPairing_upper (h : CATZero X) (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing h o x y a b ≤ dist o x * dist o y := by
  have hdx := dist_triangle o (segment h o y b) (segment h o x a)
  have hdy := dist_triangle o (segment h o x a) (segment h o y b)
  rw [segment_left h o x ⟨ha.1.le, ha.2⟩, segment_left h o y ⟨hb.1.le, hb.2⟩,
    dist_comm (segment h o y b) (segment h o x a)] at hdx
  rw [segment_left h o x ⟨ha.1.le, ha.2⟩, segment_left h o y ⟨hb.1.le, hb.2⟩] at hdy
  unfold radialPairing
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) ha.1) hb.1)).mpr
  have hs : (a * dist o x - b * dist o y) ^ 2 ≤
      dist (segment h o x a) (segment h o y b) ^ 2 := by
    have hp := mul_nonneg
      (show 0 ≤ dist (segment h o x a) (segment h o y b) -
        (a * dist o x - b * dist o y) by linarith)
      (show 0 ≤ dist (segment h o x a) (segment h o y b) +
        (a * dist o x - b * dist o y) by linarith)
    nlinarith
  nlinarith [hs]

/-- Comparison products increase when either point moves towards the base. -/
theorem radialPairing_antitone_left (h : CATZero X) (o x y : X)
    {a a' b : ℝ} (ha : 0 < a) (haa : a ≤ a') (ha' : a' ≤ 1)
    (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing h o x y a' b ≤ radialPairing h o x y a b := by
  have hap : 0 < a' := lt_of_lt_of_le ha haa
  have ht : a / a' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos ha hap).le, (div_le_one hap).mpr haa⟩
  have hc := segment_cn h o (segment h o x a') (segment h o y b) ht
  rw [segment_mul h o x ht ⟨hap.le, ha'⟩, div_mul_cancel₀ a hap.ne',
    dist_comm (segment h o y b) o, segment_left h o y ⟨hb.1.le, hb.2⟩,
    segment_left h o x ⟨hap.le, ha'⟩,
    dist_comm (segment h o y b) (segment h o x a),
    dist_comm (segment h o y b) (segment h o x a')] at hc
  unfold radialPairing
  apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hap) hb.1)
    (mul_pos (mul_pos (by norm_num) ha) hb.1)).mpr
  have hc' := mul_le_mul_of_nonneg_left hc hap.le
  field_simp at hc'
  nlinarith [mul_nonneg hb.1.le (sub_nonneg.mpr hc')]

theorem radialPairing_antitone_right (h : CATZero X) (o x y : X)
    {a b b' : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hb : 0 < b) (hbb : b ≤ b') (hb' : b' ≤ 1) :
    radialPairing h o x y a b' ≤ radialPairing h o x y a b := by
  rw [radialPairing_comm h o x y a b', radialPairing_comm h o x y a b]
  exact radialPairing_antitone_left h o y x hb hbb hb' ha

/-- Definition by bounded supremum, so no completeness of the ambient CAT(0)
space is required to form comparison products in its tangent cone. -/
def tangentPairing (h : CATZero X) (o x y : X) : ℝ :=
  sSup {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
    v = radialPairing h o x y a b}

theorem tangentPairing_set_nonempty (h : CATZero X) (o x y : X) :
    Set.Nonempty {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
      v = radialPairing h o x y a b} :=
  ⟨_, 1, by norm_num, 1, by norm_num, rfl⟩

theorem tangentPairing_set_bddAbove (h : CATZero X) (o x y : X) :
    BddAbove {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
      v = radialPairing h o x y a b} := by
  refine ⟨dist o x * dist o y, ?_⟩
  rintro v ⟨a, ha, b, hb, rfl⟩
  exact radialPairing_upper h o x y ha hb

theorem radialPairing_le_tangentPairing (h : CATZero X) (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing h o x y a b ≤ tangentPairing h o x y :=
  le_csSup (tangentPairing_set_bddAbove h o x y) ⟨a, ha, b, hb, rfl⟩

theorem tangentPairing_upper (h : CATZero X) (o x y : X) :
    tangentPairing h o x y ≤ dist o x * dist o y := by
  apply csSup_le (tangentPairing_set_nonempty h o x y)
  rintro v ⟨a, ha, b, hb, rfl⟩
  exact radialPairing_upper h o x y ha hb

theorem tangentPairing_comm (h : CATZero X) (o x y : X) :
    tangentPairing h o x y = tangentPairing h o y x := by
  unfold tangentPairing
  congr 1
  ext v
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩
  · exact ⟨b, hb, a, ha, radialPairing_comm h o x y a b⟩
  · exact ⟨b, hb, a, ha, radialPairing_comm h o y x a b⟩

theorem tangentPairing_self (h : CATZero X) (o x : X) :
    tangentPairing h o x x = dist o x ^ 2 := by
  apply le_antisymm
  · simpa only [pow_two] using tangentPairing_upper h o x x
  · have hl := radialPairing_le_tangentPairing h o x x (a := 1) (b := 1)
      (by norm_num) (by norm_num)
    simpa [radialPairing] using hl

open Filter Topology

theorem radialPairing_tendsto (h : CATZero X) (o x y : X)
    {ι : Type*} {F : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a F (𝓝 0)) (hb : Tendsto b F (𝓝 0))
    (hap : ∀ᶠ i in F, 0 < a i) (hbp : ∀ᶠ i in F, 0 < b i) :
    Tendsto (fun i => radialPairing h o x y (a i) (b i)) F
      (𝓝 (tangentPairing h o x y)) := by
  apply tendsto_order.mpr
  constructor
  · intro v hv
    obtain ⟨w, ⟨a', ha', b', hb', rfl⟩, hvw⟩ :=
      exists_lt_of_lt_csSup (tangentPairing_set_nonempty h o x y) hv
    filter_upwards [hap, hbp, ha.eventually (gt_mem_nhds ha'.1),
      hb.eventually (gt_mem_nhds hb'.1)] with i hai hbi hai' hbi'
    exact hvw.trans_le ((radialPairing_antitone_left h o x y hai hai'.le ha'.2 hb').trans
      (radialPairing_antitone_right h o x y ⟨hai, hai'.le.trans ha'.2⟩
        hbi hbi'.le hb'.2))
  · intro v hv
    filter_upwards [hap, hbp, ha.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hb.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hai hbi hai' hbi'
    exact (radialPairing_le_tangentPairing h o x y ⟨hai, hai'.le⟩ ⟨hbi, hbi'.le⟩).trans_lt hv

/-- Distance between formal nonnegative multiples of two radial directions. -/
def tangentDist (h : CATZero X) (o x y : X) (r s : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
    2 * r * s * tangentPairing h o x y)

theorem tangentDist_sq_nonneg (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * tangentPairing h o x y := by
  have hh := tangentPairing_upper h o x y
  nlinarith [mul_nonneg (mul_nonneg hr hs) (sub_nonneg.mpr hh),
    sq_nonneg (r * dist o x - s * dist o y)]

theorem tangentDist_sq (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tangentDist h o x y r s ^ 2 = r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * tangentPairing h o x y :=
  Real.sq_sqrt (tangentDist_sq_nonneg h o x y hr hs)

theorem tangentDist_comm (h : CATZero X) (o x y : X) (r s : ℝ) :
    tangentDist h o x y r s = tangentDist h o y x s r := by
  unfold tangentDist
  rw [tangentPairing_comm h o x y]
  congr 1
  ring

@[simp] theorem tangentDist_zero_left (h : CATZero X) (o x y : X) {s : ℝ}
    (hs : 0 ≤ s) : tangentDist h o x y 0 s = s * dist o y := by
  unfold tangentDist
  have he : (0 : ℝ) ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * 0 * s * tangentPairing h o x y = (s * dist o y) ^ 2 := by ring
  rw [he, Real.sqrt_sq (mul_nonneg hs dist_nonneg)]

@[simp] theorem tangentDist_zero_right (h : CATZero X) (o x y : X) {r : ℝ}
    (hr : 0 ≤ r) : tangentDist h o x y r 0 = r * dist o x := by
  rw [tangentDist_comm, tangentDist_zero_left h o y x hr]

theorem tangentDist_tendsto_pos (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun t : ℝ => dist (segment h o x (t * r)) (segment h o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist h o x y r s)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  have hts : Tendsto (fun t : ℝ => t * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const s
  have hp := radialPairing_tendsto h o x y htr hts
    (htp.mono fun _ hx => mul_pos hx hr) (htp.mono fun _ hx => mul_pos hx hs)
  have hl : Tendsto (fun t : ℝ => Real.sqrt
      (r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
        2 * r * s * radialPairing h o x y (t * r) (t * s))) (𝓝[>] 0)
      (𝓝 (tangentDist h o x y r s)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hp)).sqrt
  apply hl.congr'
  filter_upwards [htp] with t htp'
  unfold radialPairing
  have he : r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * (( (t * r) ^ 2 * dist o x ^ 2 + (t * s) ^ 2 * dist o y ^ 2 -
        dist (segment h o x (t * r)) (segment h o y (t * s)) ^ 2) /
          (2 * (t * r) * (t * s))) =
      (dist (segment h o x (t * r)) (segment h o y (t * s)) / t) ^ 2 := by
    field_simp
    ring
  rw [he, Real.sqrt_sq (div_nonneg dist_nonneg htp'.le)]

theorem tangentDist_tendsto_zero_left (h : CATZero X) (o x y : X) {s : ℝ}
    (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ => dist (segment h o x (t * 0)) (segment h o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist h o x y 0 s)) := by
  rw [tangentDist_zero_left h o x y hs]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hts : Tendsto (fun t : ℝ => t * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const s
  apply tendsto_const_nhds.congr'
  filter_upwards [htp, hts.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t htp' hts'
  rw [mul_zero, (segment_spec h o x).1,
    segment_left h o y ⟨mul_nonneg htp'.le hs, hts'⟩]
  field_simp

theorem tangentDist_tendsto (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ => dist (segment h o x (t * r)) (segment h o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist h o x y r s)) := by
  rcases eq_or_lt_of_le hr with he | hr
  · subst r
    exact tangentDist_tendsto_zero_left h o x y hs
  rcases eq_or_lt_of_le hs with he | hs
  · subst s
    simpa only [dist_comm, tangentDist_comm h o x y r 0] using
      tangentDist_tendsto_zero_left h o y x hr.le
  exact tangentDist_tendsto_pos h o x y hr hs

theorem tangentDist_triangle (h : CATZero X) (o x y z : X) {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tangentDist h o x z r t ≤ tangentDist h o x y r s + tangentDist h o y z s t := by
  apply le_of_tendsto_of_tendsto (tangentDist_tendsto h o x z hr ht)
    ((tangentDist_tendsto h o x y hr hs).add (tangentDist_tendsto h o y z hs ht))
  filter_upwards [show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from eventually_mem_nhdsWithin]
    with a ha
  simpa only [add_div] using div_le_div_of_nonneg_right
    (dist_triangle (segment h o x (a * r)) (segment h o y (a * s))
      (segment h o z (a * t))) ha.le

theorem tangentDist_same (h : CATZero X) (o x : X) (r s : ℝ) :
    tangentDist h o x x r s = |r - s| * dist o x := by
  unfold tangentDist
  rw [tangentPairing_self]
  have he : r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o x ^ 2 -
      2 * r * s * dist o x ^ 2 = ((r - s) * dist o x) ^ 2 := by ring
  rw [he, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg dist_nonneg]

theorem tangentDist_quadrilateral (h : CATZero X) (o a b c d : X)
    {r s t u : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    tangentDist h o a c r t ^ 2 + tangentDist h o b d s u ^ 2 ≤
      tangentDist h o a b r s ^ 2 + tangentDist h o b c s t ^ 2 +
        tangentDist h o c d t u ^ 2 + tangentDist h o d a u r ^ 2 := by
  apply le_of_tendsto_of_tendsto
    (((tangentDist_tendsto h o a c hr ht).pow 2).add
      ((tangentDist_tendsto h o b d hs hu).pow 2))
    (((((tangentDist_tendsto h o a b hr hs).pow 2).add
      ((tangentDist_tendsto h o b c hs ht).pow 2)).add
      ((tangentDist_tendsto h o c d ht hu).pow 2)).add
      ((tangentDist_tendsto h o d a hu hr).pow 2))
  filter_upwards [show ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k from eventually_mem_nhdsWithin]
    with k hk
  have hq := quadrilateral h (segment h o a (k * r)) (segment h o b (k * s))
    (segment h o c (k * t)) (segment h o d (k * u))
  have hq' : dist (segment h o a (k * r)) (segment h o c (k * t)) ^ 2 +
      dist (segment h o b (k * s)) (segment h o d (k * u)) ^ 2 ≤
      dist (segment h o a (k * r)) (segment h o b (k * s)) ^ 2 +
      dist (segment h o b (k * s)) (segment h o c (k * t)) ^ 2 +
      dist (segment h o c (k * t)) (segment h o d (k * u)) ^ 2 +
      dist (segment h o d (k * u)) (segment h o a (k * r)) ^ 2 := by
    nlinarith [sq_nonneg (dist
      (mid h (segment h o a (k * r)) (segment h o c (k * t)))
      (mid h (segment h o b (k * s)) (segment h o d (k * u))))]
  simpa only [div_pow, add_div] using div_le_div_of_nonneg_right hq' (sq_nonneg k)

theorem tangentDist_radial_left (h : CATZero X) (o x y : X) {a r s : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tangentDist h o (segment h o x a) y r s = tangentDist h o x y (r * a) s := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  have he : (fun t : ℝ =>
      dist (segment h o (segment h o x a) (t * r)) (segment h o y (t * s)) / t)
      =ᶠ[𝓝[>] 0] (fun t : ℝ =>
      dist (segment h o x (t * (r * a))) (segment h o y (t * s)) / t) := by
    filter_upwards [htp, htr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht' htr'
    rw [segment_mul h o x ⟨mul_nonneg ht'.le hr, htr'⟩ ha, mul_assoc]
  exact tendsto_nhds_unique ((tangentDist_tendsto h o (segment h o x a) y hr hs).congr' he)
    (tangentDist_tendsto h o x y (mul_nonneg hr ha.1) hs)

/-- Metric form of the log comparison, for any common radial factor. -/
theorem tangentDist_le (h : CATZero X) (o x y : X) {r : ℝ} (hr : 0 ≤ r) :
    tangentDist h o x y r r ≤ r * dist x y := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  apply le_of_tendsto_of_tendsto (tangentDist_tendsto h o x y hr hr) tendsto_const_nhds
  filter_upwards [htp, htr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht' htr'
  apply (div_le_iff₀ ht').mpr
  calc
    dist (segment h o x (t * r)) (segment h o y (t * r)) ≤ (t * r) * dist x y :=
      radial_contraction h o x y ⟨mul_nonneg ht'.le hr, htr'⟩
    _ = (r * dist x y) * t := by ring

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology UniformSpace
open scoped NNReal
variable {X : Type*} [MetricSpace X]

/-- Represented directions with an arbitrary nonnegative radial length factor.
Zero-distance representatives are identified by the Hausdorff completion. -/
structure TangentRay (h : CATZero X) (o : X) where
  weight : ℝ≥0
  point : X

namespace TangentRay
variable (h : CATZero X) (o : X)

instance instPseudoMetricSpace : PseudoMetricSpace (TangentRay h o) where
  dist p q := CATZero.tangentDist h o p.point q.point p.weight q.weight
  dist_self p := by rw [CATZero.tangentDist_same]; simp
  dist_comm p q := CATZero.tangentDist_comm h o p.point q.point p.weight q.weight
  dist_triangle p q r := CATZero.tangentDist_triangle h o p.point q.point r.point
    p.weight.coe_nonneg q.weight.coe_nonneg r.weight.coe_nonneg

def vertex : TangentRay h o := ⟨0, o⟩
def log (x : X) : TangentRay h o := ⟨1, x⟩
def scale (r : ℝ≥0) (p : TangentRay h o) : TangentRay h o := ⟨r * p.weight, p.point⟩

theorem dist_def (p q : TangentRay h o) :
    dist p q = CATZero.tangentDist h o p.point q.point p.weight q.weight := rfl

theorem dist_sq (p q : TangentRay h o) :
    dist p q ^ 2 = (p.weight : ℝ) ^ 2 * dist o p.point ^ 2 +
      (q.weight : ℝ) ^ 2 * dist o q.point ^ 2 -
        2 * (p.weight : ℝ) * (q.weight : ℝ) * CATZero.tangentPairing h o p.point q.point :=
  CATZero.tangentDist_sq h o p.point q.point p.weight.coe_nonneg q.weight.coe_nonneg

theorem dist_vertex (p : TangentRay h o) :
    dist (vertex h o) p = (p.weight : ℝ) * dist o p.point :=
  CATZero.tangentDist_zero_left h o o p.point p.weight.coe_nonneg

theorem radial_metric (r s : ℝ≥0) (p q : TangentRay h o) :
    dist (scale h o r p) (scale h o s q) ^ 2 =
      ((r : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex h o) p ^ 2 +
      ((s : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex h o) q ^ 2 +
      (r : ℝ) * (s : ℝ) * dist p q ^ 2 := by
  rw [dist_sq, dist_vertex, dist_vertex, dist_sq]
  dsimp only [scale, NNReal.coe_mul]
  ring

theorem dist_scale (r : ℝ≥0) (p q : TangentRay h o) :
    dist (scale h o r p) (scale h o r q) = (r : ℝ) * dist p q := by
  have he := radial_metric h o r r p q
  have hn := dist_nonneg (x := scale h o r p) (y := scale h o r q)
  have hn' := mul_nonneg r.coe_nonneg (dist_nonneg (x := p) (y := q))
  nlinarith

theorem scale_lipschitz (r : ℝ≥0) : LipschitzWith r (scale h o r) :=
  LipschitzWith.of_dist_le_mul fun p q => (dist_scale h o r p q).le

theorem quadrilateral (a b c d : TangentRay h o) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  CATZero.tangentDist_quadrilateral h o a.point b.point c.point d.point
    a.weight.coe_nonneg b.weight.coe_nonneg c.weight.coe_nonneg d.weight.coe_nonneg

end TangentRay

/-- The completed cone of represented directions, built from radial CAT(0)
comparison limits rather than postulated to exist. -/
abbrev TangentCone (h : CATZero X) (o : X) := Completion (TangentRay h o)


end HyperbolicObstruction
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
-- module Solutions.OAIQ683EF.HyperbolicGroups_TangentCone
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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
namespace HyperbolicObstruction
open Filter Topology UniformSpace
open scoped NNReal
variable {X : Type*} [MetricSpace X]

namespace TangentCone
variable (h : CATZero X) (o : X)

def vertex : TangentCone h o := (TangentRay.vertex h o : TangentRay h o)
def log (x : X) : TangentCone h o := (TangentRay.log h o x : TangentRay h o)
def scaleN (r : ℝ≥0) : TangentCone h o → TangentCone h o :=
  Completion.map (TangentRay.scale h o r)

theorem scaleN_coe (r : ℝ≥0) (p : TangentRay h o) :
    scaleN h o r p = (TangentRay.scale h o r p : TangentRay h o) :=
  Completion.map_coe (TangentRay.scale_lipschitz h o r).uniformContinuous p

@[fun_prop] theorem continuous_scaleN (r : ℝ≥0) : Continuous (scaleN h o r) := Completion.continuous_map

theorem scaleN_zero (x : TangentCone h o) : scaleN h o 0 x = vertex h o := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_scaleN h o 0) continuous_const
  | ih p =>
    rw [scaleN_coe]
    apply dist_eq_zero.mp
    rw [vertex, Completion.dist_eq, dist_comm, TangentRay.dist_vertex]
    simp [TangentRay.scale]

theorem scaleN_one (x : TangentCone h o) : scaleN h o 1 x = x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_scaleN h o 1) continuous_id
  | ih p =>
    rw [scaleN_coe]
    congr 1
    cases p
    simp [TangentRay.scale]

theorem radial_metric (r s : ℝ≥0) (x y : TangentCone h o) :
    dist (scaleN h o r x) (scaleN h o s y) ^ 2 =
      ((r : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex h o) x ^ 2 +
      ((s : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex h o) y ^ 2 +
      (r : ℝ) * (s : ℝ) * dist x y ^ 2 := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    apply isClosed_eq <;> fun_prop
  | ih p q =>
    rw [scaleN_coe, scaleN_coe]
    simpa only [vertex, Completion.dist_eq] using TangentRay.radial_metric h o r s p q

/-- The required radial metric law, with no asserted CAT(0) axiom.
The CAT(0) property is a separate construction below. -/
def coneData : ConeData (TangentCone h o) where
  vertex := vertex h o
  scale r := scaleN h o r.toNNReal
  scale_zero := by simpa only [Real.toNNReal_zero] using scaleN_zero h o
  scale_one := by simpa only [Real.toNNReal_one] using scaleN_one h o
  radial_metric r s hr hs := by
    simpa only [Real.toNNReal_of_nonneg hr, Real.toNNReal_of_nonneg hs, NNReal.coe_mk]
      using radial_metric h o r.toNNReal s.toNNReal

end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology UniformSpace
open scoped NNReal

/-- Quadrilateral comparison and approximate midpoints give a convergent
midpoint sequence in a complete metric space. -/
theorem midpoint_limit {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (quad : ∀ a b c d : Y, dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2)
    (x y : Y) (u : ℕ → Y) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 (dist x y)))
    (hu : ∀ᶠ n in atTop, dist x (u n) ≤ b n / 2 ∧ dist y (u n) ≤ b n / 2) :
    ∃ m, Tendsto u atTop (𝓝 m) ∧ dist x m = dist x y / 2 ∧
      dist y m = dist x y / 2 := by
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hev : ∀ᶠ n in atTop, b n ^ 2 < dist x y ^ 2 + ε ^ 2 :=
      (hb.pow 2).eventually (gt_mem_nhds (by nlinarith [sq_pos_of_pos hε]))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.and hev)
    refine ⟨N, ?_⟩
    intro i hi j hj
    obtain ⟨⟨hix, hiy⟩, hbi⟩ := hN i hi
    obtain ⟨⟨hjx, hjy⟩, hbj⟩ := hN j hj
    have hq := quad x (u i) y (u j)
    rw [dist_comm (u i) y, dist_comm (u j) x] at hq
    have hix' := sq_le_sq₀ (dist_nonneg (x := x) (y := u i))
      (le_trans dist_nonneg hix) |>.mpr hix
    have hiy' := sq_le_sq₀ (dist_nonneg (x := y) (y := u i))
      (le_trans dist_nonneg hiy) |>.mpr hiy
    have hjx' := sq_le_sq₀ (dist_nonneg (x := x) (y := u j))
      (le_trans dist_nonneg hjx) |>.mpr hjx
    have hjy' := sq_le_sq₀ (dist_nonneg (x := y) (y := u j))
      (le_trans dist_nonneg hjy) |>.mpr hjy
    nlinarith [dist_nonneg (x := u i) (y := u j)]
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete hc
  have hx : dist x m ≤ dist x y / 2 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hm) (hb.div_const 2)
      (hu.mono fun _ hh => hh.1)
  have hy : dist y m ≤ dist x y / 2 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hm) (hb.div_const 2)
      (hu.mono fun _ hh => hh.2)
  have ht := dist_triangle x m y
  rw [dist_comm m y] at ht
  exact ⟨m, hm, by linarith, by linarith⟩

namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

def atScale (k : ℝ) (p : TangentRay h o) : X :=
  CATZero.segment h o p.point (k * (p.weight : ℝ))

def rescale (k : ℝ) (x : X) : TangentCone h o :=
  (⟨Real.toNNReal k⁻¹, x⟩ : TangentRay h o)

theorem rescale_atScale {k : ℝ} (hk : 0 < k) (p : TangentRay h o)
    (hp : k * (p.weight : ℝ) ≤ 1) : rescale h o k (atScale h o k p) = p := by
  apply dist_eq_zero.mp
  rw [rescale, Completion.dist_eq, TangentRay.dist_def]
  dsimp only [atScale]
  rw [Real.coe_toNNReal _ (le_of_lt (inv_pos.mpr hk)),
    CATZero.tangentDist_radial_left h o p.point p.point
      ⟨mul_nonneg hk.le p.weight.coe_nonneg, hp⟩ (inv_nonneg.mpr hk.le)
      p.weight.coe_nonneg]
  rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul, CATZero.tangentDist_same]
  simp

theorem dist_rescale_le {k : ℝ} (hk : 0 < k) (x y : X) :
    dist (rescale h o k x) (rescale h o k y) ≤ dist x y / k := by
  rw [rescale, rescale, Completion.dist_eq, TangentRay.dist_def]
  dsimp only
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hk.le)]
  simpa only [div_eq_mul_inv, mul_comm] using
    CATZero.tangentDist_le h o x y (inv_nonneg.mpr hk.le)

def shrink (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem shrink_pos (n : ℕ) : 0 < shrink n := by
  unfold shrink
  positivity

theorem shrink_tendsto : Tendsto shrink atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Filter.Eventually.of_forall shrink_pos⟩

theorem shrink_weight (p : TangentRay h o) :
    ∀ᶠ n in atTop, shrink n * (p.weight : ℝ) ≤ 1 := by
  have ht : Tendsto (fun n => shrink n * (p.weight : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_nhds_of_tendsto_nhdsWithin shrink_tendsto).mul_const
      (p.weight : ℝ)
  exact ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))

def approxMid (p q : TangentRay h o) (n : ℕ) : TangentCone h o :=
  rescale h o (shrink n) (CATZero.mid h (atScale h o (shrink n) p)
    (atScale h o (shrink n) q))

def approxDist (p q : TangentRay h o) (n : ℕ) : ℝ :=
  dist (atScale h o (shrink n) p) (atScale h o (shrink n) q) / shrink n

theorem approxDist_tendsto (p q : TangentRay h o) :
    Tendsto (approxDist h o p q) atTop (𝓝 (dist p q)) :=
  (CATZero.tangentDist_tendsto h o p.point q.point
    p.weight.coe_nonneg q.weight.coe_nonneg).comp shrink_tendsto

theorem approxMid_bound (p q : TangentRay h o) :
    ∀ᶠ n in atTop, dist (p : TangentCone h o) (approxMid h o p q n) ≤
        approxDist h o p q n / 2 ∧
      dist (q : TangentCone h o) (approxMid h o p q n) ≤ approxDist h o p q n / 2 := by
  filter_upwards [shrink_weight h o p, shrink_weight h o q] with n hp hq
  constructor
  · rw [← rescale_atScale h o (shrink_pos n) p hp]
    have hh := dist_rescale_le h o (shrink_pos n) (atScale h o (shrink n) p)
      (CATZero.mid h (atScale h o (shrink n) p) (atScale h o (shrink n) q))
    rw [CATZero.dist_left_mid] at hh
    exact hh.trans_eq (by unfold approxDist; ring)
  · rw [← rescale_atScale h o (shrink_pos n) q hq]
    have hh := dist_rescale_le h o (shrink_pos n) (atScale h o (shrink n) q)
      (CATZero.mid h (atScale h o (shrink n) p) (atScale h o (shrink n) q))
    rw [dist_comm (atScale h o (shrink n) q), CATZero.dist_mid_right] at hh
    exact hh.trans_eq (by unfold approxDist; ring)

theorem quadrilateral (a b c d : TangentCone h o) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  induction a using Completion.induction_on with
  | hp => apply isClosed_le <;> fun_prop
  | ih a =>
    induction b, c, d using Completion.induction_on₃ with
    | hp => apply isClosed_le <;> fun_prop
    | ih b c d =>
      simpa only [Completion.dist_eq] using TangentRay.quadrilateral h o a b c d

theorem represented_midpoint_limit (p q : TangentRay h o) :
    ∃ m : TangentCone h o, Tendsto (approxMid h o p q) atTop (𝓝 m) ∧
      dist (p : TangentCone h o) m = dist p q / 2 ∧
      dist (q : TangentCone h o) m = dist p q / 2 := by
  simpa only [Completion.dist_eq] using midpoint_limit (quadrilateral h o)
    (p : TangentCone h o) (q : TangentCone h o) (approxMid h o p q) (approxDist h o p q)
    (by simpa only [Completion.dist_eq] using approxDist_tendsto h o p q)
    (approxMid_bound h o p q)


theorem approxMid_cn (p q z : TangentRay h o) :
    ∀ᶠ n in atTop, dist (z : TangentCone h o) (approxMid h o p q n) ^ 2 ≤
      (approxDist h o z p n ^ 2 + approxDist h o z q n ^ 2) / 2 -
        approxDist h o p q n ^ 2 / 4 := by
  filter_upwards [shrink_weight h o z] with n hz
  rw [← rescale_atScale h o (shrink_pos n) z hz]
  apply (sq_le_sq₀ dist_nonneg (div_nonneg dist_nonneg (shrink_pos n).le) |>.mpr
    (dist_rescale_le h o (shrink_pos n) (atScale h o (shrink n) z)
      (CATZero.mid h (atScale h o (shrink n) p) (atScale h o (shrink n) q)))).trans
  have hc := div_le_div_of_nonneg_right
    (CATZero.mid_cn h (atScale h o (shrink n) p) (atScale h o (shrink n) q)
      (atScale h o (shrink n) z)) (sq_nonneg (shrink n))
  convert hc using 1
  · simp only [div_pow]
  · simp only [approxDist, div_pow]
    ring

theorem exists_represented_mid (p q : TangentRay h o) :
    ∃ m : TangentCone h o,
      dist (p : TangentCone h o) m = dist p q / 2 ∧
      dist (q : TangentCone h o) m = dist p q / 2 ∧
      ∀ z : TangentCone h o, dist z m ^ 2 ≤
        (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4 := by
  obtain ⟨m, hm, hmp, hmq⟩ := represented_midpoint_limit h o p q
  refine ⟨m, hmp, hmq, ?_⟩
  intro z
  induction z using Completion.induction_on with
  | hp => apply isClosed_le <;> fun_prop
  | ih z =>
    have ht := (((approxDist_tendsto h o z p).pow 2).add
      ((approxDist_tendsto h o z q).pow 2)).div_const 2
    have ht' := ((approxDist_tendsto h o p q).pow 2).div_const 4
    have hl := le_of_tendsto_of_tendsto ((tendsto_const_nhds.dist hm).pow 2)
      (ht.sub ht') (approxMid_cn h o p q z)
    simpa only [Completion.dist_eq] using hl

def representedMid (p q : TangentRay h o) : TangentCone h o :=
  (exists_represented_mid h o p q).choose

def coneMid : TangentCone h o → TangentCone h o → TangentCone h o :=
  Completion.extension₂ (representedMid h o)

@[fun_prop] theorem continuous_coneMid :
    Continuous (fun p : TangentCone h o × TangentCone h o => coneMid h o p.1 p.2) :=
  (Completion.uniformContinuous_extension₂ (representedMid h o)).uniformContinuous.continuous

end TangentCone
end HyperbolicObstruction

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
-- module Solutions.OAIQ683EF.HyperbolicGroups_MetricHexagon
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
namespace HyperbolicObstruction
namespace IncidenceTemplate
open scoped BigOperators

/-- Points A,B,C,D followed by the three remaining nonzero vectors. -/
def vector : Fin 7 → Fin 3 → ZMod 2 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1], ![1,1,0], ![1,0,1], ![0,1,1]]

/-- Lines are the kernels of the seven nonzero linear functionals. -/
def Incident (i l : Fin 7) : Prop := ∑ j, vector i j * vector l j = 0

instance instDecidableIncident (i l : Fin 7) : Decidable (Incident i l) := inferInstanceAs (Decidable (_ = _))

/-- X representatives occupy 0,...,6 and the four Y representatives 7,...,10. -/
def pointOfRepresentative (r : Fin 11) : Fin 7 :=
  if h : r.val < 7 then ⟨r.val, h⟩ else ⟨r.val - 7, by omega⟩

end IncidenceTemplate
namespace CoreGeometry
open IncidenceTemplate
abbrev Vertex := Fin 11 ⊕ Fin 7
instance instDecidableEqVertex : DecidableEq Vertex := instDecidableEqSum

end CoreGeometry
end HyperbolicObstruction


noncomputable section

noncomputable section


noncomputable section
open scoped BigOperators ENNReal
namespace HyperbolicObstruction
namespace MetricScale
universe u

variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]

lemma dist_eq (x y : Space r hr X) : dist x y = r * dist x.val y.val := rfl

variable (h : CATZero X)
include h

theorem catZero : CATZero (Space r hr X) := by
  intro x y
  refine ⟨fun t => ⟨CATZero.segment h x.val y.val t⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply Space.ext
    exact (CATZero.segment_spec h _ _).1
  · apply Space.ext
    exact (CATZero.segment_spec h _ _).2.1
  · intro s hs t ht
    change r * dist (CATZero.segment h x.val y.val s) (CATZero.segment h x.val y.val t) =
      |s - t| * (r * dist x.val y.val)
    rw [CATZero.segment_dist h _ _ hs ht]
    ring
  · intro z t ht
    have hi := mul_le_mul_of_nonneg_left (CATZero.segment_cn h x.val y.val z.val ht)
      (sq_nonneg r)
    simp only [dist_eq]
    nlinarith only [hi]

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
-- module Solutions.OAIQ683EF.HyperbolicGroups_Template
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace IncidenceTemplate
open scoped BigOperators
/-- All incidences except Y_D--CD. Both sides have fixed named positions. -/
abbrev Edge := {p : Fin 11 × Fin 7 // Incident (pointOfRepresentative p.1) p.2 ∧ p ≠ (10,4)}

def isLoose (e : Edge) : Prop := e.val = (3,4)

instance instDecidableIsLoose (e : Edge) : Decidable (isLoose e) := inferInstanceAs (Decidable (_ = _))

def fan (i : Fin 7) : Finset Edge :=
  Finset.univ.filter (fun e => pointOfRepresentative e.val.1 = i ∧ ¬isLoose e)

def code (e : Edge) : ℕ := 7 * e.val.1.val + e.val.2.val

/-- One canonical orientation of each unoriented nonbacktracking two-edge path. -/
abbrev TwoPath := {p : Edge × Edge // code p.1 < code p.2 ∧
  (p.1.val.1 = p.2.val.1 ∨ p.1.val.2 = p.2.val.2)}

abbrev Field := Edge ⊕ (TwoPath × Fin 2)

instance instFieldDecidableEq : DecidableEq Field := instDecidableEqSum


/-- The four coordinates of a square row: two core fields and two private ones. -/
def squareSupport (τ : TwoPath) : Finset Field :=
  {Sum.inl τ.val.1, Sum.inl τ.val.2, Sum.inr (τ, 0), Sum.inr (τ, 1)}

end IncidenceTemplate
end HyperbolicObstruction
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_CoreFan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry
open IncidenceTemplate

/-- The actual vertices of the seven fan templates. The punctured D fan has
only its two non-CD ports. All representatives of its point are retained. -/
def IsFanVertex (i : Fin 7) : Vertex → Prop
  | .inl r => pointOfRepresentative r = i
  | .inr l => Incident i l ∧ (i,l) ≠ (3,4)

instance instDecidableIsFanVertex (i : Fin 7) (v : Vertex) : Decidable (IsFanVertex i v) := by
  cases v <;> unfold IsFanVertex <;> infer_instance

abbrev FanVertex (i : Fin 7) := {v : Vertex // IsFanVertex i v}

lemma edge_fan_vertices (e : Edge) (i : Fin 7) (h : e ∈ fan i) :
    IsFanVertex i (.inl e.val.1) ∧ IsFanVertex i (.inr e.val.2) := by
  have certificate : ∀ (e : Edge) (i : Fin 7), e ∈ fan i →
      IsFanVertex i (.inl e.val.1) ∧ IsFanVertex i (.inr e.val.2) := by decide
  exact certificate e i h

end CoreGeometry
end HyperbolicObstruction
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PermSwitch
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]

/-- Cutting a cyclic vertex-link immediately before two distinct corners
splits it into exactly the displayed two cyclic lists. Singleton cycles are
retained: they are genuine vertex instances, even though their permutation
is the identity. -/
theorem split_list (a b : D) (l m : List D)
    (h : (a :: l ++ b :: m).Nodup) :
    swap a b * (a :: l ++ b :: m).formPerm =
      (a :: l).formPerm * (b :: m).formPerm := by
  induction l generalizing a with
  | nil => simp [List.formPerm_cons_cons,← mul_assoc]
  | cons x l ih =>
    have hab : a ≠ b := by
      intro he; exact (List.nodup_cons.mp h).1 (by simp [he])
    have hxb : x ≠ b := by
      have hx := (List.nodup_cons.mp (List.nodup_cons.mp h).2).1
      intro he; exact hx (by simp [he])
    have hs : swap a b * swap a x = swap a x * swap x b := by
      ext z
      simp [swap_apply_def]
      split_ifs <;> subst_vars <;> simp_all
    change swap a b * (a :: x :: (l ++ b :: m)).formPerm = _
    have hi := ih x (List.nodup_cons.mp h).2
    simp only [List.cons_append] at hi
    rw [List.formPerm_cons_cons, ← mul_assoc, hs, mul_assoc, hi,
      ← mul_assoc, ← List.formPerm_cons_cons]

section Finite
variable [Fintype D]

/-- Number of darts minus number of vertex cycles, including singleton cycles.
The integer form avoids artificial truncated-subtraction side conditions. -/
def defect (p : Perm D) : ℤ := p.support.card - p.cycleType.card

def cycles (p : Perm D) : ℤ := Fintype.card D - defect p

lemma defect_disjoint {p q : Perm D} (h : p.Disjoint q) :
    defect (p * q) = defect p + defect q := by
  simp only [defect,h.card_support_mul,h.cycleType_mul,Multiset.card_add,Nat.cast_add]
  ring

lemma defect_list (a : D) (l : List D) (h : (a :: l).Nodup) :
    defect (a :: l).formPerm = l.length := by
  cases l with
  | nil => simp [defect]
  | cons b l =>
    have hl : 2 ≤ (a :: b :: l).length := by simp
    have hc := List.isCycle_formPerm h hl
    have hs := List.support_formPerm_of_nodup (a :: b :: l) h (by
      intro x he; have := congrArg List.length he; simp at this)
    rw [defect,hc.cycleType,hs,List.toFinset_card_of_nodup h]
    simp

omit [Fintype D] in
lemma disjoint_lists (l m : List D) (h : l.Disjoint m) :
    l.formPerm.Disjoint m.formPerm := by
  apply disjoint_iff_eq_or_eq.mpr
  intro x
  by_cases hx : x ∈ l
  · right
    exact List.formPerm_apply_of_notMem (fun hm => h hx hm)
  · exact Or.inl (List.formPerm_apply_of_notMem hx)

lemma defect_split_list (a b : D) (l m : List D)
    (h : (a :: l ++ b :: m).Nodup) :
    defect (swap a b * (a :: l ++ b :: m).formPerm) + 1 =
      defect (a :: l ++ b :: m).formPerm := by
  have hs : ((a::l) ++ (b::m)).Nodup := h
  have hd : (a::l).Disjoint (b::m) := by
    intro x hx hm
    exact (List.nodup_append.mp hs).2.2 x hx x hm rfl
  rw [split_list a b l m h,defect_disjoint (disjoint_lists _ _ hd),
    defect_list a l hs.of_append_left,defect_list b m hs.of_append_right]
  have ho := defect_list a (l ++ b :: m) (by simpa only [List.cons_append] using h)
  simp only [List.cons_append] at ⊢
  rw [ho]
  simp only [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one]
  ring

lemma remainder_disjoint (p : Perm D) (a : D) :
    (p.cycleOf a).Disjoint ((p.cycleOf a)⁻¹ * p) := by
  apply disjoint_iff_eq_or_eq.mpr
  intro x
  by_cases hx : p.SameCycle a x
  · right
    have he : p.cycleOf a x = p x := by simp [cycleOf_apply,hx]
    change (p.cycleOf a).symm (p x) = x
    rw [← he]
    exact (p.cycleOf a).symm_apply_apply x
  · left
    simp [cycleOf_apply,hx]

/-- A transposition between two corners of one vertex splits that vertex.
This includes the extremal cut creating one or two valence-one vertices. -/
theorem cycles_split (p : Perm D) {a b : D} (hab : a ≠ b)
    (hsame : p.SameCycle a b) : cycles (swap a b * p) = cycles p + 1 := by
  have ha : a ∈ p.support := by
    apply mem_support.mpr
    intro h
    exact hab (hsame.eq_of_left h)
  have hb : b ∈ p.toList a := mem_toList_iff.mpr ⟨hsame,ha⟩
  obtain ⟨l,hl⟩ : ∃ l, p.toList a = a :: l := by
    have hn := p.length_toList_pos_of_mem_support a ha
    cases ht : p.toList a with
    | nil => simp [ht] at hn
    | cons x l =>
      have hx := p.toList_getElem_zero a ha
      simp only [ht,List.getElem_cons_zero] at hx
      exact ⟨l,by simp only [hx]⟩
  have hbl : b ∈ l := by simpa only [hl,List.mem_cons,hab.symm,false_or] using hb
  obtain ⟨l₁,l₂,he⟩ := List.mem_iff_append.mp hbl
  subst l
  have hc : p.cycleOf a = (a :: l₁ ++ b :: l₂).formPerm := by
    rw [← p.formPerm_toList a,hl]
    rfl
  have hn : (a :: l₁ ++ b :: l₂).Nodup := by
    have := p.nodup_toList a
    simpa only [hl,List.cons_append] using this
  have hd := remainder_disjoint p a
  have hh : (swap a b).Disjoint ((p.cycleOf a)⁻¹ * p) := by
    apply disjoint_iff_eq_or_eq.mpr
    intro x
    by_cases hx : x = a ∨ x = b
    · right
      have hxm : x ∈ (p.cycleOf a).support := by
        rcases hx with rfl | rfl
        · exact mem_support_cycleOf_iff.mpr ⟨SameCycle.rfl,ha⟩
        · exact mem_support_cycleOf_iff.mpr ⟨hsame,ha⟩
      exact (disjoint_iff_eq_or_eq.mp hd x).resolve_left (mem_support.mp hxm)
    · left
      exact swap_apply_of_ne_of_ne (by tauto) (by tauto)
  have hnew := hh.mul_left hd
  have hfac : p.cycleOf a * ((p.cycleOf a)⁻¹ * p) = p := by group
  have heq : swap a b * p = (swap a b * p.cycleOf a) * ((p.cycleOf a)⁻¹ * p) := by
    rw [mul_assoc,hfac]
  have ho := defect_disjoint hd
  have hs := defect_split_list a b l₁ l₂ hn
  rw [← hc] at hs
  rw [hfac] at ho
  unfold cycles
  rw [heq,defect_disjoint hnew]
  omega

/-- A cut between two different vertex cycles joins them. The finite
intersection argument handles fixed points without excluding empty links. -/
lemma sameCycle_after_swap (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : (swap a b * p).SameCycle a b := by
  by_contra hn
  let q := swap a b * p
  have hab : a ≠ b := fun he => h (he.sameCycle p)
  have hp : ∀ x, p.SameCycle a x ∧ q.SameCycle a x →
      p x ≠ a ∧ p x ≠ b ∧ q x = p x := by
    intro x hx
    have hb : p x ≠ b := fun he => h (he ▸ hx.1.apply_right)
    have ha : p x ≠ a := by
      intro he
      have hh := hx.2.apply_right
      have heq : q x = b := by simp [q,mul_apply,he]
      rw [heq] at hh
      exact hn hh
    exact ⟨ha,hb,by simp [q,mul_apply,swap_apply_of_ne_of_ne ha hb]⟩
  let U := {x : D // p.SameCycle a x ∧ q.SameCycle a x}
  let f : U → U := fun x => ⟨p x.val, x.property.1.apply_right,
    by rw [← (hp x.val x.property).2.2]; exact x.property.2.apply_right⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact p.injective (congrArg Subtype.val he)
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hf
  obtain ⟨x,hx⟩ := hsurj ⟨a,SameCycle.rfl,SameCycle.rfl⟩
  exact (hp x.val x.property).1 (congrArg Subtype.val hx)

theorem cycles_merge (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : cycles (swap a b * p) + 1 = cycles p := by
  have hab : a ≠ b := fun he => h (he.sameCycle p)
  have hs := cycles_split (swap a b * p) hab (sameCycle_after_swap p h)
  simpa only [← mul_assoc,swap_mul_self,one_mul] using hs.symm

/-- Right multiplication cuts the outgoing ends instead of the incoming ends. -/
theorem cycles_split_right (p : Perm D) {a b : D} (hab : a ≠ b)
    (h : p.SameCycle a b) : cycles (p * swap a b) = cycles p + 1 := by
  rw [mul_swap_eq_swap_mul]
  exact cycles_split p (p.injective.ne hab) (h.apply_left.apply_right)

theorem cycles_merge_right (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : cycles (p * swap a b) + 1 = cycles p := by
  rw [mul_swap_eq_swap_mul]
  apply cycles_merge
  simpa only [sameCycle_apply_left,sameCycle_apply_right] using h

lemma cycles_eq_fixed_add (p : Perm D) :
    cycles p = Fintype.card (Function.fixedPoints p) + p.cycleType.card := by
  have hs : p.support.card ≤ Fintype.card D := p.support.card_le_univ
  rw [Equiv.Perm.card_fixedPoints,p.sum_cycleType]
  simp only [cycles,defect,Nat.cast_sub hs]
  ring

end Finite
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_CycleCount
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] [Fintype D]

abbrev VertexClasses (p : Perm D) := Quotient (SameCycle.setoid p)
abbrev Classifier (p : Perm D) := Function.fixedPoints p ⊕ p.cycleFactorsFinset

def classify (p : Perm D) (d : D) : Classifier p :=
  if h : p d = d then .inl ⟨d,h⟩ else
    .inr ⟨p.cycleOf d,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

lemma classify_eq_iff (p : Perm D) (a b : D) :
    classify p a = classify p b ↔ p.SameCycle a b := by
  by_cases ha : p a = a
  · constructor
    · intro he
      by_cases hb : p b = b
      · simp only [classify,dite_eq_left ha,dite_eq_left hb,Sum.inl.injEq] at he
        exact (congrArg Subtype.val he).sameCycle p
      · simp only [classify,dite_eq_left ha,dite_eq_right hb,Sum.inl_ne_inr] at he
    · intro he
      have hab := he.eq_of_left ha
      rw [hab]
  · constructor
    · intro he
      by_cases hb : p b = b
      · simp only [classify,dite_eq_right ha,dite_eq_left hb,Sum.inr_ne_inl] at he
      · simp only [classify,dite_eq_right ha,dite_eq_right hb,Sum.inr.injEq,Subtype.mk.injEq] at he
        exact (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr ha) (mem_support.mpr hb)).mpr he
    · intro he
      have hb : p b ≠ b := fun hb => ha (he.apply_eq_self_iff.mpr hb)
      simp only [classify,dite_eq_right ha,dite_eq_right hb,Sum.inr.injEq,Subtype.mk.injEq]
      exact he.cycleOf_eq

def classifierMap (p : Perm D) : VertexClasses p → Classifier p :=
  Quotient.lift (classify p) (fun a b h => (classify_eq_iff p a b).mpr h)

lemma classifierMap_bijective (p : Perm D) : Function.Bijective (classifierMap p) := by
  constructor
  · intro a b
    induction a,b using Quotient.inductionOn₂ with
    | h a b =>
      intro he
      exact Quotient.sound ((classify_eq_iff p a b).mp he)
  · intro z
    cases z with
    | inl x =>
      refine ⟨Quotient.mk _ x.val,?_⟩
      change classify p x.val = Sum.inl x
      have hx : p x.val = x.val := x.property
      simp only [classify,dite_eq_left hx]
    | inr c =>
      obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
      have hp : p x ≠ x := mem_support.mp ((mem_cycleFactorsFinset_support_le c.property) hx)
      refine ⟨Quotient.mk _ x,?_⟩
      change classify p x = Sum.inr c
      simp only [classify,dite_eq_right hp,Sum.inr.injEq]
      apply Subtype.ext
      exact ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c c.property x).mpr hx).symm

/-- The numerical cycle count used in the Euler computation equals the actual
finite quotient of side corners by vertex-link connectivity. -/
theorem cycles_eq_card_classes (p : Perm D) :
    cycles p = Nat.card (VertexClasses p) := by
  classical
  let := Fintype.ofFinite (VertexClasses p)
  rw [Nat.card_eq_fintype_card]
  have hc := Fintype.card_congr (Equiv.ofBijective (classifierMap p) (classifierMap_bijective p))
  rw [hc,Fintype.card_sum,Fintype.card_coe,cycles_eq_fixed_add]
  simp [cycleType]

end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_SetoidGlue
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
attribute [local instance] Classical.propDecidable

/-- Identifying two classes, without making any other identifications. -/
def glue {D : Type*} (s : Setoid D) (a b : D) : Setoid D := by
  classical
  exact Setoid.ker (fun x => if (Quotient.mk s x : Quotient s) = Quotient.mk s b
    then Quotient.mk s a else Quotient.mk s x)

variable {D : Type*} (s : Setoid D) (a b : D)

lemma glue_iff (x y : D) : glue s a b x y ↔
    (if s x b then (Quotient.mk s a : Quotient s) else Quotient.mk s x) =
    (if s y b then (Quotient.mk s a : Quotient s) else Quotient.mk s y) := by
  classical
  change ((if (Quotient.mk s x : Quotient s) = Quotient.mk s b then Quotient.mk s a else Quotient.mk s x) =
    (if (Quotient.mk s y : Quotient s) = Quotient.mk s b then Quotient.mk s a else Quotient.mk s y)) ↔ _
  simp only [Quotient.eq]

lemma le_glue : s ≤ glue s a b := by
  classical
  intro x y h
  rw [glue_iff]
  have ee : (Quotient.mk s x : Quotient s) = Quotient.mk s y := Quotient.sound h
  have hh : s x b ↔ s y b := ⟨fun hx => s.trans' (s.symm' h) hx,fun hy => s.trans' h hy⟩
  simp only [hh,ee]

lemma glue_pair : glue s a b a b := by
  classical
  rw [glue_iff]
  simp

lemma glue_le {t : Setoid D} (hs : s ≤ t) (hab : t a b) : glue s a b ≤ t := by
  classical
  intro x y h
  rw [glue_iff] at h
  split_ifs at h with hx hy hy
  · exact t.trans' (hs hx) (t.symm' (hs hy))
  · exact t.trans' (t.trans' (hs hx) (t.symm' hab)) (hs (Quotient.exact h))
  · exact t.trans' (t.trans' (hs (Quotient.exact h)) hab) (t.symm' (hs hy))
  · exact hs (Quotient.exact h)

lemma glue_eq_of_rel (h : s a b) : glue s a b = s :=
  le_antisymm (glue_le s a b le_rfl h) (le_glue s a b)

section Finite
variable [Finite D]

/-- Exactly one component is lost when previously distinct classes are glued. -/
theorem card_glue_of_not_rel (h : ¬ s a b) :
    Nat.card (Quotient (glue s a b)) + 1 = Nat.card (Quotient s) := by
  classical
  let qa : Quotient s := Quotient.mk s a
  let qb : Quotient s := Quotient.mk s b
  have hn : qa ≠ qb := fun he => h (Quotient.exact he)
  let f : D → {q : Quotient s // q ≠ qb} := fun x =>
    ⟨if (Quotient.mk s x : Quotient s) = qb then qa else Quotient.mk s x,
      by split_ifs with hx <;> assumption⟩
  have hf : Function.Surjective f := by
    rintro ⟨q,hq⟩
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    refine ⟨x,Subtype.ext ?_⟩
    exact ite_eq_right hq
  have hk : Setoid.ker f = glue s a b := by
    ext x y
    change (f x = f y) ↔ ((if (Quotient.mk s x : Quotient s) = qb then qa else Quotient.mk s x) =
      (if (Quotient.mk s y : Quotient s) = qb then qa else Quotient.mk s y))
    simp only [f,Subtype.mk.injEq]
  have hc := Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf)
  rw [hk] at hc
  rw [hc]
  let := Fintype.ofFinite (Quotient s)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  have hpos : 0 < Fintype.card (Quotient s) := Fintype.card_pos_iff.mpr ⟨qa⟩
  simp only [Fintype.card_unique]
  omega

/-- A uniformly phrased count, including the already-related case. -/
theorem card_glue : (Nat.card (Quotient (glue s a b)) : ℤ) =
    Nat.card (Quotient s) - if s a b then 0 else 1 := by
  classical
  by_cases h : s a b
  · rw [glue_eq_of_rel s a b h,ite_eq_left h,sub_zero]
  · rw [ite_eq_right h]
    have hc := card_glue_of_not_rel s a b h
    omega

end Finite
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PermEuler
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] in
lemma sameCycle_le_of_apply {p : Perm D} {s : Setoid D}
    (h : ∀ x, s x (p x)) : SameCycle.setoid p ≤ s := by
  intro a b hab
  obtain ⟨n,rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply]
    exact s.trans' ih (h _)

lemma sameCycle_swap_le {s : Setoid D} {a b : D} (h : s a b) :
    SameCycle.setoid (swap a b) ≤ s := by
  apply sameCycle_le_of_apply
  intro x
  by_cases ha : x = a
  · subst x; simpa using h
  by_cases hb : x = b
  · subst x; simpa using s.symm' h
  · simp [swap_apply_of_ne_of_ne ha hb]

omit [DecidableEq D] in
lemma sameCycle_mul_le {s : Setoid D} {p q : Perm D}
    (hp : SameCycle.setoid p ≤ s) (hq : SameCycle.setoid q ≤ s) :
    SameCycle.setoid (p*q) ≤ s := by
  apply sameCycle_le_of_apply
  intro x
  exact s.trans' (hq (SameCycle.rfl.apply_right)) (hp (SameCycle.rfl.apply_right))

lemma sameCycle_glue {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s) (a b : D) :
    SameCycle.setoid (p * swap a b) ≤ glue s a b :=
  sameCycle_mul_le (h.trans (le_glue s a b)) (sameCycle_swap_le (glue_pair s a b))

/-- The Euler potential increases by at most one on adjoining a paired side.
If the side joins different components, the face cycles merge and the bound
is an equality. This is the combinatorial source of the genus inequality. -/
lemma potential_step {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s)
    (a b : D) :
    cycles (p * swap a b) - 2 * (Nat.card (Quotient (glue s a b)) : ℤ) ≤
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + 1 := by
  rw [card_glue]
  by_cases hs : s a b
  · rw [ite_eq_left hs,sub_zero]
    by_cases hab : a = b
    · subst b
      have he : swap a a = (1 : Perm D) := swap_self a
      rw [he,mul_one]
      omega
    by_cases hp : p.SameCycle a b
    · rw [cycles_split_right p hab hp]
      omega
    · have hc := cycles_merge_right p hp
      omega
  · rw [ite_eq_right hs]
    have hp : ¬ p.SameCycle a b := fun hp => hs (h hp)
    have hc := cycles_merge_right p hp
    omega

/-- Components after adjoining a finite list of side pairings. -/
def joins (s : Setoid D) : List (D × D) → Setoid D
  | [] => s
  | (a,b)::l => joins (glue s a b) l

def swaps (l : List (D × D)) : Perm D := (l.map (fun ab => swap ab.1 ab.2)).prod

omit [DecidableEq D] [Fintype D] in
lemma le_joins (s : Setoid D) (l : List (D × D)) : s ≤ joins s l := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons ab l ih => exact (le_glue s ab.1 ab.2).trans (ih _)

omit [DecidableEq D] [Fintype D] in
lemma joins_le (s t : Setoid D) (l : List (D × D)) (hs : s ≤ t)
    (hl : ∀ ab ∈ l, t ab.1 ab.2) : joins s l ≤ t := by
  induction l generalizing s with
  | nil => exact hs
  | cons ab l ih =>
    exact ih _ (glue_le s ab.1 ab.2 hs (hl ab (by simp)))
      (fun cd hc => hl cd (by simp [hc]))

lemma sameCycle_joins {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s)
    (l : List (D × D)) : SameCycle.setoid (p * swaps l) ≤ joins s l := by
  induction l generalizing p s with
  | nil => simpa [swaps,joins] using h
  | cons ab l ih =>
    simpa [swaps,joins,← mul_assoc] using ih (sameCycle_glue h ab.1 ab.2)

/-- The full finite combinatorial Euler inequality before identifying the
final components with a particular surface. -/
theorem potential_list {p : Perm D} {s : Setoid D} (h : SameCycle.setoid p ≤ s)
    (l : List (D × D)) :
    cycles (p * swaps l) - 2 * (Nat.card (Quotient (joins s l)) : ℤ) ≤
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + l.length := by
  induction l generalizing p s with
  | nil => simp [swaps,joins]
  | cons ab l ih =>
    have hh := ih (sameCycle_glue h ab.1 ab.2)
    have hs := potential_step h ab.1 ab.2
    simp only [swaps,List.map_cons,List.prod_cons,← mul_assoc,joins] at *
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureMap
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*}

/-- Oriented polygonal side-pairings (darts are individually indexed sides).
`face` turns around each polygon; `edge` pairs sides with opposite orientation.
Vertices are the cycles of `face * edge`, so no abstract vertex incidences or
Euler changes are supplied as hypotheses. -/
structure PictureMap (D : Type*) where
  face : Perm D
  edge : Perm D
  edge_sq : edge * edge = 1
  edge_ne : ∀ d, edge d ≠ d

namespace PictureMap
variable (M : PictureMap D)

def vertex : Perm D := M.face * M.edge

lemma edge_edge (x : D) : M.edge (M.edge x) = x := by
  have h := congrArg (fun p : Perm D => p x) M.edge_sq
  exact h

variable [DecidableEq D]

/-- Crosswise re-pairing of the two specified outgoing sides. All original
face cycles (hence all original corners and their maps) are unchanged. -/
def switch (a b : D) : PictureMap D where
  face := M.face
  edge := swap a b * M.edge * swap a b
  edge_sq := by
    calc
      _ = swap a b * M.edge * (swap a b * swap a b) * M.edge * swap a b := by group
      _ = swap a b * (M.edge * M.edge) * swap a b := by rw [swap_mul_self,mul_one,mul_assoc (swap a b) M.edge M.edge]
      _ = 1 := by rw [M.edge_sq]; simp
  edge_ne := by
    intro d he
    have hh := congrArg (swap a b) he
    have hz : M.edge (swap a b d) = swap a b d := by
      simpa only [mul_apply,swap_apply_self] using hh
    exact M.edge_ne _ hz

@[simp] lemma switch_face (a b : D) : (M.switch a b).face = M.face := rfl

section Finite
variable [Fintype D]

def euler : ℤ := cycles M.vertex + cycles M.face - (Fintype.card D : ℤ) / 2

end Finite
end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_ColoredApex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] [Fintype D] in
lemma sameCycle_subtypePerm_iff {P : D → Prop} (p : Perm D)
    (hp : ∀ x, P (p x) ↔ P x) (a b : Subtype P) :
    (p.subtypePerm hp).SameCycle a b ↔ p.SameCycle a.val b.val := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    have h := congrArg Subtype.val hn
    simpa only [subtypePerm_zpow,subtypePerm_apply] using h
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    apply Subtype.ext
    simpa only [subtypePerm_zpow,subtypePerm_apply] using hn

end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_InvolutionPairs
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]

lemma involution_swap_sq (p : Perm D) (hp : p * p = 1) (a : D) :
    (swap a (p a) * p) * (swap a (p a) * p) = 1 := by
  have haa : p (p a) = a := congrArg (fun q : Perm D => q a) hp
  have hc : p * swap a (p a) = swap a (p a) * p := by
    rw [mul_swap_eq_swap_mul,haa,swap_comm (p a) a]
  calc
    _ = swap a (p a) * (p * swap a (p a)) * p := by group
    _ = swap a (p a) * (swap a (p a) * p) * p := by rw [hc]
    _ = 1 := by rw [← mul_assoc,swap_mul_self,one_mul,hp]

variable [Fintype D]

lemma involution_swap_support (p : Perm D) (hp : p * p = 1) (a : D) :
    (swap a (p a) * p).support = p.support \ {a,p a} := by
  have hh : ∀ x, p (p x) = x := fun x => congrArg (fun q : Perm D => q x) hp
  ext x
  by_cases ha : x = a
  · subst x; simp
  by_cases hb : x = p a
  · subst x; simp [hh]
  have hpa : p x ≠ a := fun he => hb (by rw [← hh x,he])
  have hpb : p x ≠ p a := p.injective.ne ha
  simp [mem_support,mul_apply,swap_apply_of_ne_of_ne hpa hpb,ha,hb]

lemma involution_swap_card (p : Perm D) (hp : p * p = 1) {a : D} (ha : p a ≠ a) :
    (swap a (p a) * p).support.card + 2 = p.support.card := by
  rw [involution_swap_support p hp]
  have hs : ({a,p a} : Finset D) ⊆ p.support := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x; exact mem_support.mpr ha
    · have he := Finset.mem_singleton.mp hx
      subst x
      have hh : p (p a) = a := congrArg (fun q : Perm D => q a) hp
      exact mem_support.mpr (by rw [hh]; exact ha.symm)
  have hc := Finset.card_sdiff_add_card_eq_card hs
  simpa [ha,ha.symm] using hc

/-- Every finite involution is a product of its actual paired points, with
exactly half the support cardinal many transpositions. -/
theorem involution_pairs (p : Perm D) (hp : p * p = 1) :
    ∃ l : List (D × D),
      (l.map (fun ab => swap ab.1 ab.2)).prod = p ∧
      2 * l.length = p.support.card ∧
      ∀ ab ∈ l, ab.1 ≠ ab.2 ∧ p ab.1 = ab.2 := by
  generalize hn : p.support.card = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases he : p = 1
    · subst p
      exact ⟨[],by simp,by simpa using hn,by simp⟩
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hh => he (support_eq_empty_iff.mp hh))
    have hpa : p a ≠ a := mem_support.mp ha
    let q := swap a (p a) * p
    have hq : q * q = 1 := involution_swap_sq p hp a
    have hlt : q.support.card < n := by
      rw [← hn]
      exact card_support_swap_mul hpa
    obtain ⟨l,hl,hcard,hpairs⟩ := ih q.support.card hlt q hq rfl
    refine ⟨(a,p a)::l,?_,?_,?_⟩
    · simp only [List.map_cons,List.prod_cons]
      rw [hl]
      simp [q,← mul_assoc]
    · have hc := involution_swap_card p hp hpa
      simp only [List.length_cons]
      dsimp only [q] at hcard
      omega
    · intro ab hab
      rcases List.mem_cons.mp hab with rfl | hab
      · exact ⟨hpa.symm,rfl⟩
      obtain ⟨hnab,heab⟩ := hpairs ab hab
      have hmem : ab.1 ∈ q.support := mem_support.mpr (by rw [heab]; exact hnab.symm)
      have houtside : ab.1 ≠ a ∧ ab.1 ≠ p a := by
        change ab.1 ∈ (swap a (p a) * p).support at hmem
        rw [involution_swap_support p hp] at hmem
        simpa only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] using (Finset.mem_sdiff.mp hmem).2
      have hpp : p (p ab.1) = ab.1 := congrArg (fun q : Perm D => q ab.1) hp
      have hza : p ab.1 ≠ a := fun he => houtside.2 (by rw [← hpp,he])
      have hzb : p ab.1 ≠ p a := p.injective.ne houtside.1
      exact ⟨hnab,by simpa [q,mul_apply,swap_apply_of_ne_of_ne hza hzb] using heab⟩

end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureEuler
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap
variable (M : PictureMap D)

/-- Connected components of the actual polygon identifications on darts. -/
def components : Setoid D := SameCycle.setoid M.vertex ⊔ SameCycle.setoid M.edge

omit [DecidableEq D] [Fintype D] in
lemma vertex_le_components : SameCycle.setoid M.vertex ≤ M.components := le_sup_left
omit [DecidableEq D] [Fintype D] in
lemma edge_le_components : SameCycle.setoid M.edge ≤ M.components := le_sup_right

omit [DecidableEq D] in
lemma face_le_components : SameCycle.setoid M.face ≤ M.components := by
  have h := sameCycle_mul_le M.vertex_le_components M.edge_le_components
  have he : M.vertex * M.edge = M.face := by
    rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rwa [he] at h

omit [DecidableEq D] in
lemma components_le {s : Setoid D}
    (hf : ∀ x, s x (M.face x)) (he : ∀ x, s x (M.edge x)) : M.components ≤ s := by
  apply sup_le
  · exact sameCycle_mul_le (sameCycle_le_of_apply hf) (sameCycle_le_of_apply he)
  · exact sameCycle_le_of_apply he

/-- Combinatorial genus zero, expressed directly on the actual side-pairing.
This definition neither asserts nor replaces a topological realization. -/
def GenusZero : Prop := M.euler = 2 * (Nat.card (Quotient M.components) : ℤ)

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_MappedPicture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap

omit [DecidableEq D] [Fintype D] in
@[ext] lemma ext {M N : PictureMap D} (hf : M.face = N.face) (he : M.edge = N.edge) : M = N := by
  cases M
  cases N
  cases hf
  cases he
  rfl

instance instFinite : Finite (PictureMap D) :=
  Finite.of_injective (fun M : PictureMap D => (M.face,M.edge))
    (fun _ _ h => PictureMap.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_MetricProduct
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

variable {U X o}

lemma bounded_dist (x y : Bounded U X o) :
    ∃ R : ℝ, ∀ n, dist (x.val n) (y.val n) ∈ Set.Icc 0 R := by
  obtain ⟨R, hR⟩ := x.bound
  obtain ⟨S, hS⟩ := y.bound
  exact ⟨R + S, fun n => ⟨dist_nonneg, (dist_triangle (x.val n) (o n) (y.val n)).trans
    (by rw [dist_comm (x.val n)]; exact add_le_add (hR n) (hS n))⟩⟩

/-- Real ultrafilter distance; boundedness proves convergence rather than
assuming existence of a limiting metric. -/
def preDist (x y : Bounded U X o) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => dist (x.val n) (y.val n))

lemma tendsto_dist (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n)) (U : Filter ℕ) (𝓝 (preDist x y)) := by
  obtain ⟨R, hR⟩ := bounded_dist x y
  have hh := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun n => dist (x.val n) (y.val n)))
    (show Set.Icc (0 : ℝ) R ∈ U.map (fun n => dist (x.val n) (y.val n)) from
      by
        change ∀ᶠ n in (U : Filter ℕ), dist (x.val n) (y.val n) ∈ Set.Icc (0 : ℝ) R
        exact Filter.Eventually.of_forall hR)
  obtain ⟨a, ha, ht⟩ := hh
  exact tendsto_nhds_limUnder ⟨a, ht⟩

instance instPseudoMetricSpaceBounded : PseudoMetricSpace (Bounded U X o) where
  dist := preDist
  dist_self x := by
    exact tendsto_nhds_unique (tendsto_dist x x) (by simpa only [dist_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0)))
  dist_comm x y := by simp only [preDist, dist_comm]
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_dist x z)
    ((tendsto_dist x y).add (tendsto_dist y z))
    (Filter.Eventually.of_forall fun n => dist_triangle (x.val n) (y.val n) (z.val n))

/-- The separated metric ultralimit. Completeness is not needed for the finite
obstruction; all segment and CN comparisons are established below. -/
abbrev Space := SeparationQuotient (Bounded U X o)

def point (x : Bounded U X o) : Space (U := U) (X := X) (o := o) := SeparationQuotient.mk x

lemma tendsto_point_dist (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n)) U (𝓝 (dist (point x) (point y))) :=
  tendsto_dist x y

variable (h : ∀ n, CATZero (X n))

/-- Coordinate segments are clamped outside the parameter interval, so the
boundedness obligation never relies on the arbitrary extension of a segment. -/
def segment (x y : Bounded U X o) (t : ℝ) : Bounded U X o :=
  if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    ⟨fun n => CATZero.segment (h n) (x.val n) (y.val n) t, by
      obtain ⟨R, hR⟩ := x.bound
      obtain ⟨S, hS⟩ := y.bound
      refine ⟨2 * R + S, fun n => ?_⟩
      have hd : dist (x.val n) (y.val n) ≤ R + S :=
        (dist_triangle (x.val n) (o n) (y.val n)).trans (by
          rw [dist_comm (x.val n)]; exact add_le_add (hR n) (hS n))
      calc
        _ ≤ dist (o n) (x.val n) + dist (x.val n)
          (CATZero.segment (h n) (x.val n) (y.val n) t) := dist_triangle _ _ _
        _ = dist (o n) (x.val n) + t * dist (x.val n) (y.val n) := by
          rw [CATZero.segment_left (h n) _ _ ht]
        _ ≤ R + dist (x.val n) (y.val n) := add_le_add (hR n)
          (mul_le_of_le_one_left dist_nonneg ht.2)
        _ ≤ 2 * R + S := by linarith⟩
  else x

lemma segment_val (x y : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (segment h x y t).val n = CATZero.segment (h n) (x.val n) (y.val n) t := by
  simp only [segment, dite_eq_left ht]

lemma segment_zero (x y : Bounded U X o) : segment h x y 0 = x := by
  apply Bounded.ext
  funext n
  rw [segment_val h x y (by norm_num)]
  exact (CATZero.segment_spec (h n) _ _).1

lemma segment_one (x y : Bounded U X o) : segment h x y 1 = y := by
  apply Bounded.ext
  funext n
  rw [segment_val h x y (by norm_num)]
  exact (CATZero.segment_spec (h n) _ _).2.1

lemma segment_dist (x y : Bounded U X o) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (point (segment h x y s)) (point (segment h x y t)) =
      |s - t| * dist (point x) (point y) := by
  apply tendsto_nhds_unique (tendsto_point_dist _ _)
  convert (tendsto_point_dist x y).const_mul |s - t| using 1
  all_goals try with_reducible_and_instances rfl
  funext n
  rw [segment_val h x y hs, segment_val h x y ht, CATZero.segment_dist (h n) _ _ hs ht]

lemma segment_cn (x y z : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (point z) (point (segment h x y t)) ^ 2 ≤
      (1 - t) * dist (point z) (point x) ^ 2 + t * dist (point z) (point y) ^ 2 -
        t * (1 - t) * dist (point x) (point y) ^ 2 := by
  apply le_of_tendsto_of_tendsto ((tendsto_point_dist z (segment h x y t)).pow 2)
    ((((tendsto_point_dist z x).pow 2).const_mul (1 - t)).add
      (((tendsto_point_dist z y).pow 2).const_mul t) |>.sub
        (((tendsto_point_dist x y).pow 2).const_mul (t * (1 - t))))
  apply Filter.Eventually.of_forall
  intro n
  dsimp only
  rw [segment_val h x y ht]
  exact CATZero.segment_cn (h n) _ _ _ ht

include h

/-- CAT(0) comparison survives this metric ultralimit, proved directly from CN
and the convergence of every bounded pair of coordinate sections. -/
theorem catZero : CATZero (Space (U := U) (X := X) (o := o)) := by
  intro x y
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  refine ⟨fun t => point (segment h x y t), ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [segment_zero]
    rfl
  · dsimp only
    rw [segment_one]
    rfl
  · exact fun s hs t ht => segment_dist h x y hs ht
  · intro z t ht
    obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk z
    exact segment_cn h x y z ht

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
-- module Solutions.OAIQ683EF.HyperbolicGroups_Graph
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableIsFanVertex
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate
abbrev Vertex := CoreGeometry.Vertex ⊕ TwoPath

def left (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inr τ.val.1.val.2 else .inl τ.val.1.val.1
def middle (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inl τ.val.1.val.1 else .inr τ.val.1.val.2
def right (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inr τ.val.2.val.2 else .inl τ.val.2.val.1

def source : Field → Vertex
  | .inl e => .inl (.inl e.val.1)
  | .inr (τ, j) => if j = 0 then .inl (right τ) else .inr τ

def target : Field → Vertex
  | .inl e => .inl (.inr e.val.2)
  | .inr (τ, j) => if j = 0 then .inr τ else .inl (left τ)

/-- An oriented traversal of one of the fixed master fields. -/
structure Step (a b : Vertex) where
  field : Field
  forward : Bool
  endpoints : if forward then source field = a ∧ target field = b
    else target field = a ∧ source field = b

/-- The actual two core sides of a decoration. -/
def first (τ : TwoPath) : Step (.inl (left τ)) (.inl (middle τ)) :=
  ⟨.inl τ.val.1, if τ.val.1.val.1 = τ.val.2.val.1 then false else true, by
    by_cases h : τ.val.1.val.1 = τ.val.2.val.1 <;>
      simp [h, source, target, left, middle]⟩

def second (τ : TwoPath) : Step (.inl (middle τ)) (.inl (right τ)) :=
  ⟨.inl τ.val.2, if τ.val.1.val.1 = τ.val.2.val.1 then true else false, by
    by_cases h : τ.val.1.val.1 = τ.val.2.val.1
    · simp [h, source, target, middle, right]
    · have he := τ.property.2.resolve_left h
      simp [h, he, source, target, middle, right]⟩

end MasterGraph
end HyperbolicObstruction
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_Random
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators

namespace TableModel
variable {F R A : Type*} [Fintype F] [Fintype R] [Fintype A]
  [DecidableEq F] [DecidableEq R] [DecidableEq A]

/-- Each table has a distinct type, but all its coordinate fields use the same
alphabet. Coinciding numerical values at different fields are permitted. -/
abbrev Entry (support : R → Finset F) := Σ r, (support r → A)

def row (support : R → Finset F) (σ : F → A) (r : R) : Entry (A := A) support :=
  ⟨r, fun j => σ j⟩

end TableModel
end HyperbolicObstruction

end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_IncidenceTemplate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction

namespace IncidenceTemplate

abbrev Row := Fin 7 ⊕ (Unit ⊕ TwoPath)

instance instRowDecidableEq : DecidableEq Row := instDecidableEqSum

/-- The 98 distinct array types of the exact master pattern. -/
def rowSupport : Row → Finset Field
  | Sum.inl i => (fan i).map Function.Embedding.inl
  | Sum.inr (Sum.inl _) => Finset.univ.map Function.Embedding.inl
  | Sum.inr (Sum.inr τ) => squareSupport τ

end IncidenceTemplate
end HyperbolicObstruction
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_StarVariance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace IncidenceTemplate

/-- Named finite instances avoid repeatedly synthesizing the literal nested subtype. -/
instance instRowFintype : Fintype Row := inferInstance
instance instFieldFintype : Fintype Field := inferInstance

end IncidenceTemplate
end HyperbolicObstruction
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_TableSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace IncidenceTemplate
variable {J A : Type*} [Fintype J] [Fintype A] [DecidableEq A] [Nonempty A]

/-- The alphabet of rank n+1, including each generator and its formal inverse.
This is an arbitrarily large cofinal set of the literal source alphabets. -/
abbrev SymmetricAlphabet (n : ℕ) := Fin (n+1) × Bool

end IncidenceTemplate
end HyperbolicObstruction
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_Presentation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction

namespace LetterPresentation
open IncidenceTemplate MasterGraph
variable (n : ℕ)
abbrev Alphabet := SymmetricAlphabet n

def inverseLetter : Alphabet n ≃ Alphabet n where
  toFun a := (a.1,!a.2)
  invFun a := (a.1,!a.2)
  left_inv := by rintro ⟨a,b⟩; cases b <;> rfl
  right_inv := by rintro ⟨a,b⟩; cases b <;> rfl

end LetterPresentation
end HyperbolicObstruction
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_ConeSkeleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation

variable (n : ℕ)
abbrev FanRow := Σ i : Fin 7, rowSupport (.inl i) → Alphabet n
variable (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

/-- Fan occurrences are the actual included rows, counted once even if several
top occurrences use them. Positions are NOT identified by generator labels. -/
abbrev Fan := {b : FanRow n // w ⟨.inl b.1,b.2⟩ = true}

abbrev Vertex := Unit ⊕ Fan n w
abbrev Edge := Fin (n+1) ⊕ (Σ b : Fan n w, FanVertex b.val.1)
abbrev Dart := Edge n w × Bool

def start : Dart n w → Vertex n w
  | (.inl _,_) => .inl ()
  | (.inr b,true) => .inr b.1
  | (.inr _,false) => .inl ()

def rev (l : Dart n w) : Dart n w := (l.1,!l.2)

end ConeSkeleton
end HyperbolicObstruction
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_MacroCertificate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.MacroGraph
open IncidenceTemplate

/-- The literal 15-vertex macro graph: point and line vertices, and the single
subdivision vertex of the exceptional incidence D--CD. -/
abbrev Vertex := (Fin 7 ⊕ Fin 7) ⊕ Unit

def point (i : Fin 7) : Vertex := .inl (.inl i)

def Adjacent : Vertex → Vertex → Prop
  | .inl (.inl i), .inl (.inr l) => Incident i l ∧ (i,l) ≠ (3,4)
  | .inl (.inr l), .inl (.inl i) => Incident i l ∧ (i,l) ≠ (3,4)
  | .inl (.inl i), .inr _ => i = 3
  | .inr _, .inl (.inl i) => i = 3
  | .inl (.inr l), .inr _ => l = 4
  | .inr _, .inl (.inr l) => l = 4
  | _, _ => False
instance instDecidableAdjacent (a b : Vertex) : Decidable (Adjacent a b) := by
  rcases a with ((i|l)|⟨⟩) <;> rcases b with ((j|m)|⟨⟩) <;> unfold Adjacent <;> infer_instance

lemma adjacent_symm {a b : Vertex} (h : Adjacent a b) : Adjacent b a := by
  rcases a with ((i|l)|⟨⟩) <;> rcases b with ((j|m)|⟨⟩) <;> exact h

lemma adjacent_ne {a b : Vertex} (h : Adjacent a b) : a ≠ b := by
  rintro rfl
  rcases a with ((i|l)|⟨⟩) <;> exact h


end HyperbolicObstruction.MacroGraph
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_ConeGraph
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)

abbrev CoreRow := IncidenceTemplate.Edge → Alphabet n

def extendCore (a : CoreRow n) : Field → Alphabet n
  | .inl e => a e
  | .inr _ => (0,true)

/-- Only the 32 actual top fields index a top occurrence. Decorations are NOT
extra coordinates indexing redundant copies of a top cone. -/
abbrev Top := {a : CoreRow n //
  w (TableModel.row rowSupport (extendCore n a) (.inr (.inl ()))) = true ∧
  ∀ i : Fin 7, w (TableModel.row rowSupport (extendCore n a) (.inl i)) = true}

def slot (a : Top n w) (i : Fin 7) : Fan n w :=
  ⟨⟨i,fun f => extendCore n a.val f.val⟩,a.property.2 i⟩

def letterDart (a : Alphabet n) : Dart n w := (.inl a.1,a.2)

lemma rev_rev (l : Dart n w) : rev n w (rev n w l) = l := by
  rcases l with ⟨e,b⟩; cases b <;> rfl

lemma start_letter (a : Alphabet n) : start n w (letterDart n w a) = .inl () := by
  rcases a with ⟨e,b⟩; cases b <;> rfl

def macroVertex (a : Top n w) : MacroGraph.Vertex → Vertex n w
  | .inl (.inl i) => .inr (slot n w a i)
  | _ => .inl ()

def loose : IncidenceTemplate.Edge := ⟨(3,4),by decide⟩

/-- The literal map of the subdivided incidence graph from source02:72--79.
The exceptional two-edge path is radial X_D followed by the loose letter. -/
def macroStep (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) : Dart n w := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · exact (.inr ⟨slot n w a i,⟨.inr m,h⟩⟩,true)
  · have hi : i = 3 := h
    subst i
    exact (.inr ⟨slot n w a 3,⟨.inl 3,by change IsFanVertex 3 (.inl 3); decide⟩⟩,true)
  · exact (.inr ⟨slot n w a j,⟨.inr l,h⟩⟩,false)
  · exact h.elim
  · exact rev n w (letterDart n w (a.val loose))
  · have hj : j = 3 := h
    subst j
    exact (.inr ⟨slot n w a 3,⟨.inl 3,by change IsFanVertex 3 (.inl 3); decide⟩⟩,false)
  · exact letterDart n w (a.val loose)
  · exact h.elim

lemma macroStep_start (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    start n w (macroStep n w a h) = macroVertex n w a u := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · rfl
  · have hi : i = 3 := h; subst i; rfl
  · rfl
  · exact h.elim
  · exact start_letter n w (inverseLetter n (a.val loose))
  · have hj : j = 3 := h; subst j; rfl
  · exact start_letter n w _
  · exact h.elim

lemma macroStep_reverse (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    macroStep n w a (MacroGraph.adjacent_symm h) = rev n w (macroStep n w a h) := by
  rcases u with ((i|l)|⟨⟩) <;> rcases v with ((j|m)|⟨⟩)
  · exact h.elim
  · rfl
  · have hi : i = 3 := h; subst i; rfl
  · rfl
  · exact h.elim
  · exact (rev_rev n w _).symm
  · have hj : j = 3 := h; subst j; rfl
  · rfl
  · exact h.elim

lemma macroStep_end (a : Top n w) {u v : MacroGraph.Vertex} (h : MacroGraph.Adjacent u v) :
    start n w (rev n w (macroStep n w a h)) = macroVertex n w a v := by
  rw [← macroStep_reverse]
  exact macroStep_start n w a _

/-- Each fan triangle retains its original edge field and BOTH distinct
radial ports, independently of repetitions in the assigned generator row. -/
abbrev FanTriangle := Σ b : Fan n w, {e : IncidenceTemplate.Edge // e ∈ fan b.val.1}

def fanLetter (f : FanTriangle n w) : Alphabet n :=
  f.1.val.2 ⟨.inl f.2.val,by simp [rowSupport]⟩

def fanLeft (f : FanTriangle n w) : FanVertex f.1.val.1 :=
  ⟨.inl f.2.val.val.1,(edge_fan_vertices _ _ f.2.property).1⟩
def fanRight (f : FanTriangle n w) : FanVertex f.1.val.1 :=
  ⟨.inr f.2.val.val.2,(edge_fan_vertices _ _ f.2.property).2⟩

def fanSide (f : FanTriangle n w) : Fin 3 → Dart n w :=
  ![(.inr ⟨f.1,fanLeft n w f⟩,true),letterDart n w (fanLetter n w f),
    (.inr ⟨f.1,fanRight n w f⟩,false)]

lemma fanSide_closed (f : FanTriangle n w) (i : Fin 3) :
    start n w (fanSide n w f (finRotate 3 i)) = start n w (rev n w (fanSide n w f i)) := by
  fin_cases i
  · exact start_letter n w _
  · exact (start_letter n w (inverseLetter n (fanLetter n w f))).symm
  · rfl

end HyperbolicObstruction.ConeSkeleton
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_CycleDecomposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeWalks
open SimpleGraph
variable {V A : Type*} {G : SimpleGraph V} [AddCommGroup A]

/-- A simple loop with its actual base vertex and edge traversals. -/
abbrev Circuit (G : SimpleGraph V) := Σ a : V, {p : G.Walk a a // p.IsCycle}

end HyperbolicObstruction.ConeWalks
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_MacroCycle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.MacroGraph
open IncidenceTemplate

/-- A cyclic simple macro polygon with at least three sides, expressed by its
actual vertices and successor. The normal-form splitting must produce this
data; all template bounds below are derived. -/
structure Polygon where
  n : ℕ
  vertex : Fin n → Vertex
  next : Equiv.Perm (Fin n)
  injective : Function.Injective vertex
  adjacent : ∀ i, Adjacent (vertex i) (vertex (next i))
  no_backtrack : ∀ i, next (next i) ≠ i

end HyperbolicObstruction.MacroGraph
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_MacroWalk
attribute [-instance] _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.MacroGraph

def graph : SimpleGraph Vertex where
  Adj := Adjacent
  symm := ⟨fun _ _ => adjacent_symm⟩
  loopless := ⟨fun _ adjacent => adjacent_ne adjacent rfl⟩

/-- The actual vertex-simple macro polygon obtained from a library cycle. -/
def ofCycle {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) : Polygon where
  n := p.length
  vertex i := p.getVert i.val
  next := finRotate p.length
  injective := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by simpa using Nat.le_sub_one_of_lt i.isLt)
      (by simpa using Nat.le_sub_one_of_lt j.isLt) h
  adjacent := by
    intro i
    have : NeZero p.length := ⟨by have := hp.three_le_length; omega⟩
    have hone : ((1 : Fin p.length) : ℕ) = 1 := by
      change 1 % p.length = 1
      exact Nat.mod_eq_of_lt (by have := hp.three_le_length; omega)
    have h := p.adj_getVert_succ i.isLt
    change Adjacent (p.getVert i.val) (p.getVert (i.val + 1)) at h
    change Adjacent (p.getVert i.val) (p.getVert (finRotate p.length i).val)
    rw [finRotate_apply,Fin.val_add]
    by_cases hi : i.val + 1 < p.length
    · simpa only [hone,
        Nat.mod_eq_of_lt hi] using h
    · have he : i.val + 1 = p.length := by omega
      simpa only [hone,
        he,Nat.mod_self,SimpleGraph.Walk.getVert_length,SimpleGraph.Walk.getVert_zero] using h
  no_backtrack := by
    intro i he
    have : NeZero p.length := ⟨by have := hp.three_le_length; omega⟩
    simp only [finRotate_apply] at he
    have hval := congrArg Fin.val he
    have h3 := hp.three_le_length
    have hone : ((1 : Fin p.length) : ℕ) = 1 := by
      change 1 % p.length = 1
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Fin.val_add,hone] at hval
    by_cases h1 : i.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt h1] at hval
      by_cases h2 : i.val + 2 < p.length
      · rw [show i.val + 1 + 1 = i.val + 2 by omega, Nat.mod_eq_of_lt h2] at hval
        omega
      · rw [show i.val + 1 + 1 = p.length by omega, Nat.mod_self] at hval
        omega
    · rw [show i.val + 1 = p.length by omega, Nat.mod_self] at hval
      simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < p.length by omega)] at hval
      omega

end HyperbolicObstruction.MacroGraph
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureMapFurther
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [Fintype D]

namespace PictureMap
variable (M : PictureMap D) (P : D → Prop)

/-- A union of whole polygonal components can be kept, discarding the others.
This is a literal restriction of both permutations. -/
def restrict (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    PictureMap (Subtype P) where
  face := M.face.subtypePerm hf
  edge := M.edge.subtypePerm he
  edge_sq := by
    ext x
    exact M.edge_edge x.val
  edge_ne := by
    intro x hx
    exact M.edge_ne x.val (congrArg Subtype.val hx)

omit [Fintype D] in
lemma restrict_vertex (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).vertex = M.vertex.subtypePerm (fun x => (hf (M.edge x)).trans (he x)) := by
  ext x
  rfl

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_IndexedFace
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

variable {D S : Type*}

lemma semiconj_perm_pow {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (k : ℕ) (x : D) :
    j ((f ^ k) x) = (t ^ k) (j x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',mul_apply,h,ih,pow_succ',mul_apply]

lemma semiconj_perm_inv {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (x : D) :
    j (f⁻¹ x) = t⁻¹ (j x) := by
  apply t.injective
  simpa only [Perm.inv_def,apply_symm_apply] using (h (f⁻¹ x)).symm

lemma semiconj_perm_zpow {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (k : ℤ) (x : D) :
    j ((f ^ k) x) = (t ^ k) (j x) := by
  cases k with
  | ofNat k => simpa using semiconj_perm_pow h k x
  | negSucc k =>
    simpa only [zpow_negSucc,inv_pow] using
      semiconj_perm_pow (semiconj_perm_inv h) (k+1) x

lemma semiconj_perm_sameCycle {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) {a b : D} (hab : f.SameCycle a b) :
    t.SameCycle (j a) (j b) := by
  obtain ⟨k,rfl⟩ := hab
  exact ⟨k,(semiconj_perm_zpow h k a).symm⟩

end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PolygonTarget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

namespace PolygonTarget
variable {C L V A : Type*} [AddCommGroup A]

/-- An actual finite closed edge boundary for each cell, with indexed sides.
The cell type may be infinite (as in the universal cover); every cell boundary
is finite. Orientation reversal is constructed, not postulated. -/
structure Boundary (C : Type*) (L : Type*) (V : Type*) where
  size : C → ℕ
  positive : ∀ c, 0 < size c
  label : (c : C) → Fin (size c) → L
  start : L → V
  rev : L → L
  inv : ∀ l, rev (rev l) = l
  closed : ∀ c i, start (label c (finRotate (size c) i)) = start (rev (label c i))

end PolygonTarget

end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_WordDisk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


/-! Algebraic van Kampen existence, with actual words and area-counted local
moves (not a finiteness or isoperimetric assumption). Free cancellation has
zero cost; each orientation of a listed relator disk has cost one. -/
noncomputable section
namespace HyperbolicObstruction.WordPictures

variable {A : Type*}
abbrev Word (A : Type*) := List (A × Bool)

end HyperbolicObstruction.WordPictures
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PresentationDisk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace LetterPresentation
open IncidenceTemplate MasterGraph
variable (n : ℕ)

def stepLetter {a b : MasterGraph.Vertex} (l : Field → Alphabet n) (s : MasterGraph.Step a b) :
    Alphabet n := if s.forward then l s.field else inverseLetter n (l s.field)

end LetterPresentation
end HyperbolicObstruction
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_ConeCellTarget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

abbrev TopPolygon := Top n w × ConeWalks.Circuit MacroGraph.graph
abbrev Square := Σ τ : TwoPath,
  {r : rowSupport (.inr (.inr τ)) → Alphabet n // w ⟨.inr (.inr τ),r⟩ = true}
abbrev Six := {r : Fin 6 → Alphabet n // d r = true}

/-- Only actual positions index rows; this extension is a device for reading
an oriented word and cannot introduce duplicate row occurrences. -/
def extendRow (r : Row) (l : rowSupport r → Alphabet n) : Field → Alphabet n :=
  fun f => if h : f ∈ rowSupport r then l ⟨f,h⟩ else (0,true)

def squareSide (s : Square n w) : Fin 4 → Dart n w :=
  let l := extendRow n (.inr (.inr s.1)) s.2.val
  ![letterDart n w (stepLetter n l (MasterGraph.first s.1)),
    letterDart n w (stepLetter n l (MasterGraph.second s.1)),
    letterDart n w (l (.inr (s.1,0))),letterDart n w (l (.inr (s.1,1)))]

lemma squareSide_start (s : Square n w) (i : Fin 4) :
    start n w (squareSide n w s i) = .inl () := by
  fin_cases i <;> exact start_letter n w _

lemma squareSide_end (s : Square n w) (i : Fin 4) :
    start n w (rev n w (squareSide n w s i)) = .inl () := by
  fin_cases i <;> exact start_letter n w (inverseLetter n _)

def topSide (a : TopPolygon n w) (i : Fin a.2.2.val.length) : Dart n w :=
  macroStep n w a.1 ((MacroGraph.ofCycle a.2.2.val a.2.2.property).adjacent i)

lemma topSide_closed (a : TopPolygon n w) (i : Fin a.2.2.val.length) :
    start n w (topSide n w a (finRotate _ i)) = start n w (rev n w (topSide n w a i)) := by
  rw [topSide,macroStep_start,topSide,macroStep_end]
  rfl

/-- The three actual kinds of faces AFTER radial top triangles have been
assembled and the closed macro walks split into simple cycles. Such assembly
and its genus preservation are separate obligations, not fields here. -/
abbrev Cell := FanTriangle n w ⊕ (TopPolygon n w ⊕ (Square n w ⊕ Six n d))

def size : Cell n w d → ℕ
  | .inl _ => 3
  | .inr (.inl a) => a.2.2.val.length
  | .inr (.inr (.inl _)) => 4
  | .inr (.inr (.inr _)) => 6

def side : (c : Cell n w d) → Fin (size n w d c) → Dart n w
  | .inl f => fanSide n w f
  | .inr (.inl a) => topSide n w a
  | .inr (.inr (.inl s)) => squareSide n w s
  | .inr (.inr (.inr s)) => fun i => letterDart n w (s.val i)

lemma size_positive (c : Cell n w d) : 0 < size n w d c := by
  rcases c with f | (a | (s | s))
  · change 0 < 3; decide
  · exact lt_of_lt_of_le (by decide : 0 < 3) a.2.2.property.three_le_length
  · change 0 < 4; decide
  · change 0 < 6; decide

lemma side_closed (c : Cell n w d) (i : Fin (size n w d c)) :
    start n w (side n w d c (finRotate _ i)) = start n w (rev n w (side n w d c i)) := by
  rcases c with f | (a | (s | s))
  · exact fanSide_closed n w f i
  · exact topSide_closed n w a i
  · exact (squareSide_start n w s _).trans (squareSide_end n w s i).symm
  · exact (start_letter n w _).trans (start_letter n w (inverseLetter n _)).symm

end HyperbolicObstruction.ConeSkeleton
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_ActualOccurrenceShape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

noncomputable instance instFintypeTop : Fintype (Top n w) := Fintype.ofFinite _
noncomputable instance instFintypeFan : Fintype (Fan n w) := Fintype.ofFinite _
noncomputable instance instFintypeSquare : Fintype (Square n w) := Fintype.ofFinite _
noncomputable instance instFintypeSix : Fintype (Six n d) := Fintype.ofFinite _

end HyperbolicObstruction.ConeSkeleton
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_BoundaryList
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]

/-- An enumerated literal face boundary; the empty outside is allowed. -/
structure IsBoundary (f : Perm D) (xs : List D) : Prop where
  nodup : xs.Nodup
  turn : ∀ x ∈ xs, f x = xs.formPerm x

lemma formPerm_map_apply {E : Type*} [DecidableEq E] (j : D → E)
    (hj : Function.Injective j) (xs : List D) (x : D) :
    (xs.map j).formPerm (j x) = j (xs.formPerm x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [List.map_cons,List.formPerm_cons_cons,mul_apply] at ih ⊢
      rw [ih,← hj.map_swap]

namespace IsBoundary
variable {f : Perm D} {xs : List D} (h : IsBoundary f xs)
include h

lemma invariant {x : D} (hx : x ∈ xs) : f x ∈ xs := by
  rw [h.turn x hx]
  exact List.formPerm_apply_mem_of_mem hx

lemma iterate {x : D} (hx : x ∈ xs) (k : ℕ) :
    (f^k) x = (xs.formPerm^k) x := by
  have hk : ∀ i : ℕ, (xs.formPerm^i) x ∈ xs := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [pow_succ',mul_apply]
      exact List.formPerm_apply_mem_of_mem ih
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply,ih,h.turn _ (hk k),pow_succ',mul_apply]

lemma sameCycle {x y : D} (hx : x ∈ xs) (hy : y ∈ xs) : f.SameCycle x y := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
  have h0 : 0 < xs.length := by omega
  have hs : ∀ j (hj : j < xs.length), f.SameCycle xs[0] xs[j] := by
    intro j hj
    have he : (f^j) xs[0] = xs[j] := by
      rw [h.iterate (List.getElem_mem h0),List.formPerm_pow_apply_getElem _ h.nodup]
      simp only [Nat.zero_add,Nat.mod_eq_of_lt hj]
    exact he ▸ (SameCycle.rfl (f := f) (x := xs[0])).pow_right
  exact (hs i hi).symm.trans (hs j hj)

lemma mem_of_sameCycle {x y : D} (hx : x ∈ xs) (hxy : f.SameCycle x y) : y ∈ xs := by
  have hinv : ∀ z, f z ∈ xs ↔ z ∈ xs := by
    intro z
    constructor
    · intro hz
      have hh : xs.formPerm⁻¹ (f z) ∈ xs := by
        apply List.mem_of_formPerm_apply_mem
        simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hz
      have he := h.turn _ hh
      simp only [Perm.inv_def,Equiv.apply_symm_apply] at he
      have he' : xs.formPerm⁻¹ (f z) = z := f.injective he
      rwa [he'] at hh
    · exact h.invariant
  obtain ⟨k,rfl⟩ := hxy
  have hmap : ∀ z, decide (f z ∈ xs) = decide (z ∈ xs) := fun z => by simp only [hinv z]
  have he := semiconj_perm_zpow (t := (1 : Perm Bool)) (j := fun z => decide (z ∈ xs)) hmap k x
  simpa only [one_zpow,one_apply,show decide (x ∈ xs) = true from decide_eq_true hx,decide_eq_true_eq] using he

lemma map {E : Type*} [DecidableEq E] {g : Perm E} (j : D → E)
    (hj : Function.Injective j) (hc : ∀ x, j (f x) = g (j x)) :
    IsBoundary g (xs.map j) := by
  refine ⟨h.nodup.map hj,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [← hc,h.turn x hx,formPerm_map_apply j hj]

end IsBoundary
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PolygonSphere
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

variable {D B : Type*}

lemma card_quotient_of_classifier (s : Setoid D) (j : D → B)
    (h : ∀ x y, s x y ↔ j x = j y) (hs : Function.Surjective j) :
    Nat.card (Quotient s) = Nat.card B := by
  have he : s = Setoid.ker j := by ext x y; exact h x y
  rw [he]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective j hs)

lemma cycles_of_classifier [DecidableEq D] [Fintype D] [Fintype B]
    (f : Perm D) (j : D → B) (h : ∀ x y, f.SameCycle x y ↔ j x = j y)
    (hs : Function.Surjective j) : cycles f = Fintype.card B := by
  rw [cycles_eq_card_classes,card_quotient_of_classifier (SameCycle.setoid f) j h hs,Nat.card_eq_fintype_card]


end HyperbolicObstruction.PictureSwitch
end
end
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_WordPicture
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable {A : Type u}

def invLetter (a : A × Bool) : A × Bool := (a.1,!a.2)
@[simp] lemma invLetter_invLetter (a : A × Bool) : invLetter (invLetter a) = a := by
  rcases a with ⟨a,b⟩; cases b <;> rfl

end HyperbolicObstruction.WordPictures
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_WordPictureBase
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

lemma finRange_boundary (n : ℕ) : IsBoundary (finRotate n) (List.finRange n) := by
  refine ⟨List.nodup_finRange n,?_⟩
  intro x _
  let : NeZero n := x.neZero
  have hi : x.val < (List.finRange n).length := by simp
  have hh := List.formPerm_apply_getElem (List.finRange n) (List.nodup_finRange n) x.val hi
  simp only [List.length_finRange,List.getElem_finRange] at hh
  have he : (List.finRange n).formPerm x = ⟨(x.val+1)%n,Nat.mod_lt _ (NeZero.pos n)⟩ := hh
  rw [he,finRotate_apply]
  apply Fin.ext
  change (x.val + 1 % n) % n = (x.val + 1) % n
  exact Nat.add_mod_mod _ _ _

end HyperbolicObstruction.PictureSwitch

end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_WordPictureExist
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace IsBoundary
variable {D : Type*} [DecidableEq D] {f : Perm D} {xs : List D}
lemma rotate (h : IsBoundary f xs) (n : ℕ) : IsBoundary f (xs.rotate n) := by
  refine ⟨by simpa using h.nodup,?_⟩
  intro x hx
  rw [List.formPerm_rotate _ h.nodup]
  exact h.turn x (List.mem_rotate.mp hx)
end IsBoundary
end HyperbolicObstruction.PictureSwitch

end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_BoundaryRotation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]
lemma IsBoundary.rotate_append {p : Perm D} {l r : List D}
    (h : IsBoundary p (l++r)) : IsBoundary p (r++l) := by
  simpa only [List.rotate_append_length_eq] using h.rotate l.length

end HyperbolicObstruction.PictureSwitch

end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_ConeWalkTarget
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation
open PictureSwitch
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Actual non-top cells; these faces must not be split during macro surgery. -/
abbrev FrozenCell := FanTriangle n w ⊕ (Square n w ⊕ Six n d)

def frozenCell : FrozenCell n w d → Cell n w d
  | .inl f => .inl f
  | .inr e => .inr (.inr e)

def frozenBoundary : PolygonTarget.Boundary (FrozenCell n w d) (Dart n w) (Vertex n w) where
  size c := size n w d (frozenCell n w d c)
  positive cell := size_positive n w d (frozenCell n w d cell)
  label c := side n w d (frozenCell n w d c)
  start := start n w
  rev := rev n w
  inv := rev_rev n w
  closed cell := side_closed n w d (frozenCell n w d cell)

end HyperbolicObstruction.ConeSkeleton
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_FinitePolyhedron
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section


/-! Literal barycentric realizations of finite abstract complexes. No abstract
CW or homotopy replacement is used in the definitions. -/
noncomputable section
open scoped Topology
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V]

def simplex (s : Finset V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i, i ∉ s → x i = 0}

def carrierSet (K : AbstractSimplicialComplex V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ s ∈ K.faces, ∀ i, i ∉ s → x i = 0}

abbrev Carrier (K : AbstractSimplicialComplex V) := carrierSet K

lemma simplex_convex (s : Finset V) : Convex ℝ (simplex s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ←Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
  · intro i hi
    simp [hx.2.2 i hi, hy.2.2 i hi]

def vertex (K : AbstractSimplicialComplex V) (v : V) : Carrier K := by
  classical
  exact ⟨Pi.single v 1, by
    refine ⟨?_, ?_, {v}, K.singleton_mem v, ?_⟩
    · intro i
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · simp
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      simp [hi]⟩

lemma vertex_mem_simplex (K : AbstractSimplicialComplex V) {s : Finset V} {v : V} (hv : v ∈ s) :
    (vertex K v).val ∈ simplex s := by
  refine ⟨(vertex K v).property.1, (vertex K v).property.2.1, ?_⟩
  intro i hi
  have hne : i ≠ v := by rintro rfl; exact hi hv
  simp [vertex, hne]

lemma simplex_subset_carrier (K : AbstractSimplicialComplex V) {s : Finset V} (hs : s ∈ K.faces) :
    simplex s ⊆ carrierSet K :=
  fun _ hx => ⟨hx.1,hx.2.1,s,hs,hx.2.2⟩

end HyperbolicObstruction.FinitePolyhedron
end
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_FinitePolyhedronVoltage
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A literal flat principal covering of a barycentric polyhedron, obtained
from edge voltages satisfying exactly the two-dimensional face relations.
The topology is Mathlib's fiber-bundle gluing topology, not the product.
This construction does not assert that the cover is simply connected. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

/-- The open star of a vertex in the actual barycentric realization. -/
def openStar (v : V) : Set (Carrier K) := {x | 0 < x.val v}

lemma openStar_isOpen (v : V) : IsOpen (openStar K v) :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

lemma exists_positive (x : Carrier K) : ∃ v, 0 < x.val v := by
  by_contra! h
  have hz : ∀ v, x.val v = 0 := fun v => le_antisymm (h v) (x.property.1 v)
  have hh := x.property.2.1
  simp only [hz,Finset.sum_const_zero] at hh
  norm_num at hh

variable [DecidableEq V]

lemma face_of_positive (x : Carrier K) {s : Finset V} (hs : s.Nonempty)
    (hpos : ∀ v ∈ s, 0 < x.val v) : s ∈ K.faces := by
  obtain ⟨t,ht,hxt⟩ := x.property.2.2
  refine (K.isRelLowerSet_faces ht).2 ?_ hs
  intro v hv
  by_contra hn
  have hp := hpos v hv
  rw [hxt v hn] at hp
  exact lt_irrefl _ hp

lemma triangle_of_positive (x : Carrier K) {a b c : V}
    (ha : 0 < x.val a) (hb : 0 < x.val b) (hc : 0 < x.val c) :
    {a,b,c} ∈ K.faces := by
  apply face_of_positive K x (by simp)
  intro v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> assumption

variable (G : Type*) [Group G]

/-- An edge-voltage cocycle. Values off the edge set are immaterial. -/
structure Voltage where
  value : V → V → G
  self : ∀ v, value v v = 1
  triangle : ∀ a b c, {a,b,c} ∈ K.faces → value a b * value b c = value a c

namespace Voltage
variable {K G} (v : Voltage K G)

variable [TopologicalSpace G] [DiscreteTopology G]

/-- Charts retain the positive barycentric coordinate of their chosen vertex.
Multiplicative transition functions are locally constant, with the literal
triangular relation providing their cocycle identity. -/
def core : FiberBundleCore V (Carrier K) G where
  baseSet := openStar K
  isOpen_baseSet := openStar_isOpen K
  indexAt x := (exists_positive K x).choose
  mem_baseSet_at x := (exists_positive K x).choose_spec
  coordChange i j _ g := g * v.value i j
  coordChange_self i _ _ g := by rw [v.self,mul_one]
  continuousOn_coordChange i j :=
    ((continuous_of_discreteTopology : Continuous (fun g : G => g * v.value i j)).comp continuous_snd).continuousOn
  coordChange_comp i j k x hx g := by
    rw [mul_assoc,v.triangle i j k (triangle_of_positive K x hx.1.1 hx.1.2 hx.2)]

abbrev TotalSpace := v.core.TotalSpace
abbrev proj : v.TotalSpace → Carrier K := v.core.proj

end Voltage
end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_FinitePolyhedronPaths
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Canonical straight paths and the actual contractible open vertex stars.
There are no combinatorial-to-topological equivalences assumed here. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

/-- The affine path when its entire segment lies in the actual carrier. -/
def straight (x y : Carrier K) (h : segment ℝ x.val y.val ⊆ carrierSet K) : Path x y where
  toFun t := ⟨Path.segment x.val y.val t,h (Path.range_segment x.val y.val ▸ mem_range_self t)⟩
  continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.val y.val).source
  target' := Subtype.ext (Path.segment x.val y.val).target

omit [DecidableEq V] in
@[simp] lemma straight_val (x y : Carrier K) (h) (t) :
    (straight K x y h t).val = AffineMap.lineMap x.val y.val (t : ℝ) := rfl

omit [DecidableEq V] in
lemma straight_in_face {s : Finset V} (hs : s ∈ K.faces) (x y : Carrier K)
    (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) :
    segment ℝ x.val y.val ⊆ carrierSet K :=
  ((simplex_convex s).segment_subset hx hy).trans (simplex_subset_carrier K hs)

def facePath {s : Finset V} (hs : s ∈ K.faces) (x y : Carrier K)
    (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) : Path x y :=
  straight K x y (straight_in_face K hs x y hx hy)

def edgePath {a b : V} (h : {a,b} ∈ K.faces) : Path (vertex K a) (vertex K b) :=
  facePath K h _ _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp))

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_FinitePolyhedronEdgePaths
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Edge paths generate the actual path homotopy groupoid of a finite
barycentric realization. The proof uses the literal open stars, not an
unproved simplicial-approximation principle. -/
noncomputable section

open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

abbrev inFace (s : Finset V) : Set (Carrier K) := {x | x.val ∈ simplex s}

omit [DecidableEq V] in
lemma straight_mem_face {s : Finset V} {x y : Carrier K} (h)
    (hx : x ∈ inFace K s) (hy : y ∈ inFace K s) (t) : straight K x y h t ∈ inFace K s :=
  (simplex_convex s).segment_subset hx hy
    (Path.range_segment x.val y.val ▸ mem_range_self t)

/-- A genuine finite vertex edge path. -/
inductive EdgeChain : V → V → Type _
  | nil (a) : EdgeChain a a
  | cons {a b c} (edge : {a,b} ∈ K.faces) (tail : EdgeChain b c) : EdgeChain a c

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_EdgeChain
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

namespace EdgeChain
variable {K}

def path {a b : V} : EdgeChain K a b → Path (vertex K a) (vertex K b)
  | .nil _ => .refl _
  | .cons h p => (edgePath K h).trans p.path

abbrev pathClass {a b : V} (p : EdgeChain K a b) :
    Path.Homotopic.Quotient (vertex K a) (vertex K b) := .mk p.path

@[simp] lemma pathClass_nil (a : V) : pathClass (.nil a : EdgeChain K a a) = .refl _ := rfl
@[simp] lemma pathClass_cons {a b c : V} (h : {a,b} ∈ K.faces) (p : EdgeChain K b c) :
    pathClass (.cons h p) = (Path.Homotopic.Quotient.mk (edgePath K h)).trans p.pathClass := rfl

end EdgeChain

lemma vertex_in_openStar {a b : V} (h : vertex K a ∈ openStar K b) : a = b := by
  by_contra hn
  have he : b ≠ a := Ne.symm hn
  change 0 < (vertex K a).val b at h
  simp [vertex,he] at h

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PolygonBoundaryList
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C L V : Type*} (B : PolygonTarget.Boundary C L V)

def attachingWord (c : C) : List L := List.ofFn (B.label c)

end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureContact
attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {X : Type*} [Fintype X] (P : PictureMap X)
variable (selected raw : X → Prop) (hraw : ∀ x, raw (P.edge x) ↔ raw x)

abbrev InternalSide := {x : X // raw x ∧ selected x ∧ selected (P.edge x)}
def number (_P : PictureMap X) (x : X) : Fin (Fintype.card X) := Fintype.equivFin X x
abbrev Contact := {x : X // raw x ∧ selected x ∧ selected (P.edge x) ∧
  P.number x < P.number (P.edge x)}

def contactSide : P.Contact selected raw ⊕ P.Contact selected raw → P.InternalSide selected raw
  | .inl x => ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1⟩
  | .inr x => ⟨P.edge x.val,(hraw x.val).mpr x.property.1,x.property.2.2.1,by
      rw [P.edge_edge]; exact x.property.2.1⟩

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureDual
attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
namespace PictureMap
variable {D : Type*} (P : PictureMap D)

/-- Literal rotation-system duality: faces and vertices exchange, while
individual edge-side copies and their pairing are unchanged. -/
def dual : PictureMap D where
  face := P.vertex
  edge := P.edge
  edge_sq := P.edge_sq
  edge_ne := P.edge_ne

@[simp] lemma dual_edge : P.dual.edge = P.edge := rfl
@[simp] lemma dual_face : P.dual.face = P.vertex := rfl
@[simp] lemma dual_vertex : P.dual.vertex = P.face := by
  change (P.face * P.edge) * P.edge = P.face
  rw [mul_assoc,P.edge_sq,mul_one]
@[simp] lemma dual_dual : P.dual.dual = P := by
  cases P
  simp only [dual,vertex,mul_assoc]
  congr 1
  rename_i f e hs hn
  rw [hs,mul_one]

variable [Fintype D]

variable [DecidableEq D]

@[simp] lemma dual_euler : P.dual.euler = P.euler := by
  simp only [euler,dual_vertex,dual_face]
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_FiniteMassTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {A B : Type*} [Fintype A]

/-- Push a nonnegative mass along an actual finite map. -/
def pushMass (f : A → B) (weight : A → ℝ) (b : B) : ℝ :=
  ∑ a : A, if f a = b then weight a else 0

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PlanarEdgeOrdering
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] [Fintype D] in
lemma joins_append (s : Setoid D) (l r : List (D × D)) :
    joins s (l ++ r) = joins (joins s l) r := by
  induction l generalizing s with
  | nil => rfl
  | cons ab l ih => exact ih _

omit [Fintype D] in
lemma swaps_append (l r : List (D × D)) : swaps (l ++ r) = swaps l * swaps r := by
  simp only [swaps,List.map_append,List.prod_append]

/-- Equality in the Euler potential propagates to every initial segment.
It therefore rules out a hidden handle in every sub-pairing, not only in the
fully glued surface. -/
lemma potential_prefix_eq {p : Perm D} {s : Setoid D}
    (hp : SameCycle.setoid p ≤ s) (l r : List (D × D))
    (he : cycles (p * swaps (l ++ r)) - 2 * (Nat.card (Quotient (joins s (l ++ r))) : ℤ) =
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + (l ++ r).length) :
    cycles (p * swaps l) - 2 * (Nat.card (Quotient (joins s l)) : ℤ) =
      cycles p - 2 * (Nat.card (Quotient s) : ℤ) + l.length := by
  have h₁ := potential_list hp l
  have h₂ := potential_list (sameCycle_joins hp l) r
  rw [swaps_append,joins_append,← mul_assoc,List.length_append,Nat.cast_add] at he
  omega

namespace PictureMap
variable (M : PictureMap D)

lemma paired_joins (l : List (D × D)) (hl : swaps l = M.edge)
    (hpairs : ∀ ab ∈ l, M.edge ab.1 = ab.2) :
    joins (SameCycle.setoid M.vertex) l = M.components := by
  apply le_antisymm
  · apply joins_le _ _ _ M.vertex_le_components
    intro ab hab
    apply M.edge_le_components
    rw [← hpairs ab hab]
    exact SameCycle.rfl.apply_right
  · apply sup_le
    · exact le_joins _ _
    · have h₁ : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid M.vertex := by
        intro a b hab
        exact (hab.eq_of_left rfl).sameCycle M.vertex
      have h := sameCycle_joins h₁ l
      simpa only [one_mul,hl] using h

lemma paired_potential_eq (hG : M.GenusZero) (l : List (D × D))
    (hl : swaps l = M.edge) (hn : 2 * l.length = Fintype.card D)
    (hpairs : ∀ ab ∈ l, M.edge ab.1 = ab.2) :
    cycles (M.vertex * swaps l) -
      2 * (Nat.card (Quotient (joins (SameCycle.setoid M.vertex) l)) : ℤ) =
      cycles M.vertex - 2 * (Nat.card (Quotient (SameCycle.setoid M.vertex)) : ℤ) + l.length := by
  rw [M.paired_joins l hl hpairs,hl]
  have hv : M.vertex * M.edge = M.face := by rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rw [hv,← cycles_eq_card_classes]
  have he : M.euler = cycles M.vertex + cycles M.face - l.length := by
    rw [euler]
    omega
  change M.euler = _ at hG
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PlanarSubpairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma joins_pairing (p q : Perm D) (l : List (D × D)) (hl : swaps l = q)
    (hpairs : ∀ ab ∈ l, q ab.1 = ab.2) :
    joins (SameCycle.setoid p) l = SameCycle.setoid p ⊔ SameCycle.setoid q := by
  apply le_antisymm
  · apply joins_le _ _ _ le_sup_left
    intro ab hab
    apply (show SameCycle.setoid q ≤ SameCycle.setoid p ⊔ SameCycle.setoid q from le_sup_right)
    rw [← hpairs ab hab]; exact SameCycle.rfl.apply_right
  · apply sup_le (le_joins _ _)
    have h₁ : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid p := by
      intro a b hab; exact (hab.eq_of_left rfl).sameCycle p
    have h := sameCycle_joins h₁ l
    simpa only [one_mul,hl] using h

namespace PictureMap
variable (M : PictureMap D) (q : Perm D)
variable (hsub : ∀ x, q x = x ∨ q x = M.edge x)
include hsub

omit [DecidableEq D] [Fintype D] in
lemma subpairing_edge (x : D) : q (M.edge x) = M.edge (q x) := by
  rcases hsub x with hx | hx
  · rw [hx]
    rcases hsub (M.edge x) with he | he
    · exact he
    · rw [M.edge_edge] at he
      have hh := q.injective (he.trans hx.symm)
      exact False.elim (M.edge_ne x hh)
  · rw [hx,M.edge_edge]
    rcases hsub (M.edge x) with he | he
    · have hh := q.injective (hx.trans he.symm)
      exact False.elim ((M.edge_ne x) hh.symm)
    · simpa only [M.edge_edge] using he

omit [DecidableEq D] [Fintype D] in
lemma subpairing_sq : q * q = 1 := by
  ext x
  change q (q x) = x
  rcases hsub x with hx | hx
  · rw [hx,hx]
  · rw [hx,M.subpairing_edge q hsub x,hx,M.edge_edge]

omit [DecidableEq D] [Fintype D] in
lemma complement_subpairing (x : D) : (q * M.edge) x = x ∨ (q * M.edge) x = M.edge x := by
  rw [mul_apply,M.subpairing_edge q hsub x]
  rcases hsub x with hx | hx
  · exact Or.inr (congrArg M.edge hx)
  · exact Or.inl ((congrArg M.edge hx).trans (M.edge_edge x))

lemma complement_support : (q * M.edge).support = Finset.univ \ q.support := by
  ext x
  simp only [mem_support,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not]
  rw [mul_apply,M.subpairing_edge q hsub x]
  rcases hsub x with hx | hx
  · rw [hx]; exact ⟨fun _ => rfl,fun _ => M.edge_ne x⟩
  · rw [hx,M.edge_edge]
    simp only [ne_eq,not_true_eq_false]
    exact iff_of_false (fun h => h) (M.edge_ne x)

/-- Literal edge-subgraph planarity with retained vertex slots. Fixed points
of q are unpaired stubs, so support/2 counts ONLY remaining edges. This
Euler equation is proved for EVERY chosen subset of actual edges, and is the
subgraph input needed in a recursive planar separator construction. -/
theorem subpairing_euler (hG : M.GenusZero) :
    cycles M.vertex + cycles (M.vertex * q) - (q.support.card : ℤ) / 2 =
      2 * (Nat.card (Quotient (SameCycle.setoid M.vertex ⊔ SameCycle.setoid q)) : ℤ) := by
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs q (M.subpairing_sq q hsub)
  let r := q * M.edge
  have hrsub := M.complement_subpairing q hsub
  obtain ⟨t,ht,htn,htpairs⟩ := involution_pairs r (M.subpairing_sq r hrsub)
  have hsupp : q.support.card + r.support.card = Fintype.card D := by
    rw [show r.support = Finset.univ \ q.support from M.complement_support q hsub]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hh := Finset.card_le_card (Finset.subset_univ q.support)
    rw [Finset.card_univ] at hh
    omega
  have hprod : swaps (l ++ t) = M.edge := by
    rw [swaps_append,show swaps l = q from hl,show swaps t = r from ht]
    change q * (q * M.edge) = M.edge
    rw [← mul_assoc,M.subpairing_sq q hsub,one_mul]
  have hlen : 2 * (l ++ t).length = Fintype.card D := by
    rw [List.length_append]; omega
  have hact : ∀ ab ∈ l ++ t, M.edge ab.1 = ab.2 := by
    intro ab hab
    rcases List.mem_append.mp hab with hab | hab
    · obtain ⟨hne,he⟩ := hpairs ab hab
      rcases hsub ab.1 with hx | hx
      · exact False.elim (hne (hx.symm.trans he))
      · exact hx.symm.trans he
    · obtain ⟨hne,he⟩ := htpairs ab hab
      rcases hrsub ab.1 with hx | hx
      · exact False.elim (hne (hx.symm.trans he))
      · exact hx.symm.trans he
  have hfull := M.paired_potential_eq hG (l ++ t) hprod hlen hact
  have hp := potential_prefix_eq (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl l t hfull
  rw [joins_pairing M.vertex q l hl (fun ab hab => (hpairs ab hab).2),
    show swaps l = q from hl,← cycles_eq_card_classes] at hp
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PairingForest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}

/-- Kruskal's spanning forest, retaining literal paired-side indices. -/
def forestEdges (s : Setoid D) : List (D × D) → List (D × D)
  | [] => []
  | (a,b)::l => if s a b then forestEdges s l else (a,b)::forestEdges (glue s a b) l

lemma forestEdges_sublist (s : Setoid D) (l : List (D × D)) : (forestEdges s l).Sublist l := by
  induction l generalizing s with
  | nil => exact List.Sublist.refl _
  | cons ab l ih =>
    simp only [forestEdges]
    split_ifs
    · exact (ih s).cons _
    · exact (ih _).cons_cons _

lemma forestEdges_joins (s : Setoid D) (l : List (D × D)) :
    joins s (forestEdges s l) = joins s l := by
  induction l generalizing s with
  | nil => rfl
  | cons ab l ih =>
    simp only [forestEdges]
    split_ifs with h
    · rw [ih,joins,glue_eq_of_rel _ _ _ h]
    · exact ih _

variable [Fintype D]

lemma forestEdges_card (s : Setoid D) (l : List (D × D)) :
    (Nat.card (Quotient (joins s l)) : ℤ) + (forestEdges s l).length = Nat.card (Quotient s) := by
  induction l generalizing s with
  | nil => simp only [joins,forestEdges,List.length_nil,Nat.cast_zero,add_zero]
  | cons ab l ih =>
    simp only [forestEdges]
    split_ifs with h
    · rw [joins,glue_eq_of_rel _ _ _ h]; exact ih s
    · have hc := card_glue s ab.1 ab.2
      rw [ite_eq_right h] at hc
      have hh := ih (glue s ab.1 ab.2)
      simp only [joins,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega

variable [DecidableEq D]

lemma forestEdges_cycles (p : Perm D) (s : Setoid D) (hp : SameCycle.setoid p ≤ s)
    (l : List (D × D)) :
    cycles (p * swaps (forestEdges s l)) = cycles p - (forestEdges s l).length := by
  induction l generalizing p s with
  | nil => simp only [forestEdges,swaps,List.map_nil,List.prod_nil,mul_one,List.length_nil,Nat.cast_zero,sub_zero]
  | cons ab l ih =>
    simp only [forestEdges]
    split_ifs with h
    · exact ih p s hp
    · have hh := ih (p * swap ab.1 ab.2) (glue s ab.1 ab.2) (sameCycle_glue hp _ _)
      have hc := cycles_merge_right p (fun hab => h (hp hab))
      have he : swaps (ab :: forestEdges (glue s ab.1 ab.2) l) =
          swap ab.1 ab.2 * swaps (forestEdges (glue s ab.1 ab.2) l) := rfl
      rw [he,← mul_assoc,hh]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      omega

omit [DecidableEq D] in
lemma setoid_eq_of_card_eq {s t : Setoid D} (hle : s ≤ t)
    (hc : Nat.card (Quotient s) = Nat.card (Quotient t)) : s = t := by
  let f : Quotient s → Quotient t := Quotient.map id (fun _ _ h => hle h)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective y
    exact ⟨Quotient.mk s x,rfl⟩
  have hi : Function.Injective f := ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hf,hc⟩).1
  apply le_antisymm hle
  intro x y h
  exact Quotient.exact (hi (show f (Quotient.mk s x) = f (Quotient.mk s y) from Quotient.sound h))

namespace PictureMap
variable (M : PictureMap D)

omit [Fintype D] [DecidableEq D] in
lemma subpairing_mul (q r : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)
    (hr : ∀ x, r x = x ∨ r x = M.edge x) (x : D) :
    (q*r) x = x ∨ (q*r) x = M.edge x := by
  rw [mul_apply]
  rcases hr x with hx | hx
  · rw [hx]; exact hq x
  · rw [hx,M.subpairing_edge q hq x]
    rcases hq x with hy | hy
    · exact Or.inr (congrArg M.edge hy)
    · exact Or.inl ((congrArg M.edge hy).trans (M.edge_edge x))

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureUnderlyingGraph
attribute [-instance] _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D)

/-- The vertices of the actual rotation system, without collapsing darts or
parallel edge copies. Only the associated simple adjacency ignores loops. -/
abbrev GraphVertex := Quotient (SameCycle.setoid M.vertex)

def vertexClass (x : D) : M.GraphVertex := Quotient.mk _ x

omit [DecidableEq D] [Fintype D] in
lemma vertexClass_eq_iff (x y : D) :
    M.vertexClass x = M.vertexClass y ↔ M.vertex.SameCycle x y :=
  Quotient.eq

/-- The underlying simple graph used in the planar-separator argument.
Its adjacency is induced by real edge copies of the rotation system. -/
def underlyingGraph : SimpleGraph M.GraphVertex where
  Adj v w := v ≠ w ∧ ∃ x : D, M.vertexClass x = v ∧ M.vertexClass (M.edge x) = w
  symm := ⟨by
    rintro v w ⟨hne,x,hx,he⟩
    exact ⟨hne.symm,M.edge x,he,by rw [M.edge_edge]; exact hx⟩⟩
  loopless := ⟨by rintro v ⟨h,_⟩; exact h rfl⟩

def vertex_fiber_equiv (x : D) :
    {y : D // M.vertexClass y = M.vertexClass x} ≃ {y : D // M.vertex.SameCycle x y} :=
  Equiv.subtypeEquivRight fun y => (M.vertexClass_eq_iff y x).trans sameCycle_comm

omit [DecidableEq D] in
lemma components_le_underlying_reachable :
    M.components ≤ Setoid.comap M.vertexClass M.underlyingGraph.reachableSetoid := by
  apply sup_le
  · intro x y h
    change M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass y)
    rw [(M.vertexClass_eq_iff x y).mpr h]
  · apply sameCycle_le_of_apply
    intro x
    change M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass (M.edge x))
    by_cases h : M.vertexClass x = M.vertexClass (M.edge x)
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨h,x,rfl,rfl⟩

/-- Sending each rotation vertex to its true connected component. -/
def graphComponent : M.GraphVertex → Quotient M.components :=
  Quotient.map id (fun _ _ h => M.vertex_le_components h)

omit [DecidableEq D] [Fintype D] in
lemma graphComponent_adj {v w : M.GraphVertex} (h : M.underlyingGraph.Adj v w) :
    M.graphComponent v = M.graphComponent w := by
  obtain ⟨hne,x,rfl,rfl⟩ := h
  exact Quotient.sound (M.edge_le_components SameCycle.rfl.apply_right)

omit [DecidableEq D] [Fintype D] in
lemma graphComponent_reachable {v w : M.GraphVertex} (h : M.underlyingGraph.Reachable v w) :
    M.graphComponent v = M.graphComponent w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact (M.graphComponent_adj h).trans ih

omit [DecidableEq D] in
/-- Simple-graph reachability is exactly connectivity of the actual side
identifications, not an additional assumption about a planar drawing. -/
theorem underlying_reachable_iff (x y : D) :
    M.underlyingGraph.Reachable (M.vertexClass x) (M.vertexClass y) ↔ M.components x y := by
  constructor
  · intro h
    exact Quotient.exact (M.graphComponent_reachable h)
  · intro h; exact M.components_le_underlying_reachable h

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_SubpairingGraph
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_dual _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_edge _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_euler _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_face _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_vertex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [Fintype D] in
lemma swaps_fix_of_outside (l : List (D × D)) (x : D)
    (h : ∀ ab ∈ l, x ≠ ab.1 ∧ x ≠ ab.2) : swaps l x = x := by
  induction l with
  | nil => rfl
  | cons ab l ih =>
    change swap ab.1 ab.2 (swaps l x) = x
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    exact swap_apply_of_ne_of_ne (h ab List.mem_cons_self).1
      (h ab List.mem_cons_self).2

namespace PictureMap
variable (M : PictureMap D) (q : Perm D) (hq : q*q = 1)

def subpairingGraph : SimpleGraph M.GraphVertex where
  Adj v w := v ≠ w ∧ ∃ x : D, M.vertexClass x = v ∧ M.vertexClass (q x) = w
  symm := ⟨by
    rintro v w ⟨hne,x,hx,he⟩
    refine ⟨hne.symm,q x,he,?_⟩
    have hh : q (q x) = x := congrArg (fun p : Perm D => p x) hq
    rw [hh]; exact hx⟩
  loopless := ⟨by rintro v ⟨h,_⟩; exact h rfl⟩

omit [DecidableEq D] in
lemma subpairing_reachable (x y : D)
    (h : (SameCycle.setoid M.vertex ⊔ SameCycle.setoid q) x y) :
    (M.subpairingGraph q hq).Reachable (M.vertexClass x) (M.vertexClass y) := by
  have hle : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q ≤
      Setoid.comap M.vertexClass (M.subpairingGraph q hq).reachableSetoid := by
    apply sup_le
    · intro a b hab
      change (M.subpairingGraph q hq).Reachable (M.vertexClass a) (M.vertexClass b)
      rw [(M.vertexClass_eq_iff a b).mpr hab]
    · apply sameCycle_le_of_apply
      intro a
      change (M.subpairingGraph q hq).Reachable (M.vertexClass a) (M.vertexClass (q a))
      by_cases he : M.vertexClass a = M.vertexClass (q a)
      · rw [he]
      · exact SimpleGraph.Adj.reachable ⟨he,a,rfl,rfl⟩
  exact hle h

omit [DecidableEq D] in
lemma subpairing_connected [Nonempty D]
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤) :
    (M.subpairingGraph q hq).Connected := by
  have : Nonempty M.GraphVertex := ⟨M.vertexClass (Classical.arbitrary D)⟩
  apply SimpleGraph.Connected.mk
  intro v w
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective v
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective w
  apply M.subpairing_reachable q hq x y
  rw [hspan]; trivial

lemma subpairing_edge_card_le (l : List (D × D)) (hl : swaps l = q)
    (hpairs : ∀ ab ∈ l, q ab.1 = ab.2) :
    Nat.card (M.subpairingGraph q hq).edgeSet ≤ l.length := by
  classical
  let f : D × D → Sym2 M.GraphVertex := fun ab => s(M.vertexClass ab.1,M.vertexClass ab.2)
  have hsub : (M.subpairingGraph q hq).edgeFinset ⊆ l.toFinset.image f := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf v w =>
      have hadj : (M.subpairingGraph q hq).Adj v w := by simpa using he
      obtain ⟨hne,x,rfl,rfl⟩ := hadj
      have hqx : q x ≠ x := fun hh => hne (congrArg M.vertexClass hh.symm)
      have hex : ∃ ab ∈ l, x = ab.1 ∨ x = ab.2 := by
        by_contra h
        push Not at h
        exact hqx (hl ▸ swaps_fix_of_outside l x h)
      obtain ⟨ab,hab,ha | hb⟩ := hex
      · apply Finset.mem_image.mpr
        refine ⟨ab,List.mem_toFinset.mpr hab,?_⟩
        dsimp only [f]
        rw [ha,hpairs ab hab]
      · apply Finset.mem_image.mpr
        refine ⟨ab,List.mem_toFinset.mpr hab,?_⟩
        have hh : q ab.2 = ab.1 := by
          rw [← hpairs ab hab]
          exact congrArg (fun p : Perm D => p ab.1) hq
        dsimp only [f]
        rw [hb,hh,Sym2.eq_swap]
  calc
    Nat.card (M.subpairingGraph q hq).edgeSet = (M.subpairingGraph q hq).edgeFinset.card := by
      rw [Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]
    _ ≤ (l.toFinset.image f).card := Finset.card_le_card hsub
    _ ≤ l.toFinset.card := Finset.card_image_le
    _ ≤ l.length := List.toFinset_card_le l

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_SubpairingTree
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]

omit [DecidableEq D] [Fintype D] in
lemma card_quotient_top_one : Nat.card (Quotient (⊤ : Setoid D)) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound trivial
  · exact ⟨Quotient.mk _ (Classical.arbitrary D)⟩

namespace PictureMap
variable (M : PictureMap D)

/-- A literal one-boundary spanning subpairing of a connected genus-zero
map is a tree on the actual rotation vertices. This also rules out retained
loops and duplicate edges: the edge-count bound and connectivity force equality. -/
theorem subpairing_isTree (hG : M.GenusZero) (q : Perm D)
    (hsub : ∀ x, q x = x ∨ q x = M.edge x)
    (hspan : SameCycle.setoid M.vertex ⊔ SameCycle.setoid q = ⊤)
    (hboundary : cycles (M.vertex*q) = 1) :
    (M.subpairingGraph q (M.subpairing_sq q hsub)).IsTree := by
  have hconn := M.subpairing_connected q (M.subpairing_sq q hsub) hspan
  obtain ⟨l,hl,hn,hpairs⟩ := involution_pairs q (M.subpairing_sq q hsub)
  have hedge := M.subpairing_edge_card_le q (M.subpairing_sq q hsub) l hl
    (fun ab hab => (hpairs ab hab).2)
  have heuler := M.subpairing_euler q hsub hG
  rw [hspan,card_quotient_top_one,hboundary,cycles_eq_card_classes] at heuler
  change (Nat.card M.GraphVertex : ℤ) + 1 - (q.support.card : ℤ)/2 = 2 at heuler
  have hnZ : (q.support.card : ℤ) = 2*(l.length : ℤ) := by exact_mod_cast hn.symm
  have hdiv : (q.support.card : ℤ)/2 = (l.length : ℤ) := by
    rw [hnZ]
    omega
  rw [hdiv] at heuler
  have hv : Nat.card M.GraphVertex = l.length+1 := by
    have hh : (Nat.card M.GraphVertex : ℤ) = (l.length : ℤ)+1 := by linarith
    exact_mod_cast hh
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn,?_⟩
  have hlo := hconn.card_vert_le_card_edgeSet_add_one
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_SubpairingCopies
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
variable (M : PictureMap D) (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

abbrev RetainedContact := M.Contact (fun _ => True) (fun x => q x ≠ x)

def retainedContactEdge (a : M.RetainedContact q) : Sym2 M.GraphVertex :=
  s(M.vertexClass a.val, M.vertexClass (M.edge a.val))

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_TreeCentroid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset
variable {V : Type*} [Fintype V]

/-- The side of an oriented tree edge towards its second endpoint. -/
def treeBranch (G : SimpleGraph V) (v w : V) : Finset V :=
  Finset.univ.filter (fun x => G.dist x w < G.dist x v)

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_TreeHull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*} [DecidableEq V]

/-- Root closure is the exact property satisfied by a union of root paths.
It says every predecessor of a protected vertex is protected. -/
def RootClosed (G : SimpleGraph V) (root : V) (S : Set V) : Prop :=
  ∀ v ∈ S, ∀ w, G.Adj v w → G.dist root w < G.dist root v → w ∈ S

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_TreePathHull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*}

/-- The unique actual tree path; uniqueness is proved, not assumed by a
surrogate tree structure. The distance-minimizing library witness fixes it. -/
def rootedTreePath (G : SimpleGraph V) (hG : G.IsTree) (r a : V) : G.Walk r a :=
  (hG.connected.exists_path_of_dist r a).choose

variable [DecidableEq V]

/-- Union of the root paths to a finite collection of terminals. -/
def treePathHull (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) : Finset V :=
  A.biUnion (fun a => (rootedTreePath G hG r a).support.toFinset)

end HyperbolicObstruction.PlanarRecursion
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureCotreeColor
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

/-- The actual corners of a selected dual vertex (primal face). -/
def faceCorners (f : M.dual.GraphVertex) : Finset M.GraphVertex :=
  (Finset.univ.filter (fun x => M.dual.vertexClass x = f)).image M.vertexClass

variable (q : Perm D) (hq : ∀ x, q x = x ∨ q x = M.edge x)

def cotreeGraph : SimpleGraph M.dual.GraphVertex :=
  M.dual.subpairingGraph (q*M.edge) (M.subpairing_sq (q*M.edge) (M.complement_subpairing q hq))

/-- Colors are ACTUAL components of the complementary dual graph after
isolating one specified face; the face itself receives its isolated color. -/
def cotreeColor (f : M.dual.GraphVertex) (x : D) :
    ((M.cotreeGraph q hq).deleteIncidenceSet f).ConnectedComponent :=
  ((M.cotreeGraph q hq).deleteIncidenceSet f).connectedComponentMk (M.dual.vertexClass x)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureOutsideColor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

def vertexRepresentative (v : M.GraphVertex) : D := Quotient.out v
omit [DecidableEq D] [Fintype D] in
lemma vertexClass_representative (v : M.GraphVertex) :
    M.vertexClass (M.vertexRepresentative v) = v := Quotient.out_eq v

def vertexColor {C : Type*} (color : D → C) (v : M.GraphVertex) : C :=
  color (M.vertexRepresentative v)

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_GraphSubpairing
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_dual _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_edge _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_euler _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_face _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_vertex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
variable (M : PictureMap D)

/-- Retain all literal edge copies whose endpoints are adjacent in T.
Fixed darts are stubs; no parallel edge is silently identified. -/
def graphPairing (T : SimpleGraph M.GraphVertex) : Perm D :=
  Function.Involutive.toPerm (fun x => if T.Adj (M.vertexClass x) (M.vertexClass (M.edge x))
    then M.edge x else x) (by
    intro x
    by_cases h : T.Adj (M.vertexClass x) (M.vertexClass (M.edge x))
    · simp only [ite_eq_left h,M.edge_edge,ite_eq_left h.symm]
    · simp only [ite_eq_right h])

lemma graphPairing_apply (T : SimpleGraph M.GraphVertex) (x : D) :
    M.graphPairing T x = if T.Adj (M.vertexClass x) (M.vertexClass (M.edge x))
      then M.edge x else x := rfl

lemma graphPairing_sub (T : SimpleGraph M.GraphVertex) (x : D) :
    M.graphPairing T x = x ∨ M.graphPairing T x = M.edge x := by
  rw [M.graphPairing_apply]; split_ifs <;> simp

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureTriangulation
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_dual _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_edge _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_euler _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_face _root_.OAI.HyperbolicObstruction.PictureSwitch.PictureMap.dual_vertex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
namespace PictureMap
variable (M : PictureMap D)

/-- Three individually indexed sides for each old side: its old edge, and
two radii to the new center of the old face. This is literal face starring. -/
abbrev StarDart (D : Type*) := D ⊕ (D ⊕ D)

def starFace : Perm (StarDart D) where
  toFun := fun x => match x with
    | .inl x => .inr (.inl x)
    | .inr (.inl x) => .inr (.inr x)
    | .inr (.inr x) => .inl x
  invFun := fun x => match x with
    | .inl x => .inr (.inr x)
    | .inr (.inl x) => .inl x
    | .inr (.inr x) => .inr (.inl x)
  left_inv := by rintro (x | (x | x)) <;> rfl
  right_inv := by rintro (x | (x | x)) <;> rfl

def starEdgeFun : StarDart D → StarDart D
  | .inl x => .inl (M.edge x)
  | .inr (.inl x) => .inr (.inr (M.face x))
  | .inr (.inr x) => .inr (.inl (M.face⁻¹ x))

lemma starEdge_sq (x : StarDart D) : M.starEdgeFun (M.starEdgeFun x) = x := by
  rcases x with x | (x | x) <;> simp only [starEdgeFun,M.edge_edge,Perm.inv_def,
    Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def starEdge : Perm (StarDart D) where
  toFun := M.starEdgeFun
  invFun := M.starEdgeFun
  left_inv := M.starEdge_sq
  right_inv := M.starEdge_sq

/-- A triangular rotation system obtained by starring every face; old edge
copies are preserved, and each old face has a distinct new center. -/
def triangulation : PictureMap (StarDart D) where
  face := starFace
  edge := M.starEdge
  edge_sq := by ext x; exact M.starEdge_sq x
  edge_ne := by
    rintro (x | (x | x)) h
    · exact M.edge_ne x (Sum.inl.inj h)
    · exact Sum.inr_ne_inl (Sum.inr.inj h)
    · exact Sum.inl_ne_inr (Sum.inr.inj h)

@[simp] lemma triangulation_face_left (x : D) :
    M.triangulation.face (.inl x) = .inr (.inl x) := rfl
@[simp] lemma triangulation_face_middle (x : D) :
    M.triangulation.face (.inr (.inl x)) = .inr (.inr x) := rfl
@[simp] lemma triangulation_face_right (x : D) :
    M.triangulation.face (.inr (.inr x)) = .inl x := rfl
@[simp] lemma triangulation_vertex_left (x : D) :
    M.triangulation.vertex (.inl x) = .inr (.inl (M.edge x)) := rfl
@[simp] lemma triangulation_vertex_middle (x : D) :
    M.triangulation.vertex (.inr (.inl x)) = .inl (M.face x) := rfl
@[simp] lemma triangulation_vertex_right (x : D) :
    M.triangulation.vertex (.inr (.inr x)) = .inr (.inr (M.face⁻¹ x)) := rfl

def starIndex : StarDart D → D := Sum.elim id (Sum.elim id id)

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureTriangulationEuler
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable (M : PictureMap D)

omit [DecidableEq D] in
lemma star_vertex_lift : SameCycle.setoid M.vertex ≤
    Setoid.comap Sum.inl (SameCycle.setoid M.triangulation.vertex) := by
  apply sameCycle_le_of_apply
  intro x
  have h : M.triangulation.vertex.SameCycle (.inl x)
      (M.triangulation.vertex (M.triangulation.vertex (.inl x))) :=
    SameCycle.rfl.apply_right.apply_right
  rw [M.triangulation_vertex_left,M.triangulation_vertex_middle] at h
  exact h

omit [DecidableEq D] [Fintype D] in
lemma star_center_lift {x y : D} (h : M.face.SameCycle x y) :
    M.triangulation.vertex.SameCycle (.inr (.inr x)) (.inr (.inr y)) :=
  semiconj_perm_sameCycle (f := M.face⁻¹) (t := M.triangulation.vertex)
    (j := fun x => Sum.inr (Sum.inr x)) (fun _ => rfl) h.inv

/-- The new vertices are exactly the old vertices plus the separate centers
of the old faces. This retains all original vertex identifications. -/
def starVertexClass : StarDart D → M.GraphVertex ⊕ Quotient (SameCycle.setoid M.face)
  | .inl x => .inl (M.vertexClass x)
  | .inr (.inl x) => .inl (M.vertexClass (M.face x))
  | .inr (.inr x) => .inr (Quotient.mk _ x)

omit [DecidableEq D] [Fintype D] in
lemma starVertexClass_step (z : StarDart D) :
    M.starVertexClass (M.triangulation.vertex z) = M.starVertexClass z := by
  rcases z with z | (z | z)
  · change Sum.inl (M.vertexClass (M.vertex z)) = Sum.inl (M.vertexClass z)
    exact congrArg Sum.inl (Quotient.sound SameCycle.rfl.apply_left)
  · rfl
  · change Sum.inr (Quotient.mk (SameCycle.setoid M.face) (M.face⁻¹ z)) =
      Sum.inr (Quotient.mk (SameCycle.setoid M.face) z)
    exact congrArg Sum.inr (Quotient.sound SameCycle.rfl.symm_apply_left)

omit [DecidableEq D] in
lemma star_vertex_cycle (x y : StarDart D) :
    M.triangulation.vertex.SameCycle x y ↔ M.starVertexClass x = M.starVertexClass y := by
  constructor
  · intro h
    exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (M.GraphVertex ⊕ Quotient (SameCycle.setoid M.face))))
      (j := M.starVertexClass) M.starVertexClass_step h)
  · rcases x with x | (x | x) <;> rcases y with y | (y | y)
    · intro h; exact M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
    · intro h
      have hh := M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
      change M.triangulation.vertex.SameCycle (.inl x)
        (M.triangulation.vertex (.inr (.inl y))) at hh
      exact hh.of_apply_right
    · intro h; exact False.elim (Sum.inl_ne_inr h)
    · intro h
      have hh := M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
      change M.triangulation.vertex.SameCycle
        (M.triangulation.vertex (.inr (.inl x))) (.inl y) at hh
      exact hh.of_apply_left
    · intro h
      have hh := M.star_vertex_lift (Quotient.exact (Sum.inl.inj h))
      change M.triangulation.vertex.SameCycle
        (M.triangulation.vertex (.inr (.inl x)))
        (M.triangulation.vertex (.inr (.inl y))) at hh
      exact hh.of_apply_left.of_apply_right
    · intro h; exact False.elim (Sum.inl_ne_inr h)
    · intro h; exact False.elim (Sum.inr_ne_inl h)
    · intro h; exact False.elim (Sum.inr_ne_inl h)
    · intro h; exact M.star_center_lift (Quotient.exact (Sum.inr.inj h))

def starComponent (x : StarDart D) : Quotient M.components :=
  Quotient.mk M.components (starIndex x)

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureStarGraph
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D)

def starOldVertex : M.GraphVertex → M.triangulation.GraphVertex :=
  Quotient.map Sum.inl (fun _ _ h => M.star_vertex_lift h)

omit [DecidableEq D] in
lemma starOldVertex_injective : Function.Injective M.starOldVertex := by
  intro v w
  induction v using Quotient.inductionOn with | _ x =>
    induction w using Quotient.inductionOn with | _ y =>
      intro h
      have hh := (M.star_vertex_cycle (.inl x) (.inl y)).mp (Quotient.exact h)
      exact Sum.inl.inj hh

def starOldHom : M.underlyingGraph →g M.triangulation.underlyingGraph where
  toFun := M.starOldVertex
  map_rel' := by
    intro v w h
    obtain ⟨hne,x,rfl,rfl⟩ := h
    exact ⟨fun he => hne (M.starOldVertex_injective he),.inl x,rfl,rfl⟩

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureComponentGraph
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PictureMap
open Equiv Equiv.Perm PlanarRecursion SimpleGraph
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
variable (M : PictureMap D) (C : M.underlyingGraph.ConnectedComponent)

def componentDarts (x : D) : Prop := M.vertexClass x ∈ C.supp

omit [DecidableEq D] in
lemma componentDarts_face (x : D) : M.componentDarts C (M.face x) ↔ M.componentDarts C x := by
  have hh := ConnectedComponent.sound ((M.underlying_reachable_iff (M.face x) x).mpr
    (M.face_le_components SameCycle.rfl.apply_left))
  change M.underlyingGraph.connectedComponentMk (M.vertexClass (M.face x)) = C ↔
    M.underlyingGraph.connectedComponentMk (M.vertexClass x) = C
  rw [hh]

omit [DecidableEq D] in
lemma componentDarts_edge (x : D) : M.componentDarts C (M.edge x) ↔ M.componentDarts C x := by
  have hh := ConnectedComponent.sound ((M.underlying_reachable_iff (M.edge x) x).mpr
    (M.edge_le_components SameCycle.rfl.apply_left))
  change M.underlyingGraph.connectedComponentMk (M.vertexClass (M.edge x)) = C ↔
    M.underlyingGraph.connectedComponentMk (M.vertexClass x) = C
  rw [hh]

def componentPicture : PictureMap {x : D // M.componentDarts C x} :=
  M.restrict (M.componentDarts C) (M.componentDarts_face C) (M.componentDarts_edge C)

omit [DecidableEq D] in
lemma componentPicture_cycle (x y : {x : D // M.componentDarts C x}) :
    (M.componentPicture C).vertex.SameCycle x y ↔ M.vertex.SameCycle x.val y.val := by
  unfold componentPicture
  rw [M.restrict_vertex]
  exact sameCycle_subtypePerm_iff _ _ x y

instance componentDarts_nonempty : Nonempty {x : D // M.componentDarts C x} := by
  obtain ⟨v,hv⟩ := C.connected_toSimpleGraph.nonempty
  obtain ⟨x,hx⟩ := Quotient.exists_rep v
  change M.vertexClass x = v at hx
  exact ⟨⟨x,by change M.vertexClass x ∈ C.supp; rw [hx]; exact hv⟩⟩

/-- Original graph-component vertices are carried to the actual restricted
rotation system, using representatives only to define the quotient map. -/
def componentVertex (v : C.supp) : (M.componentPicture C).GraphVertex :=
  (M.componentPicture C).vertexClass ⟨M.vertexRepresentative v.val,by
    change M.vertexClass (M.vertexRepresentative v.val) ∈ C.supp
    rw [M.vertexClass_representative]
    exact v.property⟩

omit [DecidableEq D] in
lemma componentVertex_class (x : D) (hx : M.componentDarts C x) :
    M.componentVertex C ⟨M.vertexClass x,hx⟩ =
      (M.componentPicture C).vertexClass ⟨x,hx⟩ := by
  apply Quotient.sound
  apply (M.componentPicture_cycle C _ _).mpr
  exact Quotient.exact (M.vertexClass_representative (M.vertexClass x))

omit [DecidableEq D] in
lemma componentVertex_injective : Function.Injective (M.componentVertex C) := by
  intro v w h
  apply Subtype.ext
  have hh := (M.componentPicture_cycle C _ _).mp (Quotient.exact h)
  have he : M.vertexClass (M.vertexRepresentative v.val) =
      M.vertexClass (M.vertexRepresentative w.val) := Quotient.sound hh
  simpa only [M.vertexClass_representative] using he

def componentHom : C.toSimpleGraph →g (M.componentPicture C).underlyingGraph where
  toFun := M.componentVertex C
  map_rel' := by
    intro v w h
    obtain ⟨hne,x,hx,he⟩ := h
    have hxp : M.componentDarts C x := by change M.vertexClass x ∈ C.supp; rw [hx]; exact v.property
    have hep : M.componentDarts C (M.edge x) := by change M.vertexClass (M.edge x) ∈ C.supp; rw [he]; exact w.property
    have hxv : (⟨M.vertexClass x,hxp⟩ : C.supp) = v := Subtype.ext hx
    have hew : (⟨M.vertexClass (M.edge x),hep⟩ : C.supp) = w := Subtype.ext he
    refine ⟨fun hh => hne (congrArg Subtype.val (M.componentVertex_injective C hh)),⟨x,hxp⟩,?_,?_⟩
    · rw [← hxv,M.componentVertex_class]
    · rw [← hew,M.componentVertex_class]
      rfl

end HyperbolicObstruction.PictureSwitch.PictureMap
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_GraphWordFilling
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.GraphWordFilling
open SimpleGraph WordPictures
variable {V A : Type*} {G : SimpleGraph V}

def word (r : G.Dart → A × Bool) {u v : V} (p : G.Walk u v) : Word A := p.darts.map r
@[simp] lemma word_nil (r : G.Dart → A × Bool) (v : V) : word r (.nil : G.Walk v v) = [] := rfl
@[simp] lemma word_cons (r : G.Dart → A × Bool) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    word r (.cons h p) = r ⟨(u,v),h⟩ :: word r p := rfl
@[simp] lemma word_append (r : G.Dart → A × Bool) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : word r (p.append q) = word r p ++ word r q := by
  simp [word]
@[simp] lemma word_length (r : G.Dart → A × Bool) {u v : V} (p : G.Walk u v) :
    (word r p).length = p.length := by simp [word]

end HyperbolicObstruction.GraphWordFilling
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_FanRoute
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.CoreWordGraph
open IncidenceTemplate CoreGeometry SimpleGraph

def base (i : Fin 7) : Fin 11 := ⟨i.val,lt_trans i.isLt (by decide)⟩

end HyperbolicObstruction.CoreWordGraph
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_PictureLeaf
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma IsBoundary.cycles_eq_one {p : Perm D} {xs : List D}
    (h : IsBoundary p xs) (hall : ∀ x, x ∈ xs) (hne : xs ≠ []) : cycles p = 1 := by
  have hp : p = xs.formPerm := by ext x; exact h.turn x (hall x)
  have hf : xs.toFinset = Finset.univ := by ext x; simp [hall x]
  have hl : xs.length = Fintype.card D := by
    rw [← List.toFinset_card_of_nodup h.nodup,hf,Finset.card_univ]
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a s =>
    rw [hp,cycles,defect_list a s h.nodup]
    simp only [List.length_cons] at hl
    omega

end HyperbolicObstruction.PictureSwitch
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_LiftedBasis
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u v

/-- One (unoriented) elementary top triangle per actual macro edge. The finite
vertex numbering only chooses signs; it does not identify different edges. -/
abbrev MacroCell := {e : Sym2 MacroGraph.Vertex // e ∈ MacroGraph.graph.edgeSet}

def macroCell (e : MacroGraph.graph.Dart) : MacroCell := ⟨e.edge,e.edge_mem⟩
lemma macroCell_symm (e : MacroGraph.graph.Dart) : macroCell e.symm = macroCell e := by
  apply Subtype.ext
  exact e.edge_symm

def macroOrientation (e : MacroGraph.graph.Dart) : ℤ :=
  if Fintype.equivFin MacroGraph.Vertex e.fst < Fintype.equivFin MacroGraph.Vertex e.snd
    then 1 else -1

lemma macroOrientation_symm (e : MacroGraph.graph.Dart) :
    macroOrientation e.symm = -macroOrientation e := by
  have hne : Fintype.equivFin MacroGraph.Vertex e.fst ≠ Fintype.equivFin MacroGraph.Vertex e.snd :=
    fun h => e.fst_ne_snd ((Fintype.equivFin _).injective h)
  change (if Fintype.equivFin MacroGraph.Vertex e.snd < Fintype.equivFin MacroGraph.Vertex e.fst
    then (1:ℤ) else -1) = - (if Fintype.equivFin MacroGraph.Vertex e.fst <
      Fintype.equivFin MacroGraph.Vertex e.snd then 1 else -1)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]; norm_num

end HyperbolicObstruction.ConeSkeleton
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_ElementaryCone
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable

lemma macroCell_representative (c : MacroCell) :
    ∃ e : MacroGraph.graph.Dart, macroCell e = c ∧ macroOrientation e = 1 := by
  have h : ∃ e : MacroGraph.graph.Dart, macroCell e = c := by
    rcases c with ⟨c,hc⟩
    induction c using Sym2.inductionOn with
    | hf a b => exact ⟨⟨(a,b),hc⟩,rfl⟩
  obtain ⟨e,he⟩ := h
  by_cases ho : macroOrientation e = 1
  · exact ⟨e,he,ho⟩
  · refine ⟨e.symm,(macroCell_symm e).trans he,?_⟩
    rw [macroOrientation_symm]
    have hn : macroOrientation e = -1 := by
      have hh : macroOrientation e = 1 ∨ macroOrientation e = -1 := by
        unfold macroOrientation
        split_ifs <;> simp
      exact hh.resolve_left ho
    rw [hn]; norm_num

/-- A canonical positive orientation, with exactly ONE elementary triangle
per unoriented macro edge. No redundant simple-cycle disks are introduced. -/
def macroCellDart (c : MacroCell) : MacroGraph.graph.Dart := (macroCell_representative c).choose

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- The actual pre-compression finite incidence data:
old fan apices, separate top apices, every labelled radial edge, and elementary
triangles. This data is not claimed to be a constructed topological CW space. -/
abbrev ElementaryVertex := Vertex n w ⊕ Top n w
abbrev ElementaryEdge := Edge n w ⊕ (Top n w × MacroGraph.Vertex)
abbrev ElementaryDart := ElementaryEdge n w × Bool
abbrev ElementaryCell := (Top n w × MacroCell) ⊕ FrozenCell n w d

def elementaryOld (e : Dart n w) : ElementaryDart n w := (.inl e.1,e.2)
def elementaryRev (e : ElementaryDart n w) : ElementaryDart n w := (e.1,!e.2)
def elementaryStart : ElementaryDart n w → ElementaryVertex n w
  | (.inl e,b) => .inl (start n w (e,b))
  | (.inr a,true) => .inr a.1
  | (.inr a,false) => .inl (macroVertex n w a.1 a.2)

lemma elementaryRev_rev (e : ElementaryDart n w) :
    elementaryRev n w (elementaryRev n w e) = e := by
  rcases e with ⟨e,b⟩; cases b <;> rfl

/-- The three literal sides of a top cone triangle, including its two new
radial edges; arbitrary repeated OLD endpoints remain allowed. -/
def elementaryTriangle (a : Top n w) (e : MacroGraph.graph.Dart) : Fin 3 → ElementaryDart n w :=
  ![(.inr (a,e.fst),true), elementaryOld n w (macroStep n w a e.adj), (.inr (a,e.snd),false)]

lemma elementaryTriangle_closed (a : Top n w) (e : MacroGraph.graph.Dart) (i : Fin 3) :
    elementaryStart n w (elementaryTriangle n w a e (finRotate 3 i)) =
      elementaryStart n w (elementaryRev n w (elementaryTriangle n w a e i)) := by
  fin_cases i
  · change Sum.inl (start n w (macroStep n w a e.adj)) = Sum.inl (macroVertex n w a e.fst)
    exact congrArg Sum.inl (macroStep_start n w a e.adj)
  · change Sum.inl (macroVertex n w a e.snd) = Sum.inl (start n w (rev n w (macroStep n w a e.adj)))
    exact congrArg Sum.inl (macroStep_end n w a e.adj).symm
  · rfl

def elementarySize : ElementaryCell n w d → ℕ
  | .inl _ => 3
  | .inr a => (frozenBoundary n w d).size a

def elementarySide : (a : ElementaryCell n w d) → Fin (elementarySize n w d a) → ElementaryDart n w
  | .inl a => elementaryTriangle n w a.1 (macroCellDart a.2)
  | .inr a => fun i => elementaryOld n w ((frozenBoundary n w d).label a i)

/-- Full boundary certificate for the actual elementary two-cells. -/
def elementaryBoundary : PolygonTarget.Boundary (ElementaryCell n w d) (ElementaryDart n w)
    (ElementaryVertex n w) where
  size := elementarySize n w d
  positive := by rintro (a|a); exact Nat.zero_lt_succ _; exact (frozenBoundary n w d).positive a
  label := elementarySide n w d
  start := elementaryStart n w
  rev := elementaryRev n w
  inv := elementaryRev_rev n w
  closed := by
    rintro (a|a) i
    · exact elementaryTriangle_closed n w a.1 (macroCellDart a.2) i
    · exact congrArg Sum.inl ((frozenBoundary n w d).closed a i)

end HyperbolicObstruction.ConeSkeleton
end
end

end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_FinitePolygonModel
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A finite simplicial model of a literal finite polygon incidence system.
All edges are split three times, and every boundary occurrence has its own
collar vertex. Thus loops, repeated boundary vertices and parallel edges are
not silently identified. The carrier/homotopy comparison is a later theorem. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel
open FinitePolyhedron

structure Data (V E C : Type*) where
  size : C → ℕ
  positive : ∀ c, 0 < size c
  start : E × Bool → V
  side : (c : C) → Fin (size c) → E × Bool
  closed : ∀ c i, start (side c (finRotate (size c) i)) =
    start ((side c i).1, !(side c i).2)

namespace Data
variable {V E C : Type*}
variable (P : Data V E C)

abbrev Position := (c : C) × (Fin (P.size c) × Fin 3)
abbrev GraphVertex := V ⊕ (E × Bool)
abbrev Vertex := GraphVertex (V := V) (E := E) ⊕ (C ⊕ P.Position)

abbrev graph (v : GraphVertex (V := V) (E := E)) : P.Vertex := .inl v
abbrev old (v : V) : P.Vertex := P.graph (.inl v)
abbrev mid (e : E) (b : Bool) : P.Vertex := P.graph (.inr (e,b))
abbrev apex (c : C) : P.Vertex := .inr (.inl c)
abbrev outer (q : P.Position) : P.Vertex := .inr (.inr q)

def next (q : P.Position) : P.Position :=
  ⟨q.1, if h : q.2.2.val = 2 then (finRotate (P.size q.1) q.2.1,0)
    else (q.2.1,⟨q.2.2.val+1,by omega⟩)⟩

/-- Start of one of the three subdivided segments of a signed old edge. -/
def dartStart (e : E × Bool) (j : Fin 3) : P.Vertex :=
  if j.val = 0 then P.old (P.start e)
  else if j.val = 1 then P.mid e.1 e.2 else P.mid e.1 (!e.2)

def base (q : P.Position) : P.Vertex := P.dartStart (P.side q.1 q.2.1) q.2.2

variable [DecidableEq V] [DecidableEq E] [DecidableEq C]

/-- The three positive graph segments. -/
def graphFace (e : E) (j : Fin 3) : Finset P.Vertex :=
  if j.val = 0 then {P.old (P.start (e,true)),P.mid e true}
  else if j.val = 1 then {P.mid e true,P.mid e false}
  else {P.mid e false,P.old (P.start (e,false))}

/-- Two simplices in each mapping-cylinder rectangle and one cap simplex. -/
def collarFace (q : P.Position) (j : Fin 3) : Finset P.Vertex :=
  if j.val = 0 then {P.outer q,P.base q,P.base (P.next q)}
  else if j.val = 1 then {P.outer q,P.outer (P.next q),P.base (P.next q)}
  else {P.outer q,P.outer (P.next q),P.apex q.1}

abbrev Facet := (E × Fin 3) ⊕ (P.Position × Fin 3)
def facet : P.Facet → Finset P.Vertex
  | .inl e => P.graphFace e.1 e.2
  | .inr q => P.collarFace q.1 q.2

def complex : AbstractSimplicialComplex P.Vertex where
  faces := {s | s.Nonempty ∧ (s.card ≤ 1 ∨ ∃ f : P.Facet, s ⊆ P.facet f)}
  isRelLowerSet_faces := by
    rintro s ⟨hs,h⟩
    refine ⟨hs,fun t hts ht => ⟨ht,?_⟩⟩
    rcases h with h|⟨f,hf⟩
    · exact Or.inl ((Finset.card_le_card hts).trans h)
    · exact Or.inr ⟨f,hts.trans hf⟩
  singleton_mem := fun v => ⟨Finset.singleton_nonempty v,Or.inl (by simp)⟩

lemma edge_of_facet (f : P.Facet) {a b : P.Vertex} (ha : a ∈ P.facet f) (hb : b ∈ P.facet f) :
    {a,b} ∈ P.complex.faces := by
  refine ⟨by simp,Or.inr ⟨f,?_⟩⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl <;> assumption

end Data
end HyperbolicObstruction.FinitePolygonModel
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_FinitePolyhedronDeck
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.FinitePolyhedron.EdgeChain.pathClass_cons _root_.OAI.HyperbolicObstruction.FinitePolyhedron.EdgeChain.pathClass_nil _root_.OAI.HyperbolicObstruction.FinitePolyhedron.straight_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The literal voltage cover has a free transitive deck action. This supplies
an actual quotient covering to Mathlib's monodromy theorems. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def coordinate (e : v.TotalSpace) : G := e.snd

lemma totalSpace_ext {e f : v.TotalSpace} (h₁ : e.proj = f.proj)
    (h₂ : v.coordinate e = v.coordinate f) : e = f := by
  cases e with | mk a g =>
  cases f with | mk b h =>
  dsimp at h₁
  subst b
  congr

instance deckAction : MulAction G v.TotalSpace where
  smul g e := ⟨e.proj,g * v.coordinate e⟩
  one_smul e := v.totalSpace_ext rfl (one_mul (v.coordinate e))
  mul_smul g h e := v.totalSpace_ext rfl (mul_assoc g h (v.coordinate e))

@[simp] lemma deck_proj (g : G) (e : v.TotalSpace) : v.proj (g • e) = v.proj e := rfl
@[simp] lemma deck_coordinate (g : G) (e : v.TotalSpace) :
    v.coordinate (g • e) = g * v.coordinate e := rfl

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_FinitePolyhedronMonodromy
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual path-homotopy invariance of edge voltages, obtained from the
constructed covering and its literal charts. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def inChart (a : V) (x : Carrier K) (g : G) : v.TotalSpace :=
  (v.core.localTriv a).toOpenPartialHomeomorph.symm (x,g)

@[simp] lemma inChart_proj (a : V) (x : Carrier K) (g : G) :
    v.proj (v.inChart a x g) = x := rfl

@[simp] lemma inChart_coordinate (a : V) (x : Carrier K) (g : G) :
    v.coordinate (v.inChart a x g) = g * v.value a (v.core.indexAt x) := rfl

def vertexFiber (a : V) (g : G) : v.proj ⁻¹' {vertex K a} :=
  ⟨⟨vertex K a,g⟩,rfl⟩

lemma indexAt_vertex (a : V) : v.core.indexAt (vertex K a) = a :=
  (vertex_in_openStar K (v.core.mem_baseSet_at (vertex K a))).symm

namespace EdgeChain
variable {v} {a b : V}
def eval (v : Voltage K G) {a b : V} (p : FinitePolyhedron.EdgeChain K a b) : G := by
  induction p with
  | nil _ => exact 1
  | @cons a b c h q ih => exact v.value a b * ih

omit [Fintype V] [TopologicalSpace G] [DiscreteTopology G] in
@[simp] lemma eval_nil (a : V) : eval v (.nil a) = 1 := rfl
omit [Fintype V] [TopologicalSpace G] [DiscreteTopology G] in
@[simp] lemma eval_cons {a b c : V} (h : {a,b} ∈ K.faces) (q : FinitePolyhedron.EdgeChain K b c) :
    eval v (.cons h q) = v.value a b * eval v q := rfl

end EdgeChain

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_FinitePolyhedronPathAlgebra
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The triangle relations and rooted path groupoid calculations in the
actual realization. -/
noncomputable section

open Set
attribute [local instance] Classical.propDecidable
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

@[simp] lemma edgePath_self (a : V) (h : {a,a} ∈ K.faces) :
    edgePath K h = Path.refl (vertex K a) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  exact AffineMap.lineMap_same_apply _ _

end HyperbolicObstruction.FinitePolyhedron
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_VoltageClosedCells
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.HyperbolicObstruction.FinitePolyhedron.edgePath_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Closed simplices in the actual voltage cover. The extended chart formula is
continuous even when its anchor coordinate is zero, by the triangle cocycle. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

instance totalSpace_t2 : T2Space v.TotalSpace := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro e f hne
  by_cases hp : v.proj e = v.proj f
  · let j := v.core.indexAt e.proj
    let t := v.core.localTriv j
    have he : e ∈ t.source := t.mem_source.mpr (v.core.mem_baseSet_at e.proj)
    have hf : f ∈ t.source := t.mem_source.mpr (by
      change v.proj f ∈ openStar K j
      rw [←hp]
      exact v.core.mem_baseSet_at e.proj)
    have hn : t e ≠ t f := fun h => hne (t.injOn he hf h)
    exact (t.continuousAt he).disjoint (disjoint_nhds_nhds.mpr hn) (t.continuousAt hf)
  · exact v.core.continuous_proj.continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hp) v.core.continuous_proj.continuousAt

def closedFace (s : Finset V) : Set (Carrier K) := {x | x.val ∈ simplex s}

lemma member_of_positive {s : Finset V} (x : closedFace (K := K) s) {a : V}
    (ha : 0 < x.val.val a) : a ∈ s := by
  by_contra hn
  have hz := x.property.2.2 a hn
  exact (ne_of_gt ha) hz

lemma inChart_change_face {s : Finset V} (hs : s ∈ K.faces)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (x : closedFace (K := K) s) (g : G) :
    v.inChart b x.val (g * v.value a b) = v.inChart a x.val g := by
  apply v.totalSpace_ext
  · rfl
  simp only [inChart_coordinate,mul_assoc]
  congr 1
  apply v.triangle
  apply (K.isRelLowerSet_faces hs).2 _ (by simp)
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact member_of_positive x (v.core.mem_baseSet_at x.val)

lemma inChart_continuous_face {s : Finset V} (hs : s ∈ K.faces)
    {a : V} (ha : a ∈ s) (g : G) :
    Continuous (fun x : closedFace (K := K) s => v.inChart a x.val g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let j := v.core.indexAt x.val
  have hx : x.val ∈ openStar K j := v.core.mem_baseSet_at x.val
  have hj : j ∈ s := member_of_positive x hx
  have he : (fun z : closedFace (K := K) s => v.inChart a z.val g) =
      fun z => v.inChart j z.val (g * v.value a j) := by
    funext z
    exact (v.inChart_change_face hs ha hj z g).symm
  rw [he]
  apply ((v.core.localTriv j).toOpenPartialHomeomorph.continuousAt_symm ?_).comp
    (continuousAt_subtype_val.prodMk continuousAt_const)
  exact (v.core.localTriv j).mem_target.mpr hx

def faceLift {s : Finset V} (hs : s ∈ K.faces) {a : V} (ha : a ∈ s) (g : G) :
    C(closedFace (K := K) s,v.TotalSpace) :=
  ⟨fun x => v.inChart a x.val g,v.inChart_continuous_face hs ha g⟩

@[simp] lemma faceLift_proj {s : Finset V} (hs : s ∈ K.faces) {a : V}
    (ha : a ∈ s) (g : G) (x : closedFace (K := K) s) :
    v.proj (v.faceLift hs ha g x) = x.val := rfl

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_VoltageEdges
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Literal oriented edges and triangles of the genuine voltage cover. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def vertexLift (a : V) (g : G) : v.TotalSpace := (v.vertexFiber a g).val
@[simp] lemma vertexLift_proj (a : V) (g : G) : v.proj (v.vertexLift a g) = vertex K a := rfl
@[simp] lemma vertexLift_coordinate (a : V) (g : G) : v.coordinate (v.vertexLift a g) = g := rfl
lemma inChart_vertex (a b : V) (g : G) :
    v.inChart a (vertex K b) g = v.vertexLift b (g * v.value a b) := by
  apply v.totalSpace_ext
  · rfl
  · simp [indexAt_vertex]

variable {v}
def edgePoint {a b : V} (h : {a,b} ∈ K.faces) : C(I,closedFace (K := K) {a,b}) where
  toFun t := ⟨edgePath K h t,
    straight_mem_face K (straight_in_face K h _ _ (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp))) (vertex_mem_simplex K (by simp)) (vertex_mem_simplex K (by simp)) t⟩
  continuous_toFun := (edgePath K h).continuous.subtype_mk _
variable (v)

def edgeLift {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    Path (v.vertexLift a g) (v.vertexLift b (g * v.value a b)) where
  toFun t := v.faceLift h (a:=a) (by simp) g (edgePoint h t)
  continuous_toFun := (v.faceLift h (a:=a) (by simp) g).continuous.comp (edgePoint h).continuous
  source' := by
    change v.inChart a (edgePath K h 0) g = _
    rw [Path.source,inChart_vertex,v.self,mul_one]
  target' := by
    change v.inChart a (edgePath K h 1) g = _
    rw [Path.target,inChart_vertex]

@[simp] lemma edgeLift_proj {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.proj (v.edgeLift h g t) = edgePath K h t := rfl
@[simp] lemma edgeLift_apply {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeLift h g t = v.inChart a (edgePath K h t) g := rfl

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI
end

section
-- module Solutions.OAIQ683EF.HyperbolicGroups_IndexedFillingValue
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace HyperbolicObstruction

/-! The integral filling value of a literal nullword. This is a consequence
of constructed disks and sphere vanishing, not a replacement hypothesis. -/

/-! Literal walks in a signed incidence graph, with componentwise root paths.
No connectedness or universal-cover assertion is assumed. -/

/-! A literal disk-chain left inverse for the integral cell boundary. The
rooted-edge construction avoids assuming an arbitrary-cycle sphere producer. -/

/-! Subdivision of permutation cycles, with exact orbit-count preservation. -/
namespace PictureSwitch

/-! Literal radial triangulation of the free polygon faces of a finite map.
This section concerns genuine permutations; no topological genus assertion is
included in the input. -/
section
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

lemma cycles_equiv (f : Perm D) (g : Perm E) (e : D ≃ E)
    (h : ∀ x, e (f x) = g (e x)) : cycles f = cycles g := by
  have hs : ∀ x, e.symm (g x) = f (e.symm x) := by
    intro x
    apply e.injective
    simp only [apply_symm_apply,h]
  let q : Quotient (SameCycle.setoid f) ≃ Quotient (SameCycle.setoid g) := {
    toFun := Quotient.map e (fun _ _ => semiconj_perm_sameCycle h)
    invFun := Quotient.map e.symm (fun _ _ => semiconj_perm_sameCycle hs)
    left_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,symm_apply_apply]
    right_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,apply_symm_apply] }
  rw [cycles_eq_card_classes,cycles_eq_card_classes]
  exact_mod_cast Nat.card_congr q

end

section
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
namespace PictureMap
variable (M : PictureMap D) (N : PictureMap E) (e : D ≃ E)
  (hf : ∀ x, e (M.face x) = N.face (e x)) (he : ∀ x, e (M.edge x) = N.edge (e x))

include hf he

lemma euler_equiv : M.euler = N.euler := by
  have hv : ∀ x, e (M.vertex x) = N.vertex (e x) := by
    intro x; simp only [vertex,mul_apply,hf,he]
  rw [euler,euler,cycles_equiv M.vertex N.vertex e hv,cycles_equiv M.face N.face e hf,
    Fintype.card_congr e]

omit [DecidableEq D] [DecidableEq E] in
lemma components_equiv (x y : D) : M.components x y ↔ N.components (e x) (e y) := by
  have h₁ : M.components ≤ N.components.comap e := by
    apply M.components_le
    · intro x; change N.components (e x) (e (M.face x)); rw [hf]
      exact N.face_le_components SameCycle.rfl.apply_right
    · intro x; change N.components (e x) (e (M.edge x)); rw [he]
      exact N.edge_le_components SameCycle.rfl.apply_right
  have hf' : ∀ x, e.symm (N.face x) = M.face (e.symm x) := by
    intro x; apply e.injective; simp only [apply_symm_apply,hf]
  have he' : ∀ x, e.symm (N.edge x) = M.edge (e.symm x) := by
    intro x; apply e.injective; simp only [apply_symm_apply,he]
  have h₂ : N.components ≤ M.components.comap e.symm := by
    apply N.components_le
    · intro x; change M.components (e.symm x) (e.symm (N.face x)); rw [hf']
      exact M.face_le_components SameCycle.rfl.apply_right
    · intro x; change M.components (e.symm x) (e.symm (N.edge x)); rw [he']
      exact M.edge_le_components SameCycle.rfl.apply_right
  exact ⟨fun h => h₁ h,fun h => by simpa only [Setoid.comap_rel,symm_apply_apply] using h₂ h⟩

omit [DecidableEq D] [DecidableEq E] in
lemma components_card_equiv : Nat.card (Quotient M.components) = Nat.card (Quotient N.components) := by
  let q : Quotient M.components ≃ Quotient N.components := {
    toFun := Quotient.map e (fun _ _ h => (components_equiv M N e hf he _ _).mp h)
    invFun := Quotient.map e.symm (by
      intro x y h
      apply (components_equiv M N e hf he _ _).mpr
      simpa only [apply_symm_apply] using h)
    left_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,symm_apply_apply]
    right_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,apply_symm_apply] }
  exact Nat.card_congr q

lemma genusZero_equiv : M.GenusZero ↔ N.GenusZero := by
  simp only [GenusZero,euler_equiv M N e hf he,components_card_equiv M N e hf he]

end PictureMap
end

/-! Exact contraction of radial triangle stars. -/
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
end PictureSwitch

/-! Local elementary triangle incidence induces the exact radial contraction. -/

/-! Lifting actual word homotopies to the voltage cover, with the negative
orientation based at the positive lift's initial endpoint. -/
namespace VoltageWords

section
open HyperbolicObstruction.WordPictures
variable {A G : Type*} [Group G]

@[simp] lemma invRev_singleton (e : A × Bool) : FreeGroup.invRev [e] = [invLetter e] := rfl

def voltage (v : A → G) (e : A × Bool) : G := if e.2 then v e.1 else (v e.1)⁻¹

def total (v : A → G) (w : Word A) : G := (w.map (voltage v)).prod

@[simp] lemma voltage_inv (v : A → G) (e : A × Bool) :
    voltage v (invLetter e) = (voltage v e)⁻¹ := by
  rcases e with ⟨a,b⟩; cases b <;> simp [voltage,invLetter]

@[simp] lemma total_nil (v : A → G) : total v [] = 1 := rfl
@[simp] lemma total_cons (v : A → G) (e : A × Bool) (w : Word A) :
    total v (e::w) = voltage v e * total v w := rfl
@[simp] lemma total_append (v : A → G) (w z : Word A) :
    total v (w++z) = total v w * total v z := by simp [total]

@[simp] lemma total_inv (v : A → G) (w : Word A) :
    total v (FreeGroup.invRev w) = (total v w)⁻¹ := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [FreeGroup.invRev_cons,total_append,ih]
    change (total v w)⁻¹ * (voltage v (invLetter e) * 1) = _
    simp only [voltage_inv,mul_one,total_cons,mul_inv_rev]

def liftLetter (v : A → G) (g : G) (e : A × Bool) : (G × A) × Bool :=
  if e.2 then ((g,e.1),true) else ((g * voltage v e,e.1),false)

@[simp] lemma liftLetter_inv (v : A → G) (g : G) (e : A × Bool) :
    liftLetter v (g * voltage v e) (invLetter e) = invLetter (liftLetter v g e) := by
  rcases e with ⟨a,b⟩; cases b <;> simp [liftLetter,voltage,invLetter]

def liftWord (v : A → G) (g : G) : Word A → Word (G × A)
  | [] => []
  | e::w => liftLetter v g e :: liftWord v (g * voltage v e) w

@[simp] lemma liftWord_nil (v : A → G) (g : G) : liftWord v g [] = [] := rfl
@[simp] lemma liftWord_cons (v : A → G) (g : G) (e : A × Bool) (w : Word A) :
    liftWord v g (e::w) = liftLetter v g e :: liftWord v (g * voltage v e) w := rfl

end

open HyperbolicObstruction.WordPictures HyperbolicObstruction.PictureSwitch

end VoltageWords

/-!
The actual elementary triangles imply the compressed cone polygon equations.
Unlike the redundant polygon bouquet, this presentation retains exactly the
elementary indexed top triangles.
-/

section
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {H : Type*} [_root_.Group H] (c : ElementaryDart n w → H)
  (hc : ∀ e, c (elementaryRev n w e) = (c e)⁻¹)
  (hcell : ∀ a : ElementaryCell n w d,
    (List.ofFn (fun i => c (elementarySide n w d a i))).prod = 1)

/-- The literal edge-bouquet presentation of the elementary cells. -/
abbrev ElementaryPolygonGroup := PresentedGroup
  (FreeGroup.mk '' Set.range (elementaryBoundary n w d).attachingWord)

def elementaryPolygonValue (e : ElementaryDart n w) : ElementaryPolygonGroup n w d :=
  PresentedGroup.mk _ (FreeGroup.mk [e])

end ConeSkeleton
end

namespace ConeSkeleton

open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch SimpleGraph
attribute [local instance] Classical.propDecidable

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

abbrev elementaryOldValue (e : Dart n w) : ElementaryPolygonGroup n w d :=
  elementaryPolygonValue n w d (elementaryOld n w e)

lemma base_fanVertex (i : Fin 7) : IsFanVertex i (.inl (CoreWordGraph.base i)) := by
  have hh : ∀ i : Fin 7, IsFanVertex i (.inl (CoreWordGraph.base i)) := by decide
  exact hh i

def fanBase (i : Fin 7) : FanVertex i := ⟨.inl (CoreWordGraph.base i),base_fanVertex i⟩

/-- The gauge at an old apex is its literal radial edge to the fixed fan base.
The bouquet vertex has gauge one. -/
def oldGauge : Vertex n w → ElementaryPolygonGroup n w d
  | .inl _ => 1
  | .inr f => elementaryOldValue n w d (.inr ⟨f,fanBase f.val.1⟩,true)

/-- The gauge at a top apex is based at the fixed macro root. -/
def elementaryGauge : ElementaryVertex n w → ElementaryPolygonGroup n w d
  | .inl v => oldGauge n w d v
  | .inr a => elementaryPolygonValue n w d (.inr (a,MacroGraph.point 0),true) *
      oldGauge n w d (macroVertex n w a (MacroGraph.point 0))

end ConeSkeleton

/-! Actual genus-zero disks for every closed elementary loop in the original
letter voltage cover. No cycle-representation or asphericity hypothesis. -/

/-! No reselection: the same final arrays already have the precise uniform
lifted-picture estimate. Apply the new disk-chain left inverse to those arrays. -/

/-! The actual elementary incidence data now defines an actual finite
barycentric polyhedron. This file proves compactness and connectivity only;
no CW-universal-cover comparison is smuggled in as a structure field. -/

namespace ConeSkeleton
open CoreGeometry IncidenceTemplate LetterPresentation FinitePolyhedron
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
attribute [local instance] Classical.propDecidable
local instance instDecidableEqElementaryVertex : DecidableEq (ElementaryVertex n w) := Classical.decEq _
local instance instDecidableEqElementaryEdge : DecidableEq (ElementaryEdge n w) := Classical.decEq _
local instance instDecidableEqElementaryCell : DecidableEq (ElementaryCell n w d) := Classical.decEq _

def elementaryPolygonData : FinitePolygonModel.Data
    (ElementaryVertex n w) (ElementaryEdge n w) (ElementaryCell n w d) where
  size := elementarySize n w d
  positive := (elementaryBoundary n w d).positive
  side := elementarySide n w d
  start := elementaryStart n w
  closed := (elementaryBoundary n w d).closed

abbrev elementarySimplicialComplex := (elementaryPolygonData n w d).complex

end ConeSkeleton

/-! Restricting any flat voltage on the actual triangulation to the original
indexed graph. Literal cap triangles prove every original boundary relation. -/

namespace FinitePolygonModel.Data

section
open FinitePolyhedron
variable {V E C G : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G]
variable (P : Data V E C) (W : Voltage P.complex G)

omit [Fintype V] [Fintype E] [Fintype C] in
lemma graph_edge_first (e : E) (b : Bool) :
    {P.old (P.start (e,b)),P.mid e b} ∈ P.complex.faces := by
  cases b
  · exact P.edge_of_facet (.inl (e,2)) (by simp [facet,graphFace]) (by simp [facet,graphFace])
  · exact P.edge_of_facet (.inl (e,0)) (by simp [facet,graphFace]) (by simp [facet,graphFace])

omit [Fintype V] [Fintype E] [Fintype C] in
lemma graph_edge_middle (e : E) (b : Bool) :
    {P.mid e b,P.mid e (!b)} ∈ P.complex.faces := by
  cases b <;> exact P.edge_of_facet (.inl (e,1)) (by simp [facet,graphFace]) (by simp [facet,graphFace])

end

/-! Literal graph paths and canonical extensions of chosen old-vertex routes. -/

open FinitePolyhedron
variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C]
variable (P : Data V E C)

/-- All three literal subdivisions of an indexed signed graph edge. -/
def graphChain (e : E × Bool) :
    EdgeChain P.complex (P.old (P.start e)) (P.old (P.start (e.1,!e.2))) :=
  .cons (P.graph_edge_first e.1 e.2)
    (.cons (P.graph_edge_middle e.1 e.2)
      (.cons (by simpa only [Finset.pair_comm] using P.graph_edge_first e.1 (!e.2)) (.nil _)))

variable (o : V)
abbrev OldRoutes := ∀ a : V,
  Path.Homotopic.Quotient (vertex P.complex (P.old o)) (vertex P.complex (P.old a))

end FinitePolygonModel.Data

/-! Genuine continuous fundamental groups are generated by the finite edges. -/

/-! New subdivision, collar and cone edges do not create fundamental-group
generators. This concerns the actual barycentric realization. -/

/-! The literal polygon presentation maps to the actual pi1, and its tree
normalization has no hidden van Kampen hypothesis. -/

/-! Identification of the actual finite elementary polyhedron's pi1 with the
original letter presentation, using actual path classes and voltage covers. -/

namespace ConeSkeleton

section
open CoreGeometry IncidenceTemplate LetterPresentation FinitePolyhedron FinitePolygonModel
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

local instance instDecidableEqElementaryVertex_1 : DecidableEq (ElementaryVertex n w) := Classical.decEq _
local instance instDecidableEqElementaryEdge_1 : DecidableEq (ElementaryEdge n w) := Classical.decEq _
local instance instDecidableEqElementaryCell_1 : DecidableEq (ElementaryCell n w d) := Classical.decEq _

abbrev elementaryRoot : ElementaryVertex n w := .inl (.inl ())

def elementaryCoreRoutes (v : Vertex n w) :
    Path.Homotopic.Quotient
      (vertex (elementarySimplicialComplex n w d) ((elementaryPolygonData n w d).old (elementaryRoot n w)))
      (vertex (elementarySimplicialComplex n w d) ((elementaryPolygonData n w d).old (.inl v))) := by
  rcases v with u|f
  · cases u
    exact .refl _
  · exact ((elementaryPolygonData n w d).graphChain (.inl (.inr ⟨f,fanBase f.val.1⟩),true)).pathClass.symm

/-- Only literal radial edges are chosen as old-vertex routes. -/
def elementaryOldRoutes : (elementaryPolygonData n w d).OldRoutes (elementaryRoot n w)
  | .inl v => elementaryCoreRoutes n w d v
  | .inr a => (elementaryCoreRoutes n w d (macroVertex n w a (MacroGraph.point 0))).trans
      ((elementaryPolygonData n w d).graphChain (.inr (a,MacroGraph.point 0),true)).pathClass.symm

@[simp] lemma elementaryOldRoutes_root :
    elementaryOldRoutes n w d (elementaryRoot n w) = .refl _ := rfl

end

/-! Injectivity of the actual pi1 comparison, detected by the genuine
voltage covering. -/

open CoreGeometry IncidenceTemplate LetterPresentation FinitePolyhedron FinitePolygonModel
attribute [local instance] Classical.propDecidable

end ConeSkeleton

/-! The actual voltage cover is universal whenever its proved monodromy
comparison is bijective. No simple-connectivity premise on the total space
is substituted for the producer. -/

/-! The literal voltage bundle is an actual simply connected covering
of the actual finite polygon realization. We construct its connectivity from
monodromy, rather than naming an abstract universal cover as a hypothesis. -/

/-! Exact higher homotopy identification for the constructed simply connected
voltage covering of the actual frozen finite polyhedron. -/

/-! Rooted path algebra with exact zero-cost spur cancellations. This is a
literal triangular disk calculus, not an appeal to topological equivalence. -/

section

/-! A proved edge-and-triangle presentation of the actual fundamental group
of a finite barycentric realization. The rooted routes are actual edge paths;
no van Kampen theorem or fundamental-group comparison is postulated. -/

attribute [local instance] Classical.propDecidable
open Set
namespace FinitePolyhedron.EdgePresentation
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

abbrev Generator := {p : V × V // {p.1,p.2} ∈ K.faces}

def freeEval {a b : V} (p : EdgeChain K a b) : FreeGroup (Generator K) := by
  induction p with
  | nil _ => exact 1
  | @cons a b c h q ih => exact FreeGroup.of ⟨(a,b),h⟩ * ih

omit [Fintype V] in
@[simp] lemma freeEval_nil (a : V) : freeEval K (.nil a) = 1 := rfl
omit [Fintype V] in
@[simp] lemma freeEval_cons {a b c : V} (h : {a,b} ∈ K.faces) (q : EdgeChain K b c) :
    freeEval K (.cons h q) = FreeGroup.of ⟨(a,b),h⟩ * freeEval K q := rfl

end FinitePolyhedron.EdgePresentation
end

/-! Quantitative finite-presentation change, with all word substitutions and
comparison disks constructed. Relator disks are used only after establishing
that the corresponding literal words are null. -/

/-! Literal finite relator words for the proved actual fundamental-group
presentation, including exact rooted route words. -/

/-! Realization of ordinary word disks as literal triangular edge disks over
the frozen finite polyhedron. Free-group folds become actual zero-cost spurs. -/

/-! Group-isomorphism transport for geometric actions. -/

/-! Actual homotopy-equivalence invariance of the fundamental group. -/

/-! The literal finite barycentric complex has exactly the original letter group,
not a conditional presentation of it. -/

/-! The same supplied final arrays yield infinite groups unconditionally.
This discharges the last group-action-side hypothesis; the finite-polyhedron
realization and group-to-topology consequences are still separate obligations. -/

/-! Elementary facts about WordLength and WordDistance for the four-point
characterization of hyperbolicity. -/

/-! Cochains are evaluated on the actual area-counted word homotopies.
Free folds contribute exactly zero; each literal relator contributes its
own cochain integral. No planar realization hypothesis is needed. -/
namespace WordPictures
variable {A G : Type*} [Group G]
namespace Cochain
variable (φ : FreeGroup A →* G) (ω : G → G → ℝ)

def value (w : Word A) : G := φ (FreeGroup.mk w)
def letter (a : A × Bool) : G := value φ [a]
def integral : G → Word A → ℝ
  | _, [] => 0
  | g, a::w => ω g (g*letter φ a) + integral (g*letter φ a) w

@[simp] lemma value_nil : value φ [] = 1 := map_one φ
@[simp] lemma value_append (u v : Word A) : value φ (u++v)=value φ u*value φ v :=
  by simp only [value,←FreeGroup.mul_mk,map_mul]
@[simp] lemma value_cons (a : A × Bool) (w : Word A) :
    value φ (a::w)=letter φ a*value φ w := value_append φ [a] w
@[simp] lemma value_reverse (w : Word A) :
    value φ (FreeGroup.invRev w)=(value φ w)⁻¹ := by simp only [value,←FreeGroup.inv_mk,map_inv]
@[simp] lemma letter_flip (a : A) (b : Bool) : letter φ (a,!b)=(letter φ (a,b))⁻¹ := by
  change value φ (FreeGroup.invRev [(a,b)]) = _
  exact value_reverse φ _
@[simp] lemma integral_nil (g : G) : integral φ ω g []=0 := rfl
@[simp] lemma integral_cons (g : G) (a : A × Bool) (w : Word A) :
    integral φ ω g (a::w)=ω g (g*letter φ a)+integral φ ω (g*letter φ a) w := rfl

end Cochain
end WordPictures

/-! Finite unit-speed vertex paths; all indices are bounded explicitly. -/
section
open Finset
structure VertexPath (X : Type*) where
  length : ℕ
  point : ℕ → X
namespace VertexPath
variable {X : Type*}
def reverse (p : VertexPath X) : VertexPath X := ⟨p.length,fun i => p.point (p.length-i)⟩
def sub (p : VertexPath X) (i j : ℕ) : VertexPath X := ⟨j-i,fun k => p.point (i+k)⟩
def append (p q : VertexPath X) : VertexPath X :=
  ⟨p.length+q.length,fun i => if i  ≤  p.length then p.point i else q.point (i-p.length)⟩
@[simp] lemma reverse_length (p : VertexPath X) : p.reverse.length=p.length := rfl
@[simp] lemma reverse_at (p : VertexPath X) (i : ℕ) : p.reverse.point i=p.point (p.length-i) := rfl
@[simp] lemma sub_length (p : VertexPath X) (i j : ℕ) : (p.sub i j).length=j-i := rfl
@[simp] lemma sub_at (p : VertexPath X) (i j k : ℕ) : (p.sub i j).point k=p.point (i+k) := rfl
@[simp] lemma append_length (p q : VertexPath X) : (p.append q).length=p.length+q.length := rfl

end VertexPath
end

namespace WordPictures.Cochain
variable {A G : Type*} [Group G]
variable (φ : FreeGroup A →* G)
def path (g : G) (w : Word A) : VertexPath G :=
  ⟨w.length,fun i => g*value φ (w.take i)⟩
@[simp] lemma path_length (g : G) (w : Word A) : (path φ g w).length=w.length := rfl
@[simp] lemma path_point_zero (g : G) (w : Word A) : (path φ g w).point 0=g := by simp [path]

end WordPictures.Cochain

/-! A quantitative proof that linear word-homotopy filling bounds imply
four-point hyperbolicity. -/

/-! All clauses of the exact main except exclusion of compatible locally
CAT(-1) finite homotopy models. The complete literal hyperbolicity consequence
is now unconditional, on the SAME finite aspherical complex. -/

/-! The real comparison inequality needed to pass the manuscript's exact
cosh-midpoint CAT(-1) definition to the Euclidean CN midpoint inequality. -/

/-! The global cosh-midpoint comparison implies whole-segment CAT(0)
comparison. No completeness or globalization
hypothesis is hidden in this elementary curvature-monotonicity step. -/

/-! The finite difference maximum principle required for local geodesic
continuation. Endpoint estimates are literal, with no convergence assumption. -/

section

/-! Local CAT(0) comparison globalizes once the geodesic producer has supplied
radial Busemann contraction. This is the exact small-scale CN argument; it does
not assume global CAT(0), properness, or a Cartan--Hadamard theorem. -/
open Set
variable {X : Type*} [MetricSpace X]

lemma IsSegment.dist_from_source {γ : ℝ → X} {x y : X} (h : IsSegment γ x y)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist x (γ t)=t*dist x y := by
  have hh := h.2.2 0 (by norm_num) t ht
  simpa only [h.1,zero_sub,abs_neg,abs_of_nonneg ht.1] using hh

/-- Radial comparison for any two constant-speed geodesics with common start. -/
def RadialBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ (o x y : X) (α β : ℝ → X), IsSegment α o x → IsSegment β o y →
    ∀ t ∈ Icc (0:ℝ) 1, dist (α t) (β t) ≤ t*dist x y

end

/-! Literal equal-time interpolation of finite geodesic polygons. -/
open Set Metric

end HyperbolicObstruction

end

end OAI
end

section
-- module Solutions.OAIQ683EF.IntegralFillings_Geometry_Comparison
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open Filter Set
open scoped Topology NNReal
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal
open MeasureTheory Filter Set Metric
open scoped Topology Pointwise NNReal

namespace SharpIntegralFillings
universe u
section Geometry
variable (X : Type u) [MetricSpace X]

def IsCAT0 : Prop :=
  ∃ segment : X → X → ℝ → X,
    (∀ x y, segment x y 0 = x ∧ segment x y 1 = y) ∧
    (∀ x y s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      dist (segment x y s) (segment x y t) = |s - t| * dist x y) ∧
    (∀ o x y s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      dist (segment o x s) (segment o y t) ^ 2 ≤
        (s * dist o x - t * dist o y) ^ 2 +
          s * t * ((dist x y) ^ 2 - (dist o x - dist o y) ^ 2))

end Geometry

theorem IsCAT0.exists_squared_distance_convex
    {X : Type u} [MetricSpace X] (hX : IsCAT0 X) :
    ∃ segment : X → X → ℝ → X,
      (∀ x y, segment x y 0 = x ∧ segment x y 1 = y) ∧
      ∀ o y x t, t ∈ Icc (0 : ℝ) 1 →
        dist (segment o y t) x ^ 2 ≤
          (1 - t) * dist o x ^ 2 + t * dist y x ^ 2 -
            t * (1 - t) * dist o y ^ 2 := by
  obtain ⟨s, hs, _, hc⟩ := hX
  refine ⟨s, hs, ?_⟩
  intro o y x t ht
  have h := hc o y x t 1 ht (by simp)
  rw [(hs o x).2] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ring

end SharpIntegralFillings
end

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_Tensor_ComplexTensor
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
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

def rankOne (a : X → K) (b : Y → K) (c : Z → K) : Tensor K X Y Z :=
  fun x y z => a x * b y * c z

def RankAtMost (T : Tensor K X Y Z) (r : ℕ) : Prop :=
  ∃ (a : Fin r → X → K) (b : Fin r → Y → K) (c : Fin r → Z → K),
    T = fun x y z => ∑ i, rankOne (a i) (b i) (c i) x y z

@[simp] theorem rankAtMost_zero : RankAtMost (0 : Tensor K X Y Z) 0 := by
  refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  funext x y z
  simp

end Algebra

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_Model
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic

inductive Gate (F Input Register : Type*) where
  | constant : F → Gate F Input Register
  | input : Input → Gate F Input Register
  | add : Register → Register → Gate F Input Register
  | sub : Register → Register → Gate F Input Register
  | mul : Register → Register → Gate F Input Register

namespace Gate

variable {F Input Register : Type*}

def cost : Gate F Input Register → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add _ _ => 1
  | .sub _ _ => 1
  | .mul _ _ => 1

def eval [Field F] (inputs : Input → F) (registers : Register → F) :
    Gate F Input Register → F
  | .constant z => z
  | .input i => inputs i
  | .add i j => registers i + registers j
  | .sub i j => registers i - registers j
  | .mul i j => registers i * registers j

end Gate

inductive Program (F Input : Type*) : ℕ → Type _ where
  | nil : Program F Input 0
  | step {r : ℕ} : Program F Input r → Gate F Input (Fin r) → Program F Input (r + 1)

namespace Program

variable {F Input : Type*}

def eval [Field F] : {r : ℕ} → Program F Input r → (Input → F) → Fin r → F
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .step p g, inputs =>
    Fin.cases (g.eval inputs (p.eval inputs)) (p.eval inputs)

def cost : {r : ℕ} → Program F Input r → ℕ
  | 0, .nil => 0
  | _ + 1, .step p g => p.cost + g.cost

end Program

abbrev MatrixInput (a b c : ℕ) := (Fin a × Fin b) ⊕ (Fin b × Fin c)

structure MatrixAlgorithm (F : Type*) (a b c : ℕ) where
  registers : ℕ
  program : Program F (MatrixInput a b c) registers
  output : Fin a → Fin c → Fin registers

namespace MatrixAlgorithm

variable {F : Type*} [Field F] {a b c : ℕ}

def cost (P : MatrixAlgorithm F a b c) : ℕ := P.program.cost

end MatrixAlgorithm

end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_Arithmetic_Complexity
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Division-free arithmetic programs over a field and their operation counts. -/

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic

namespace Program

variable {F Input : Type*}

@[simp] theorem eval_step_zero [Field F] {r : ℕ} (p : Program F Input r)
    (g : Gate F Input (Fin r)) (inputs : Input → F) :
    (p.step g).eval inputs 0 = g.eval inputs (p.eval inputs) := rfl

@[simp] theorem eval_step_succ [Field F] {r : ℕ} (p : Program F Input r)
    (g : Gate F Input (Fin r)) (inputs : Input → F) (i : Fin r) :
    (p.step g).eval inputs i.succ = p.eval inputs i := rfl

@[simp] theorem cost_step {r : ℕ} (p : Program F Input r)
    (g : Gate F Input (Fin r)) : (p.step g).cost = p.cost + g.cost := rfl

end Program

def scalarAlgorithm (F : Type*) [Field F] : MatrixAlgorithm F 1 1 1 where
  registers := 3
  program := ((Program.nil.step (.input (.inl (0, 0)))).step
    (.input (.inr (0, 0)))).step (.mul 1 0)
  output := fun _ _ => 0

@[simp] theorem scalarAlgorithm_cost (F : Type*) [Field F] : (scalarAlgorithm F).cost = 1 := rfl

end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ683EF.MatrixMultiplication_Arithmetic_Programs
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

def mapRegister (f : R → S) : Gate F Input R → Gate F Input S
  | .constant z => .constant z
  | .input i => .input i
  | .add i j => .add (f i) (f j)
  | .sub i j => .sub (f i) (f j)
  | .mul i j => .mul (f i) (f j)

omit [Field F] in
@[simp] theorem cost_mapRegister (g : Gate F Input R) (f : R → S) :
    (g.mapRegister f).cost = g.cost := by
  cases g <;> rfl

end Gate

namespace Program

variable {F : Type*} [Field F] {Input : Type*}

def oldIndex (r s : ℕ) (i : Fin r) : Fin (r + s) := ⟨s + i.val, by omega⟩

def newIndex (r s : ℕ) (i : Fin s) : Fin (r + s) := ⟨i.val, by omega⟩

@[simp] theorem oldIndex_zero (r : ℕ) (i : Fin r) : oldIndex r 0 i = i := by
  apply Fin.ext
  simp [oldIndex]

@[simp] theorem oldIndex_succ (r s : ℕ) (i : Fin r) :
    oldIndex r (s + 1) i = (oldIndex r s i).succ := by
  apply Fin.ext
  simp only [oldIndex, Fin.val_succ]
  omega

@[simp] theorem newIndex_zero (r s : ℕ) : newIndex r (s + 1) 0 = 0 := by
  apply Fin.ext
  rfl

@[simp] theorem newIndex_succ (r s : ℕ) (i : Fin s) :
    newIndex r (s + 1) i.succ = (newIndex r s i).succ := by
  apply Fin.ext
  rfl

def append {r : ℕ} (p : Program F Input r) : {s : ℕ} → Program F Input s → Program F Input (r + s)
  | 0, .nil => p
  | s + 1, .step q g => (p.append q).step (g.mapRegister (newIndex r s))

omit [Field F] in
@[simp] theorem cost_append {r s : ℕ} (p : Program F Input r) (q : Program F Input s) :
    (p.append q).cost = p.cost + q.cost := by
  induction q with
  | nil => simp [append, cost]
  | @step s q g ih => simp [append, ih, Nat.add_assoc]

end Program

end MatrixMultiplication.Arithmetic

end

end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Rank
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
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

/-- Inequality (height-bound), tested at independently chosen positive heights. -/
def HeightTest (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
    ∑ i, a i * m i ≤ L * (∑ i, Real.sqrt (1 + a i ^ 2) - 1)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Scaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Logarithmic scaling of rectangular wire dimensions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology

noncomputable section

/-- The integer wire dimension at scale `N` and weight `w`. -/
def wireDimension (N : ℕ) (w : ℝ) : ℕ := ⌈(N : ℝ) ^ w⌉₊

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FormalCircuit
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Formal polynomial semantics for division-free arithmetic circuits

Registers in the repository's straight-line programs can be interpreted in the
polynomial ring on the inputs. This distinguishes formal identities over a finite
field from equality of polynomial functions on its rational points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators
noncomputable section

variable {F I R : Type*} [CommRing F]

/-- The polynomial produced at one gate from the polynomials in its registers. -/
def gatePolynomial (g : Gate F I R) (v : R → MvPolynomial I F) : MvPolynomial I F :=
  g.casesOn (fun c => C c) (fun i => X i)
    (fun i j => v i + v j) (fun i j => v i - v j) (fun i j => v i * v j)

/-- Formal polynomial in each register of a straight-line program. -/
def registerPolynomial : {r : ℕ} → Program F I r → Fin r → MvPolynomial I F
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (gatePolynomial g (registerPolynomial p)) (registerPolynomial p)

@[simp] theorem registerPolynomial_zero {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r)) :
    registerPolynomial (p.step g) 0 = gatePolynomial g (registerPolynomial p) := rfl

@[simp] theorem registerPolynomial_succ {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r))
    (i : Fin r) : registerPolynomial (p.step g) i.succ = registerPolynomial p i := rfl

/-- Formal correctness in the paper, including over a finite ground field. -/
def FormalCorrect {a b c : ℕ} (P : MatrixAlgorithm F a b c) : Prop :=
  ∀ i k, registerPolynomial P.program (P.output i k) =
    ∑ j : Fin b, X (Sum.inl (i, j)) * X (Sum.inr (j, k))

theorem gatePolynomial_mapRegister {S : Type*} (f : R → S)
    (v : S → MvPolynomial I F) (g : Gate F I R) :
    gatePolynomial (g.mapRegister f) v = gatePolynomial g (v ∘ f) := by
  cases g <;> rfl

theorem registerPolynomial_append_new {r s : ℕ} (p : Program F I r)
    (q : Program F I s) (i : Fin s) :
    registerPolynomial (p.append q) (Program.newIndex r s i) = registerPolynomial q i := by
  induction q with
  | nil => exact i.elim0
  | @step s q g ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Program.append, Program.newIndex_zero, registerPolynomial_zero,
        gatePolynomial_mapRegister]
      congr 1
      exact funext ih
    · simpa only [Program.append, Program.newIndex_succ, registerPolynomial_succ] using ih j

theorem registerPolynomial_append_old {r s : ℕ} (p : Program F I r)
    (q : Program F I s) (i : Fin r) :
    registerPolynomial (p.append q) (Program.oldIndex r s i) = registerPolynomial p i := by
  induction q with
  | nil => simp [Program.append]
  | @step s q g ih =>
    simpa only [Program.append, Program.oldIndex_succ, registerPolynomial_succ] using ih

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ArithmeticExponent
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

/-- Admissible exponents for the rounded rectangular formats, with positive slack. -/
def FormalAdmissibleExponent (F : Type*) [Field F] (w12 w23 w31 τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : MatrixAlgorithm F (wireDimension N w31) (wireDimension N w12) (wireDimension N w23),
      FormalCorrect P ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_AxisSites
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The center, signed unit vectors, and unordered pairs of sites in the crossing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

noncomputable section

/-- The center and the signed coordinate axes. -/
abbrev AxisSite (D : ℕ) := Option (Fin D × Bool)

/-- The placements of the marked sites in the unit ball. -/
def axisPoint {D : ℕ} : AxisSite D → EuclideanSpace ℝ (Fin D)
  | none => 0
  | some (i, b) => EuclideanSpace.single i (if b then 1 else -1)

theorem axisPoint_in_ball {D : ℕ} (i : AxisSite D) :
    axisPoint i ∈ Metric.closedBall 0 1 := by
  rcases i with _ | ⟨i, b⟩
  · simp [axisPoint]
  · cases b <;> simp [axisPoint, Metric.mem_closedBall]

/-- The unordered pairs of distinct sites in the proof of the alternative. -/
abbrev AxisPair (D : ℕ) := {e : Sym2 (AxisSite D) // ¬e.IsDiag}

theorem endpoints_ne {D : ℕ} (e : AxisPair D) : e.val.out.1 ≠ e.val.out.2 := by
  intro h
  apply e.prop
  have he : Sym2.mk e.val.out.1 e.val.out.2 = e.val := by
    rw [Sym2.mk, Prod.mk.eta, e.val.out_eq]
  rw [← he, Sym2.mk_isDiag_iff]
  exact h

def axisLength {D : ℕ} (e : AxisPair D) : ℝ :=
  dist (axisPoint e.val.out.1) (axisPoint e.val.out.2)

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_WordPermutations
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

/-- Words on the alphabet `α` with positions indexed by `ι` and prescribed
multiplicity for each letter. -/
def WordsOfContent (ι α : Type*) [Fintype ι] [DecidableEq α] (counts : α → ℕ) :=
  {w : ι → α // ∀ a, Fintype.card {i : ι // w i = a} = counts a}

namespace WordsOfContent

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {counts : α → ℕ}

noncomputable instance instFintype [Fintype α] : Fintype (WordsOfContent ι α counts) := by
  classical
  unfold WordsOfContent
  infer_instance

/-- Move each coordinate of a word from position `i` to position `π i`. -/
def permute (π : Equiv.Perm ι) (w : WordsOfContent ι α counts) : WordsOfContent ι α counts :=
  ⟨w.1 ∘ π.symm, fun a ↦ (Fintype.card_congr
    (Equiv.subtypeEquivOfSubtype (p := fun i ↦ w.1 i = a) π.symm)).trans (w.2 a)⟩

instance instMulActionPerm : MulAction (Equiv.Perm ι) (WordsOfContent ι α counts) where
  smul := permute
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

@[simp] theorem smul_apply (π : Equiv.Perm ι) (w : WordsOfContent ι α counts) (i : ι) :
    (π • w).1 i = w.1 (π.symm i) := rfl

end WordsOfContent

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BalancedWords
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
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

/-- Balanced words of length `R * k` on `R` letters. -/
abbrev BalancedWords (R k : ℕ) := WordsOfContent (Fin (R * k)) (Fin R) (fun _ => k)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Book
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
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

/-- The three positive coordinate rays, with their common origin and path metric. -/
abbrev Tripod :=
  {x : PiLp 1 (fun _ : Fin 3 => ℝ) // ∃ (i : Fin 3) (r : ℝ≥0), x = PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ)}

/-- The point at height `r` on arm `i`. -/
def tripodPoint (i : Fin 3) (r : ℝ≥0) : Tripod :=
  ⟨PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ), i, r, rfl⟩

/-- The book with spine `E`. For Euclidean `E` this has the Euclidean product metric. -/
abbrev Book (E : Type*) := WithLp 2 (Tripod × E)

/-- Page coordinates. Height zero gives the same point in every page. -/
def bookPoint {E : Type*} (i : Fin 3) (r : ℝ≥0) (p : E) : Book E :=
  toLp 2 (tripodPoint i r, p)

/-- A point on the spine of the two-dimensional book. -/
def bookSpine (p : ℝ) : Book ℝ := bookPoint 0 0 p

/-- The two points at coordinates ±1 on the spine. -/
def bookBase : Finset (Book ℝ) := {bookSpine (-1), bookSpine 1}

/-- The tip belonging to party `i` in the rectangular rank test. -/
def bookTip (r : Fin 3 → ℝ≥0) (i : Fin 3) : Book ℝ := bookPoint i (r i) 0

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BorderRank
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

/-- The scalar extension of a tensor, entry by entry. -/
def toAlgebraicClosure (T : Tensor F X Y Z) : Tensor (AlgebraicClosure F) X Y Z :=
  fun x y z => algebraMap F (AlgebraicClosure F) (T x y z)

/-- Evaluate a polynomial in the tensor entries. -/
def tensorEval (T : Tensor F X Y Z) : MvPolynomial (X × Y × Z) F →+* F :=
  MvPolynomial.eval (fun p => T p.1 p.2.1 p.2.2)

/-- Membership in the Zariski closure of the rank-at-most-`r` locus after scalar extension. -/
def GeometricBorderRankAtMost (T : Tensor F X Y Z) (r : ℕ) : Prop :=
  ∀ p : MvPolynomial (X × Y × Z) (AlgebraicClosure F),
    (∀ S : Tensor (AlgebraicClosure F) X Y Z, S.RankAtMost r → tensorEval S p = 0) →
      tensorEval (toAlgebraicClosure T) p = 0

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SpectralPoint
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

theorem pullback_le (T : Tensor F X Y Z) (a : U → X) (b : V → Y) (c : W → Z) :
    φ.value (Tensor.pullback a b c T) ≤ φ.value T := by
  classical
  convert φ.restrict_le T
      (fun u x => if x = a u then 1 else 0)
      (fun v y => if y = b v then 1 else 0)
      (fun w z => if z = c w then 1 else 0) using 2
  all_goals try with_reducible_and_instances rfl
  funext u v w
  simp [Tensor.pullback, Tensor.restrict, ite_mul, mul_ite]

theorem pullback_equiv (T : Tensor F X Y Z) (a : U ≃ X) (b : V ≃ Y) (c : W ≃ Z) :
    φ.value (Tensor.pullback a b c T) = φ.value T := by
  refine le_antisymm (φ.pullback_le T a b c) ?_
  have h := φ.pullback_le (Tensor.pullback a b c T) a.symm b.symm c.symm
  have heq : Tensor.pullback a.symm b.symm c.symm (Tensor.pullback a b c T) = T := by
    funext x y z
    simp [Tensor.pullback]
  rwa [heq] at h

end RankFunctional
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookRank
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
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

/-- The wire evaluations of a spectral point in a placement of three sites.
The factor `d` is the price of the common binary diagonal at the three sites. -/
structure PlacedWires (F : Type*) [Field F] {X : Type*} [PseudoMetricSpace X]
    (p : Fin 3 → X) (d : ℝ) where
  point : RankFunctional F
  nonneg : 0 ≤ d
  price12 (n : ℕ) (hn : 0 < n) :
    d * Real.logb 2 (point.value (wire12 F n)) = dist (p 0) (p 1) * Real.logb 2 n
  price23 (n : ℕ) (hn : 0 < n) :
    d * Real.logb 2 (point.value (wire23 F n)) = dist (p 1) (p 2) * Real.logb 2 n
  price31 (n : ℕ) (hn : 0 < n) :
    d * Real.logb 2 (point.value (wire31 F n)) = dist (p 2) (p 0) * Real.logb 2 n

/-- The geometric data used from the spectral book and its pages in the
finite rectangular theorem. The quantified evaluations act on tensors over
the specified ground field. -/
structure PlanarBookPrices (F : Type*) [Field F] where
  diagonal : Finset (Book ℝ) → ℝ
  monotone : Monotone diagonal
  submodular : IntersectingSubmodular diagonal
  base : diagonal bookBase = 2
  triangle (r : Fin 3 → ℝ≥0) (i : Fin 3) : diagonal (insert (bookTip r i) bookBase) ≤
    (dist (bookSpine (-1)) (bookSpine 1) + dist (bookSpine 1) (bookTip r i) +
      dist (bookTip r i) (bookSpine (-1))) / 2
  wires (r : Fin 3 → ℝ≥0) (hr : ∀ i, 0 < r i) :
    PlacedWires F (bookTip r) (diagonal (Finset.univ.image (bookTip r)))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PolynomialOverhead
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

/-- A uniformly bounded error between all natural multiples forces equality. -/
theorem eq_of_nat_mul_close {a b C : ℝ}
    (h : ∀ m : ℕ, |(m : ℝ) * (a - b)| ≤ C) : a = b := by
  by_contra hab
  obtain ⟨m, hm⟩ := exists_lt_nsmul (abs_pos.mpr (sub_ne_zero.mpr hab)) C
  rw [nsmul_eq_mul] at hm
  have hbound := h m
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hbound
  exact hm.not_ge hbound

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DimensionLaw
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Logarithmic dependence on wire dimension

Restricting a wire to fewer labels is monotone, and tensoring wires multiplies
the number of labels. Comparing powers with consecutive powers of two then
determines every positive-dimensional value from the binary wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Every nondecreasing wire price that adds on products of positive dimensions
equals its binary price times the logarithm of the dimension. -/
theorem dimension_price_eq_logb {p : ℕ → ℝ} (hmono : ∀ i j, 0 < i → i ≤ j → p i ≤ p j)
    (hone : p 1 = 0) (hmul : ∀ i j, 0 < i → 0 < j → p (i * j) = p i + p j)
    {q : ℕ} (hq : 0 < q) : p q = p 2 * Real.logb 2 q := by
  have hp (i : ℕ) (hi : 0 < i) (n : ℕ) : p (i ^ n) = n * p i := by
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hmul _ _ (pow_pos hi _) hi, ih, Nat.cast_succ, add_mul, one_mul]
  have hp2 : 0 ≤ p 2 := by simpa [hone] using hmono 1 2 (by decide) (by decide)
  have happrox (k : ℕ) : k * p q ≤ k * (p 2 * Real.logb 2 q) + p 2 ∧
      k * (p 2 * Real.logb 2 q) ≤ k * p q + p 2 := by
    let b := Nat.log 2 (q ^ k)
    have hlo : 2 ^ b ≤ q ^ k := Nat.pow_log_le_self _ (pow_pos hq _).ne'
    have hhi : q ^ k ≤ 2 ^ (b + 1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    have hplo := hmono _ _ (pow_pos (by decide : 0 < 2) _) hlo
    have hphi := hmono _ _ (pow_pos hq _) hhi
    rw [hp _ (by decide) _, hp _ hq _] at hplo
    rw [hp _ hq _, hp _ (by decide) _, Nat.cast_add_one] at hphi
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (2 : ℝ) ^ b) (by exact_mod_cast hlo : (2 : ℝ)^b ≤ (q : ℝ)^k)
    have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (q : ℝ)^k) (by exact_mod_cast hhi : (q : ℝ)^k ≤ (2 : ℝ)^(b+1))
    simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Nat.cast_add_one, mul_one] at hl hu
    constructor <;> nlinarith only [hphi, hplo, mul_le_mul_of_nonneg_left hl hp2,
      mul_le_mul_of_nonneg_left hu hp2]
  apply eq_of_nat_mul_close (C := p 2)
  intro k
  rw [abs_le, mul_sub]
  obtain ⟨hu, hl⟩ := happrox k
  constructor <;> linarith

/-- Its multiplicative form applies to the normalized spectral value of a wire,
or of square matrix multiplication as a function of its order. -/
theorem dimension_value_eq_rpow {v : ℕ → ℝ} (hmono : Monotone v) (hone : v 1 = 1)
    (hmul : ∀ m n, v (m * n) = v m * v n) {q : ℕ} (hq : 0 < q) :
    v q = (q : ℝ) ^ (Real.logb 2 (v 2)) := by
  have hpos (n : ℕ) (hn : 0 < n) : 0 < v n := by
    have h := hmono (show 1 ≤ n from hn)
    linarith
  have h := dimension_price_eq_logb (p := fun n => Real.logb 2 (v n))
    (fun i j hi hij => Real.logb_le_logb_of_le (by norm_num) (hpos i hi) (hmono hij))
    (by simp [hone]) (fun i j hi hj => by rw [hmul, Real.logb_mul (hpos _ hi).ne' (hpos _ hj).ne']) hq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (hpos q hq)
  have hR := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    (Real.rpow_pos_of_pos hq' (Real.logb 2 (v 2)))
  rw [Real.logb_rpow_eq_mul_logb_of_pos hq', ← h] at hR
  exact hr.symm.trans hR

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_WireEvaluation
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The price of each matrix multiplication wire

A normalized spectral evaluation on three sites gives a monotone multiplicative
function of the dimension on each of the three wires. Hence its logarithmic
wire price is its binary wire price times the logarithm of the dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped NNReal
namespace RankFunctional

variable {F : Type*} [Field F] (φ : RankFunctional F)

/-- The normalized values of the three wires in cyclic order. -/
def wireValue (e : Fin 3) (n : ℕ) : ℝ≥0 :=
  ![φ.value (wire12 F n), φ.value (wire23 F n), φ.value (wire31 F n)] e

theorem wireValue_mono (e : Fin 3) : Monotone (φ.wireValue e) := by
  intro m n h
  let f := Fin.castLE h
  have hf : Function.Injective f := Fin.castLE_injective h
  fin_cases e
  · have hp : Tensor.pullback f f id (wire12 F n) = wire12 F m := by
      funext i j k
      simp [Tensor.pullback, wire12, hf.eq_iff]
    change φ.value (wire12 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _
  · have hp : Tensor.pullback id f f (wire23 F n) = wire23 F m := by
      funext i j k
      simp [Tensor.pullback, wire23, hf.eq_iff]
    change φ.value (wire23 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _
  · have hp : Tensor.pullback f id f (wire31 F n) = wire31 F m := by
      funext i j k
      simp [Tensor.pullback, wire31, hf.eq_iff]
    change φ.value (wire31 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _

theorem wireValue_one (e : Fin 3) : φ.wireValue e 1 = 1 := by
  let f : Unit ≃ Fin 1 := Equiv.ofUnique _ _
  let D := Tensor.diagonal (K := F) (Fin 1)
  fin_cases e
  · have hp : Tensor.pullback (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) f D = wire12 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire12, D, Tensor.diagonal]
      grind
    change φ.value (wire12 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]
  · have hp : Tensor.pullback f (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) D = wire23 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire23, D, Tensor.diagonal]
      grind
    change φ.value (wire23 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]
  · have hp : Tensor.pullback (Equiv.refl (Fin 1)) f (Equiv.refl (Fin 1)) D = wire31 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire31, D, Tensor.diagonal]
      grind
    change φ.value (wire31 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]

theorem wireValue_mul (e : Fin 3) (m n : ℕ) :
    φ.wireValue e (m * n) = φ.wireValue e m * φ.wireValue e n := by
  let f : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let u : Unit × Unit ≃ Unit := Equiv.prodUnique Unit Unit
  fin_cases e
  · have hp : Tensor.pullback f f u (wire12 F (m * n)) =
        Tensor.product (wire12 F m) (wire12 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire12, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire12 F (m * n)) = φ.value (wire12 F m) * φ.value (wire12 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]
  · have hp : Tensor.pullback u f f (wire23 F (m * n)) =
        Tensor.product (wire23 F m) (wire23 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire23, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire23 F (m * n)) = φ.value (wire23 F m) * φ.value (wire23 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]
  · have hp : Tensor.pullback f u f (wire31 F (m * n)) =
        Tensor.product (wire31 F m) (wire31 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire31, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire31 F (m * n)) = φ.value (wire31 F m) * φ.value (wire31 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]

/-- The value of a wire of arbitrary positive order is determined by its
binary value at the same placement. -/
theorem wireValue_eq_rpow (e : Fin 3) {n : ℕ} (hn : 0 < n) :
    (φ.wireValue e n : ℝ) = (n : ℝ) ^ Real.logb 2 (φ.wireValue e 2) := by
  exact dimension_value_eq_rpow (v := fun q => (φ.wireValue e q : ℝ))
    (fun _ _ hij => by exact_mod_cast φ.wireValue_mono e hij)
    (by simp [φ.wireValue_one]) (fun m q => by simp [φ.wireValue_mul]) hn

/-- Formula for the logarithmic price of a wire on any of the three edges. -/
theorem logb_wireValue (e : Fin 3) {n : ℕ} (hn : 0 < n) :
    Real.logb 2 (φ.wireValue e n) = Real.logb 2 (φ.wireValue e 2) * Real.logb 2 n := by
  rw [φ.wireValue_eq_rpow e hn, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]

end RankFunctional

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BinaryWirePlacement
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering placed wires from binary distances

The metric is specified by the price of a binary wire. The dimension law
extends each of these identities to all positive wire dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

/-- It suffices to identify the three binary wire prices with the three
distances in a placement. -/
def PlacedWires.ofBinary {F : Type*} [Field F] {X : Type*} [PseudoMetricSpace X]
    {p : Fin 3 → X} {d : ℝ} (φ : RankFunctional F) (hd : 0 ≤ d)
    (h12 : d * Real.logb 2 (φ.value (wire12 F 2)) = dist (p 0) (p 1))
    (h23 : d * Real.logb 2 (φ.value (wire23 F 2)) = dist (p 1) (p 2))
    (h31 : d * Real.logb 2 (φ.value (wire31 F 2)) = dist (p 2) (p 0)) :
    PlacedWires F p d where
  point := φ
  nonneg := hd
  price12 n hn := by
    have h := φ.logb_wireValue 0 hn
    change Real.logb 2 (φ.value (wire12 F n)) = Real.logb 2 (φ.value (wire12 F 2)) * _ at h
    rw [h, ← mul_assoc, h12]
  price23 n hn := by
    have h := φ.logb_wireValue 1 hn
    change Real.logb 2 (φ.value (wire23 F n)) = Real.logb 2 (φ.value (wire23 F 2)) * _ at h
    rw [h, ← mul_assoc, h23]
  price31 n hn := by
    have h := φ.logb_wireValue 2 hn
    change Real.logb 2 (φ.value (wire31 F n)) = Real.logb 2 (φ.value (wire31 F 2)) * _ at h
    rw [h, ← mul_assoc, h31]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FacetCube
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

/-- The cube `[-a,a]^ι` in Euclidean coordinates. -/
def coordinateCube (ι : Type*) (a : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ j, x j ∈ Icc (-a) a}

/-- The common unit cube sits in the interior of the doubled cube. -/
theorem coordinateCube_one_subset_interior_two :
    coordinateCube ι 1 ⊆ interior (coordinateCube ι 2) := by
  intro p hp
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ x in 𝓝 p, ∀ j, x j ∈ Icc (-2 : ℝ) 2
  apply eventually_all.mpr
  intro j
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt (x := p)
  have hj := hp j
  have hmem : p j ∈ Ioo (-2 : ℝ) 2 :=
    ⟨lt_of_lt_of_le (by norm_num) hj.1, lt_of_le_of_lt hj.2 (by norm_num)⟩
  have hnear : ∀ᶠ x in 𝓝 p, x j ∈ Ioo (-2 : ℝ) 2 := hc (Ioo_mem_nhds hmem.1 hmem.2)
  exact hnear.mono fun _ hx ↦ Ioo_subset_Icc_self hx

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A coordinate cube is compact in its Euclidean metric. -/
theorem isCompact_coordinateCube (a : ℝ) : IsCompact (coordinateCube ι a) := by
  have hc : IsCompact {x : ι → ℝ | ∀ j, x j ∈ Icc (-a) a} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have h := hc.image (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  ext x
  exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hx, h⟩ ↦ h ▸ hx⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookCAT0
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geodesic uniqueness and squared-distance convexity on the doubled cubes

We use the repository's metric triangle-comparison formulation of CAT(0).
Its squared-distance inequality yields the midpoint identification and the
agreement on the inner cube used in the proof of the book theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings

variable {X : Type*} [MetricSpace X]

/-- A point at prescribed complementary fractions of the endpoint distance
coincides with the comparison geodesic at the same parameter. -/
theorem cat0_eq_fraction_point
    {γ : X → X → ℝ → X}
    (hγ : ∀ a b q t, t ∈ Icc (0 : ℝ) 1 → dist (γ a b t) q ^ 2 ≤
      (1 - t) * dist a q ^ 2 + t * dist b q ^ 2 - t * (1 - t) * dist a b ^ 2)
    {a b q : X} {t : ℝ} (ht : t ∈ Icc 0 1)
    (ha : dist a q = t * dist a b) (hb : dist b q = (1 - t) * dist a b) :
    γ a b t = q := by
  have h := hγ a b q t ht
  rw [ha, hb] at h
  ring_nf at h
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := γ a b t) (y := q)])

/-- The auxiliary site between the center and an outer corner is their unique
midpoint as soon as both wire distances are bounded by half the total. -/
theorem cat0_auxiliary_midpoint (hX : IsCAT0 X) {a b q : X} {r : ℝ}
    (hab : dist a b = 2 * r) (ha : dist a q ≤ r) (hb : dist b q ≤ r) :
    dist a q = r ∧ dist b q = r ∧
      ∀ p, dist a p ≤ r → dist b p ≤ r → p = q := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have mid {p : X} (h₁ : dist a p ≤ r) (h₂ : dist b p ≤ r) :
      dist a p = r ∧ dist b p = r := by
    have h := dist_triangle a p b
    rw [dist_comm p b, hab] at h
    constructor <;> linarith
  obtain ⟨ha', hb'⟩ := mid ha hb
  refine ⟨ha', hb', fun p hp₁ hp₂ ↦ ?_⟩
  obtain ⟨hp₁', hp₂'⟩ := mid hp₁ hp₂
  have hq := cat0_eq_fraction_point hγ (a := a) (b := b) (q := q) (t := 1 / 2) (by norm_num)
    (by rw [ha', hab]; ring) (by rw [hb', hab]; ring)
  have hp := cat0_eq_fraction_point hγ (a := a) (b := b) (q := p) (t := 1 / 2) (by norm_num)
    (by rw [hp₁', hab]; ring) (by rw [hp₂', hab]; ring)
  exact hp.symm.trans hq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f g : E → X}

/-- The image of a Euclidean line segment in a convex isometric patch follows
the comparison geodesic in the ambient CAT(0) space. -/
theorem map_lineMap_eq_fraction
    {γ : X → X → ℝ → X}
    (hγ : ∀ a b q t, t ∈ Icc (0 : ℝ) 1 → dist (γ a b t) q ^ 2 ≤
      (1 - t) * dist a q ^ 2 + t * dist b q ^ 2 - t * (1 - t) * dist a b ^ 2)
    (hc : Convex ℝ C) (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht : t ∈ Icc 0 1) :
    γ (f x) (f y) t = f (AffineMap.lineMap x y t) := by
  have hz := hc.lineMap_mem hx hy ht
  apply cat0_eq_fraction_point hγ ht
  · rw [hf x hx _ hz, hf x hx _ hy, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1]
  · rw [hf y hy _ hz, hf x hx _ hy, dist_right_lineMap, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]

/-- Isometric embeddings of a convex Euclidean patch into the same CAT(0)
space agree on the convex hull of any sites at which they agree. -/
theorem cat0_patch_eqOn_convexHull (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ C, ∀ y ∈ C, dist (g x) (g y) = dist x y)
    {V : Set E} (hVC : V ⊆ C) (hfg : V.EqOn f g) : (convexHull ℝ V).EqOn f g := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hconv : Convex ℝ {x : E | x ∈ C ∧ f x = g x} := by
    intro x hx y hy a b ha hb hab
    have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have heq := map_lineMap_eq_fraction hγ hc hf hx.1 hy.1 ht
    rw [hx.2, hy.2, map_lineMap_eq_fraction hγ hc hg hx.1 hy.1 ht] at heq
    refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
    simpa only [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] using heq.symm
  have hV : V ⊆ {x : E | x ∈ C ∧ f x = g x} := fun v hv ↦ ⟨hVC hv, hfg hv⟩
  exact fun _ hx ↦ (convexHull_min hV hconv hx).2

section Cubes

variable {ι : Type*} [Fintype ι]

/-- The finite family of corners of the cube of half-side length `a`. -/
noncomputable def coordinateCubeCorners (ι : Type*) [Fintype ι] (a : ℝ) :
    Finset (EuclideanSpace ℝ ι) := by
  classical
  exact (Fintype.piFinset fun _ : ι ↦ ({-a, a} : Finset ℝ)).map
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toEmbedding

/-- Each coordinate interval is the segment between its endpoints, so the
coordinate cube is the convex hull of the finite family of sign choices. -/
theorem convexHull_coordinateCubeCorners {a : ℝ} (ha : 0 ≤ a) :
    convexHull ℝ (coordinateCubeCorners ι a : Set (EuclideanSpace ℝ ι)) =
      coordinateCube ι a := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  rw [coordinateCubeCorners, Finset.coe_map, Fintype.coe_piFinset]
  change convexHull ℝ (e.toLinearMap '' _) = _
  rw [← e.toLinearMap.image_convexHull, convexHull_pi]
  simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc (by linarith : -a ≤ a)]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    exact hy j (mem_univ j)
  · intro hx
    exact ⟨WithLp.ofLp x, fun j _ ↦ hx j, rfl⟩

theorem convex_coordinateCube {a : ℝ} (ha : 0 ≤ a) : Convex ℝ (coordinateCube ι a) := by
  rw [← convexHull_coordinateCubeCorners ha]
  exact convex_convexHull _ _

/-- Agreement at the inner corners forces agreement at every point of the
inner cube for two isometries on the doubled cube in the same CAT(0) space. -/
theorem cat0_doubled_charts_agree (hX : IsCAT0 X) {f g : EuclideanSpace ℝ ι → X}
    (hf : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (g x) (g y) = dist x y)
    (hfg : (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)).EqOn f g) :
    (coordinateCube ι 1).EqOn f g := by
  have hcorners : (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 1)]
    exact subset_convexHull _ _
  have hinner : coordinateCube ι 1 ⊆ coordinateCube ι 2 :=
    coordinateCube_one_subset_interior_two.trans interior_subset
  rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 1)]
  exact cat0_patch_eqOn_convexHull hX (convex_coordinateCube (by norm_num)) hf hg
    (hcorners.trans hinner) hfg

/-- In the doubled-grid construction each auxiliary corner has wire distances
at most `‖z‖` to the center and to both outer copies of `2z`. These wire bounds
alone identify the two embeddings on the entire inner cube. -/
theorem cat0_doubled_charts_agree_of_auxiliaries (hX : IsCAT0 X)
    {f g : EuclideanSpace ℝ ι → X}
    (hf : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (g x) (g y) = dist x y)
    (hc : f 0 = g 0)
    (ho : ∀ z ∈ coordinateCubeCorners ι 1, ∃ o : X, dist (f 0) o ≤ ‖z‖ ∧
      dist (f ((2 : ℝ) • z)) o ≤ ‖z‖ ∧ dist (g ((2 : ℝ) • z)) o ≤ ‖z‖) :
    (coordinateCube ι 1).EqOn f g := by
  apply cat0_doubled_charts_agree hX hf hg
  intro z hz
  have hz₁ : z ∈ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (zero_le_one' ℝ)]
    exact subset_convexHull _ _ hz
  have hz₂ := interior_subset (coordinateCube_one_subset_interior_two hz₁)
  have h0 : (0 : EuclideanSpace ℝ ι) ∈ coordinateCube ι 2 := fun _ ↦ by constructor <;> norm_num
  have h2z : (2 : ℝ) • z ∈ coordinateCube ι 2 := by
    intro j
    change -2 ≤ 2 * z j ∧ 2 * z j ≤ 2
    exact ⟨by linarith [(hz₁ j).1], by linarith [(hz₁ j).2]⟩
  obtain ⟨o, hcenter, hfo, hgo⟩ := ho z hz
  have identify {k : EuclideanSpace ℝ ι → X}
      (hk : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (k x) (k y) = dist x y)
      (hko : dist (k 0) o ≤ ‖z‖) (hzo : dist (k ((2 : ℝ) • z)) o ≤ ‖z‖) : k z = o := by
    apply (cat0_auxiliary_midpoint hX (a := k 0) (b := k ((2 : ℝ) • z))
      (by rw [hk _ h0 _ h2z, dist_zero_left, norm_smul]; norm_num) hko hzo).2.2
    · rw [hk _ h0 _ hz₂, dist_zero_left]
    · rw [hk _ h2z _ hz₂, dist_eq_norm, two_smul, add_sub_cancel_right]
  exact (identify hf hcenter hfo).trans (identify hg (hc ▸ hcenter) hgo).symm

end Cubes

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookComparison
attribute [-instance] _root_.OAI.HyperbolicObstruction.TangentRay.instPseudoMetricSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Equivalent CAT(0) comparisons for the metric ultralimits and the Euclidean pages -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction SharpIntegralFillings

variable {X : Type*} [MetricSpace X]

/-- Squared-distance convexity along geodesics implies the full comparison
between points on two sides of a triangle. -/
theorem isCAT0_of_catZero (h : CATZero X) : IsCAT0 X := by
  refine ⟨CATZero.segment h, fun x y ↦ ⟨(CATZero.segment_spec h x y).1,
    (CATZero.segment_spec h x y).2.1⟩, fun x y s t hs ht ↦
      (CATZero.segment_spec h x y).2.2 s hs t ht, ?_⟩
  intro o x y s t hs ht
  have h₁ := CATZero.segment_cn h o x (CATZero.segment h o y t) hs
  have h₂ := CATZero.segment_cn h o y x ht
  rw [dist_comm (CATZero.segment h o y t) (CATZero.segment h o x s),
    dist_comm (CATZero.segment h o y t) o, CATZero.segment_left h o y ht,
    dist_comm (CATZero.segment h o y t) x] at h₁
  rw [dist_comm x o] at h₂
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hs.1]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookIndependence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Independence across the two doubled cubes

This is the finite-set argument in equation `eq:book-independence`. A
diagonal price is defined on nonempty finite sets. The overlap of the
two pages contains the corners of the common inner cube.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {α : Type*} [DecidableEq α] {δ : Finset α → ℝ}

/-- For a monotone price, intersecting submodularity gives diminishing
returns for adjoining any finite set, including sets that meet the base. -/
theorem intersectingSubmodular_union_increment (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    {I A : Finset α} (hne : I.Nonempty) (hIA : I ⊆ A) (S : Finset α) :
    δ (A ∪ S) - δ A ≤ δ (I ∪ S) - δ I := by
  have hI : I ⊆ A ∩ (I ∪ S) := Finset.subset_inter hIA Finset.subset_union_left
  have hh := hs (hne.mono hI)
  rw [← Finset.union_assoc, Finset.union_eq_left.mpr hIA] at hh
  linarith [hm hne hI]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Width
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

theorem support_smul (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support (S.image (a • ·)) (hS.image _) u = a * support S hS u := by
  unfold support
  rw [Finset.sup'_image]
  simpa only [Function.comp_apply, real_inner_smul_right] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_support (S : Finset E) (hS : S.Nonempty) :
    Integrable (support S hS) (stdGaussian E) := by
  have heq : support S hS = S.sup' hS (fun x u ↦ ⟪u, x⟫) := by
    funext u
    exact (Finset.sup'_apply hS (fun (x u : E) ↦ ⟪u, x⟫) u).symm
  rw [heq]
  refine Finset.sup'_induction hS _ (p := fun f : E → ℝ ↦ Integrable f (stdGaussian E))
    (fun _ hf _ hg ↦ hf.sup hg) (fun x _ ↦ ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const x

omit [BorelSpace E] in
theorem meanWidth_smul (S : Finset E) (hS : S.Nonempty) {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (S.image (a • ·)) (hS.image _) = a * meanWidth S hS := by
  simp only [meanWidth, support_smul S hS _ ha, integral_const_mul, ← mul_assoc]
  rw [mul_comm (Real.sqrt _)]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_MinkowskiSupport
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

/-- Adjoining sites in the convex hull preserves the support function. -/
theorem support_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) (u : E) :
    support (S ∪ T) (hS.mono Finset.subset_union_left) u = support S hS u := by
  have hc : Convex ℝ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hbound : (S : Set E) ⊆ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    fun _ hx ↦ Finset.le_sup' (fun w : E ↦ ⟪u, w⟫) hx
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hbound h
    · exact convexHull_min hbound hc (hT h)
  · apply Finset.sup'_le
    intro x hx
    exact Finset.le_sup' _ (Finset.mem_union_left T hx)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Adjoining finitely many points in the convex hull preserves mean width. -/
theorem meanWidth_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    meanWidth (S ∪ T) (hS.mono Finset.subset_union_left) = meanWidth S hS := by
  simp only [meanWidth, funext (support_union_of_subset_convexHull hS hT)]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BookCubePrices
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diagonal independence for the finite sites of two doubled cubes

The flat law on each doubled cube determines its diagonal price even after
inner corners and arbitrary sites of the cube have been adjoined. Together
with the joint corner price these facts imply equation `eq:book-independence`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Set
open scoped RealInnerProductSpace Classical

section

variable {ι : Type*} [Fintype ι]

theorem mem_coordinateCubeCorners_iff {a : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ coordinateCubeCorners ι a ↔ ∀ j, x j = -a ∨ x j = a := by
  rw [coordinateCubeCorners, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    simpa using (Fintype.mem_piFinset.mp hy j)
  · intro h
    refine ⟨WithLp.ofLp x, Fintype.mem_piFinset.mpr (fun j ↦ ?_), rfl⟩
    simpa using h j

theorem coordinateCubeCorners_nonempty (ι : Type*) [Fintype ι] (a : ℝ) :
    (coordinateCubeCorners ι a).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ a), mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inr rfl)⟩

theorem doubled_cube_corners :
    coordinateCubeCorners ι 2 = (coordinateCubeCorners ι 1).image ((2 : ℝ) • ·) := by
  ext x
  rw [mem_coordinateCubeCorners_iff, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨(1 / 2 : ℝ) • x, mem_coordinateCubeCorners_iff.mpr (fun j ↦ ?_), ?_⟩
    · rcases hx j with h | h <;> simp [PiLp.smul_apply, h]
    · rw [smul_smul]; norm_num
  · rintro ⟨v, hv, rfl⟩ j
    rcases mem_coordinateCubeCorners_iff.mp hv j with h | h <;> simp [PiLp.smul_apply, h]

/-- The number designated by `D` in the cube construction. -/
def innerCubeWidth (ι : Type*) [Fintype ι] : ℝ :=
  meanWidth (coordinateCubeCorners ι 1) (coordinateCubeCorners_nonempty ι 1)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_MetricLimitPrice
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placement prices on a pointed metric ultralimit

For a fixed tensor, the vanishing of its price at a collapsed placement and
the finite-index transport inequality both pass to the metric ultralimit.
Every choice of bounded representatives yields the same price. The proof
uses a single ultrafilter for all finite index types and all price functions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology HyperbolicObstruction MetricLimit

universe u v
variable {U : Ultrafilter ℕ} {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}
variable {A : Type v} [Fintype A]

def sectionCost (w : A → ℝ) (p q : A → Bounded U X o) (n : ℕ) : ℝ :=
  ∑ a, dist ((p a).val n) ((q a).val n) * w a

theorem tendsto_sectionCost (w : A → ℝ) (p q : A → Bounded U X o) :
    Tendsto (sectionCost w p q) (U : Filter ℕ)
      (𝓝 (∑ a, dist (point (p a)) (point (q a)) * w a)) :=
  tendsto_finsetSum _ (fun a _ ↦ (tendsto_point_dist (p a) (q a)).mul_const (w a))

def sectionPrice (H : (n : ℕ) → (A → X n) → ℝ) (p : A → Bounded U X o) : ℝ :=
  limUnder (U : Filter ℕ) (fun n ↦ H n (fun a ↦ (p a).val n))

theorem tendsto_sectionPrice (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p : A → Bounded U X o) :
    Tendsto (fun n ↦ H n (fun a ↦ (p a).val n)) (U : Filter ℕ) (𝓝 (sectionPrice H p)) := by
  let base : Bounded U X o := ⟨o, 0, by simp⟩
  let B := (∑ a, dist (point (p a)) (point base) * w a) + 1
  have hb : ∀ᶠ n in (U : Filter ℕ), sectionCost w p (fun _ ↦ base) n < B :=
    (tendsto_sectionCost w p (fun _ ↦ base)).eventually_lt_const (lt_add_one _)
  let f (n : ℕ) := H n (fun a ↦ (p a).val n)
  have hm : Metric.closedBall (0 : ℝ) B ∈ U.map f := by
    apply hb.mono
    intro n hn
    have h := hmove n (fun a ↦ (p a).val n) (fun _ ↦ o n)
    rw [hzero] at h
    exact h.trans hn.le
  obtain ⟨_, _, ht⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' _ hm
  exact tendsto_nhds_limUnder ⟨_, ht⟩

theorem dist_sectionPrice_le (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p q : A → Bounded U X o) :
    dist (sectionPrice H p) (sectionPrice H q) ≤ ∑ a, dist (point (p a)) (point (q a)) * w a :=
  le_of_tendsto_of_tendsto' ((tendsto_sectionPrice w H hzero hmove p).dist
    (tendsto_sectionPrice w H hzero hmove q)) (tendsto_sectionCost w p q)
    (fun n ↦ hmove n _ _)

def representative (x : Space (U := U) (X := X) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

theorem point_representative (x : Space (U := U) (X := X) (o := o)) :
    point (representative x) = x := (SeparationQuotient.surjective_mk x).choose_spec

/-- The ultralimit price at a placement of points of the separated metric ultralimit. -/
def metricLimitPrice (H : (n : ℕ) → (A → X n) → ℝ)
    (q : A → Space (U := U) (X := X) (o := o)) : ℝ :=
  sectionPrice H (representative ∘ q)

/-- For any bounded representatives of the placed indices, the prices
converge to their value on the separated metric ultralimit. -/
theorem tendsto_metricLimitPrice (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p : A → Bounded U X o) :
    Tendsto (fun n ↦ H n (fun a ↦ (p a).val n)) (U : Filter ℕ)
      (𝓝 (metricLimitPrice H (point ∘ p))) := by
  have h := dist_sectionPrice_le w H hzero hmove p (representative ∘ point ∘ p)
  simp only [Function.comp_apply, point_representative, dist_self, zero_mul, Finset.sum_const_zero,
    dist_le_zero] at h
  rw [metricLimitPrice, ← h]
  exact tendsto_sectionPrice w H hzero hmove p

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Crossing
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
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

/-- An ordered description of an unoriented wire between distinct sites. -/
structure Wire (I : Type*) where
  left : I
  right : I
  distinct : left ≠ right
  width : ℕ

/-- A local index has one bit per wire bit at an endpoint and no bits elsewhere. -/
abbrev Wire.Leg (e : Wire I) (i : I) :=
  {_t : Fin e.width // i = e.left ∨ i = e.right} → Bool

/-- The two endpoints see the same string. -/
def Wire.basisTerm (e : Wire I) (s : Fin e.width → Bool) (i : I) : e.Leg i :=
  fun t => s t.val

/-- On basis terms, a tensor direct sum tags every site's input by the same summand. -/
def sumBasis {L : Type*} {S : L → Type*} {A : L → I → Type*}
    (term : ∀ l, S l → ∀ i, A l i) (s : Σ l, S l) (i : I) : Σ l, A l i :=
  ⟨s.1, term s.1 s.2 i⟩

/-- A basis term of a grouped power chooses the terms of the factors independently. -/
def powerBasis {S : Type*} {A : I → Type*}
    (term : S → ∀ i, A i) (j : ℕ) (s : Fin j → S) (i : I) : Fin j → A i :=
  fun t => term (s t) i

/-- Direct sum of identical copies, recording the copy index at every site. -/
def copiesBasis {S : Type*} {A : I → Type*}
    (term : S → ∀ i, A i) (K : ℕ) (s : Fin K × S) (i : I) : Fin K × A i :=
  (s.1, term s.2 i)

/-- The leaf matrices of a network may jointly read all strings on incident wires. -/
abbrev LocalTables {B : I → Type*} {j : ℕ} (wires : Fin j → Wire I) (F : Type*) :=
  ∀ i, B i → ((t : Fin j) → (wires t).Leg i) → F

/-- Coefficients of a network, obtained by contracting one shared index for each wire. -/
def network {B : I → Type*} {j : ℕ} (wires : Fin j → Wire I)
    (T : LocalTables (B := B) wires F) (x : ∀ i, B i) : F :=
  ∑ s : (t : Fin j) → (Fin (wires t).width → Bool),
    ∏ i, T i (x i) (fun t => (wires t).basisTerm (s t) i)

/-- The tensor in the strict comparison step, in the coordinate bases of its direct
sums and grouped tensor powers. -/
def copiesOfWirePower {E : Type*} [Fintype E] (wires : E → Wire I) (K j : ℕ) :=
  basisTensor (F := F) (copiesBasis (powerBasis (sumBasis fun l => (wires l).basisTerm) j) K)

/-- Ordinary local-matrix restriction from the tensor used in strict comparison. -/
def RestrictsWirePower {B : I → Type*} {E : Type*} [Fintype E]
    (X : (∀ i, B i) → F) (wires : E → Wire I) (K j : ℕ) : Prop :=
  IsRestriction X (copiesOfWirePower wires K j)

/-- With sites placed in a metric space, supply its distance for `length`. -/
def wireCost (length : I → I → ℝ) (e : Wire I) : ℝ :=
  e.width * length e.left e.right

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_NatSpectralExponent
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
theorem spectral_natCast_one_le (n : ℕ) (hn : 0 < n) : 1 ≤ v (n : A) := by
  simpa using hmono (a := 1) (b := n) (by decide) hn

include hmono in
theorem spectral_natCast_logb_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    logb 2 (v (a : A)) ≤ logb 2 (v (b : A)) :=
  logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast zero_lt_one.trans_le (spectral_natCast_one_le v hmono a ha))
    (by exact_mod_cast hmono ha hab)

include hmono in
/-- The logarithmic price of the `n`-diagonal is the binary price times
`log₂ n`. -/
theorem spectral_natCast_logb (n : ℕ) (hn : 0 < n) :
    logb 2 (v (n : A)) = logb 2 (v (2 : A)) * logb 2 n := by
  refine dimension_price_eq_logb (p := fun i => logb 2 (v (i : A)))
    (fun _ _ => spectral_natCast_logb_mono v hmono) (by simp) ?_ hn
  intro i j hi hj
  have hpos {k : ℕ} (hk : 0 < k) : (v (k : A) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (spectral_natCast_one_le v hmono k hk)).ne'
  rw [Nat.cast_mul, map_mul, NNReal.coe_mul, logb_mul (hpos hi) (hpos hj)]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_StrictComparison
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selecting a summand by amplified strict comparison

In this file addition in `T` denotes tensor product of nonzero tensors, so a
logarithmic price is an additive homomorphism. Ordinary sums and restrictions
remain separate relations. We use the consequence of strict comparison obtained
by expanding a restriction of `K` direct copies of a tensor power and dropping
the zero images. The constant `K` may vary with the initial power `k`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

variable {T : Type*} [AddCommMonoid T]

/-- The expanded conclusion of strict spectral comparison for a finite direct sum.
Every nonzero summand in the target is the image of a word of length `n` in the
sources. Its price will be bounded using restriction monotonicity. -/
def ExpandedStrictComparison (spectrum : Set (T →+ ℝ))
    (restricts : T → T → Prop) (ordinarySum : T → (L : ℕ) → (Fin L → T) → Prop) : Prop :=
  ∀ {J : ℕ} (X : T) (Y : Fin J → T), 0 < J →
    (∀ f ∈ spectrum, ∃ i, f X < f (Y i)) →
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      ∃ L : ℕ, 0 < L ∧ L ≤ K * J ^ n ∧ ∃ Z : Fin L → T,
        ordinarySum (n • X) L Z ∧
        ∀ l, ∃ w : Fin n → Fin J, restricts (Z l) (∑ t, Y (w t))

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_RawLogPrice
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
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

/-- The positivity needed when taking the logarithm of a nonzero tensor. -/
theorem one_le_raw_spectralValue (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ φ.val (ofRaw X) :=
  one_le_spectral_value φ (X.one_restricts_of_nonzero h)

/-- The zero tensor has price zero. -/
theorem rawLogPrice_zero (c : ℝ) (X : Raw.{v} I K) (h : X.coeff = 0) :
    rawLogPrice φ c X = 0 := by
  simp [rawLogPrice, (ofRaw_eq_zero_iff X).mpr h, φ.property.1]

/-- At a nonnegative scale every tensor has nonnegative price. -/
theorem rawLogPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (X : Raw.{v} I K) :
    0 ≤ rawLogPrice φ c X := by
  by_cases h : X.coeff = 0
  · rw [rawLogPrice_zero φ c X h]
  · apply mul_nonneg hc (Real.logb_nonneg (by norm_num) _)
    exact_mod_cast one_le_raw_spectralValue φ X h

/-- Scaled log price respects the actual local-matrix restriction preorder,
including when a restriction annihilates the input. -/
theorem rawLogPrice_mono {c : ℝ} (hc : 0 ≤ c) {X Y : Raw.{v} I K}
    (h : X.Restricts Y) : rawLogPrice φ c X ≤ rawLogPrice φ c Y := by
  by_cases hX : X.coeff = 0
  · rw [rawLogPrice_zero φ c X hX]
    exact rawLogPrice_nonneg φ hc _
  · apply mul_le_mul_of_nonneg_left _ hc
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X hX)
    · exact_mod_cast φ.property.2.2.2.2 (ofRaw X) (ofRaw Y) h

/-- Multiplicativity of a normalized point gives additivity of price on nonzero
tensor factors. -/
theorem rawLogPrice_mul (c : ℝ) (X Y : Raw.{v} I K)
    (hX : X.coeff ≠ 0) (hY : Y.coeff ≠ 0) :
    rawLogPrice φ c (X.mul Y) = rawLogPrice φ c X + rawLogPrice φ c Y := by
  have pos (T : Raw.{v} I K) (h : T.coeff ≠ 0) : (φ.val (ofRaw T) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (one_le_raw_spectralValue φ T h)).ne'
  simp only [rawLogPrice, ofRaw_mul, φ.property.2.2.2.1, NNReal.coe_mul,
    Real.logb_mul (pos X hX) (pos Y hY), mul_add]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_DiagonalEmbedding
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Embedding the labels of a diagonal tensor -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe u v w

variable (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [CommSemiring K]
variable {α β : Type v} [Fintype α] [Fintype β]

/-- Coordinate projections at every site restrict a diagonal to an embedded label set. -/
theorem diagonal_restricts_of_embedding (e : α ↪ β) :
    (diagonal I K α).Restricts (diagonal I K β) := by
  classical
  unfold Restricts diagonal
  refine ⟨fun _ a b => if b = e a then 1 else 0, fun x => ?_⟩
  simp_rw [Fintype.prod_boole]
  have heq (y : I → β) : (∀ i, y i = e (x i)) ↔ y = fun i => e (x i) :=
    funext_iff.symm
  simp only [heq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, if_true]
  let i₀ : I := Classical.choice inferInstance
  rw [Finset.sum_eq_single (x i₀), Finset.sum_eq_single (e (x i₀))]
  · simp [funext_iff]
  · intro b _ hb
    exact ite_eq_right fun h => (hb (congrFun h i₀).symm).elim
  · simp
  · intro a _ ha
    exact ite_eq_right fun h => (ha (congrFun h i₀).symm).elim
  · simp

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteTensor_TensorGrouping
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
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

section Logarithms

variable {A B : Type} {F : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} B F → _ → Prop))

/-- A grouped diagonal, including a wire with arbitrary endpoints, has log price
equal to its binary price times the base-two logarithm of its dimension. -/
theorem rawLogPrice_group_diagonal (σ : A → B) (c : ℝ) {α : Type} [Fintype α] [Nonempty α] :
    rawLogPrice φ c ((Raw.diagonal A F α).group σ) =
      rawLogPrice φ c ((Raw.diagonal A F (Fin 2)).group σ) * Real.logb 2 (Fintype.card α) := by
  let v : TensorClass.{0} A F →* ℝ≥0 := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (groupMulHom σ)
  have hv : ∀ {m n : ℕ}, 0 < m → m ≤ n → v m ≤ v n := by
    intro m n _ h
    apply φ.property.2.2.2.2
    apply groupClass_mono σ
    rw [← ofRaw_diagonal_fin_eq_natCast A F m, ← ofRaw_diagonal_fin_eq_natCast A F n]
    exact Raw.diagonal_restricts_of_embedding A F (Fin.castLEEmb h)
  have h := spectral_natCast_logb v hv (Fintype.card α) Fintype.card_pos
  have eval (β : Type) [Fintype β] : φ.val (ofRaw ((Raw.diagonal A F β).group σ)) =
      v (Fintype.card β : TensorClass.{0} A F) := by
    rw [← ofRaw_diagonal_eq_natCast A F β]
    rfl
  rw [rawLogPrice, rawLogPrice, eval α, eval (Fin 2), Fintype.card_fin, Nat.cast_ofNat, h, mul_assoc]

end Logarithms
end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SpectralDiagonal
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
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

/-- On an injective placement equivalent nonzero tensors have equal prices. -/
theorem price_eq_of_class_eq {I : Type} [Fintype I] [Nonempty I] (p : I ↪ X)
    {T V : Raw.{0} I K} (he : ofRaw T = ofRaw V) : P.price T p = P.price V p := by
  cases subsingleton_or_nontrivial I with
  | inl hs =>
    let i : I := Classical.choice inferInstance
    have e : (p : I → X) = fun _ ↦ p i := funext (fun j ↦ congrArg p (Subsingleton.elim j i))
    rw [e, P.collapsed, P.collapsed]
  | inr ht =>
    by_cases hT : T.coeff = 0
    · have hV := (ofRaw_eq_zero_iff V).mp (he.symm.trans ((ofRaw_eq_zero_iff T).mpr hT))
      rw [P.zero_tensor T hT, P.zero_tensor V hV]
    · have hV : V.coeff ≠ 0 := fun h ↦ hT ((ofRaw_eq_zero_iff T).mp
        (he.trans ((ofRaw_eq_zero_iff V).mpr h)))
      obtain ⟨φ, hφ⟩ := P.normalized p
      rw [hφ T hT, hφ V hV, he]

/-- The price of the binary full diagonal on any nonempty list of labels
depends only on the occupied set. This includes all collisions. -/
theorem price_binaryDiagonal_eq {I : Type} [Fintype I] [Nonempty I] (p : I → X) :
    P.price (Raw.diagonal I K (Fin 2)) p = P.diagonal (Finset.univ.image p) := by
  let S := Finset.univ.image p
  have hS : S.Nonempty := Finset.univ_nonempty.image p
  let x : Fin S.card ↪ X := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let σ (i : I) := S.equivFin ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
  have hσ : Function.Surjective σ := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.equivFin.symm j).property
    refine ⟨i, S.equivFin.symm.injective ?_⟩
    exact Subtype.ext (by simpa only [σ, Equiv.symm_apply_apply] using hi)
  have hp : p = x ∘ σ := funext (fun i ↦ by simp [x, σ])
  have : Nonempty (Fin S.card) := ⟨σ (Classical.choice inferInstance)⟩
  change P.price _ p = P.diagonal S
  rw [diagonal, ite_eq_left hS, hp, P.group]
  apply P.price_eq_of_class_eq x
  change groupClass σ (ofRaw (Raw.diagonal I K (Fin 2))) = _
  rw [ofRaw_diagonal_fin_eq_natCast, ofRaw_diagonal_fin_eq_natCast]
  exact map_natCast (groupRingHom σ hσ) 2

@[simp] theorem diagonal_singleton (x : X) : P.diagonal {x} = 0 := by
  have h := P.price_binaryDiagonal_eq (fun _ : Unit ↦ x)
  rw [P.collapsed, Finset.image_const Finset.univ_nonempty] at h
  exact h.symm

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Book_BookBlowup
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pointed blow-ups with placement prices

A transport-controlled price on a finite list of sites descends to the pointed
metric ultralimit. Its value is the limit for every bounded representative
of a placement, so one can use the explicit page and geodesic representatives.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open HyperbolicObstruction Filter
open scoped Topology Classical

variable {X : Type*} [MetricSpace X]

/-- Blow-up at `o` along positive scales `s n`, with distances divided by `s n`. -/
abbrev Blowup (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X) :=
  MetricLimit.Space (U := ω) (X := fun n ↦ MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X)
    (o := fun _ ↦ ⟨o⟩)

/-- CAT(0) comparison holds in the pointed blow-up. -/
theorem blowup_catZero (hX : CATZero X) (ω : Ultrafilter ℕ) {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (o : X) : CATZero (Blowup ω hs o) :=
  MetricLimit.catZero (fun _ ↦ MetricScale.catZero hX)

/-- Bounded representatives in the rescaled spaces. -/
abbrev BlowupSection (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X) :=
  MetricLimit.Bounded ω (fun n ↦ MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X) (fun _ ↦ ⟨o⟩)

variable (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X)

noncomputable def representative (b : Blowup ω hs o) : BlowupSection ω hs o :=
  (SeparationQuotient.surjective_mk b).choose

theorem representative_point (b : Blowup ω hs o) :
    MetricLimit.point (representative ω hs o b) = b :=
  (SeparationQuotient.surjective_mk b).choose_spec

theorem section_dist_tendsto (p q : BlowupSection ω hs o) :
    Tendsto (fun n ↦ dist (p.val n).val (q.val n).val / s n) (ω : Filter ℕ)
      (𝓝 (dist (MetricLimit.point p) (MetricLimit.point q))) := by
  simpa only [div_eq_inv_mul, ← MetricScale.dist_eq] using MetricLimit.tendsto_point_dist p q

/-- A single diagonal price on all finite subsets of the blow-up. -/
noncomputable def blowupDiagonal (δ : Finset X → ℝ) (S : Finset (Blowup ω hs o)) : ℝ :=
  limUnder (ω : Filter ℕ) (fun n ↦ δ (S.image fun b ↦ ((representative ω hs o b).val n).val) / s n)

/-- The spectral prices on the complete list of sites of the pointed blow-up,
obtained from the field's original spectral prices at each rescaling. -/
noncomputable def blowupSpectralPrices {K : Type*} [Field K] (H : SpectralPlacementPrices K X) :
    SpectralPlacementPrices K (Blowup ω hs o) :=
  H.blowup ω s hs (fun n b ↦ ((representative ω hs o b).val n).val)
    (MetricLimit.point (⟨fun _ ↦ ⟨o⟩, 0, fun _ ↦ by simp⟩ : BlowupSection ω hs o))
    (fun p q ↦ by simpa only [representative_point] using
      section_dist_tendsto ω hs o (representative ω hs o p) (representative ω hs o q))

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GaussianAbsolute
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolute first moment of the standard Gaussian -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Real Set

section

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TriangleWidth
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian mean width of segments and triangles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalized_integral_abs_inner (x : E) :
    Real.sqrt (2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian E) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian E)) =
      ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

theorem twice_range_of_three (a b c : ℝ) :
    2 * (max a (max b c) + max (-a) (max (-b) (-c))) =
      |a - b| + |b - c| + |c - a| := by
  grind [abs_eq_max_neg]

theorem integral_precomp_neg (f : E → ℝ) (hf : AEStronglyMeasurable f (stdGaussian E)) :
    (∫ u, f (-u) ∂(stdGaussian E)) = ∫ u, f u ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian E).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]

/-- The Gaussian mean width of three vertices equals their half-perimeter, allowing
repeated or collinear vertices. -/
theorem meanWidth_triangle [DecidableEq E] (a b c : E) :
    meanWidth {a, b, c} (Finset.insert_nonempty _ _) =
      (dist a b + dist b c + dist c a) / 2 := by
  let f (u : E) := max ⟪u, a⟫ (max ⟪u, b⟫ ⟪u, c⟫)
  have hproj (v : E) : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  have hf : Integrable f (stdGaussian E) := (hproj a).sup ((hproj b).sup (hproj c))
  have hf' : Integrable (fun u ↦ f (-u)) (stdGaussian E) := by
    simp only [f, inner_neg_left]
    exact (hproj a).neg.sup ((hproj b).neg.sup (hproj c).neg)
  have hwidth (u : E) :
      2 * (f u + f (-u)) = |⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫| := by
    simpa only [f, inner_neg_left, inner_sub_right] using
      twice_range_of_three ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫
  have heq := congrArg (fun g : E → ℝ ↦ ∫ u, g u ∂(stdGaussian E)) (funext hwidth)
  rw [integral_const_mul, integral_add hf hf', integral_precomp_neg f hf.aestronglyMeasurable,
    integral_add ((hproj (a - b)).abs.fun_add (hproj (b - c)).abs) (hproj (c - a)).abs,
    integral_add (hproj (a - b)).abs (hproj (b - c)).abs] at heq
  have hs : support {a, b, c} (Finset.insert_nonempty _ _) = f := by
    funext u
    simp only [support, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, f]
  unfold meanWidth
  rw [hs]
  simp only [dist_eq_norm]
  linarith only [congrArg (Real.sqrt (2 * Real.pi) * ·) heq,
    normalized_integral_abs_inner (a - b), normalized_integral_abs_inner (b - c),
    normalized_integral_abs_inner (c - a)]

/-- A segment has normalized mean width equal to its length. -/
theorem meanWidth_pair [DecidableEq E] (a b : E) :
    meanWidth {a, b} (Finset.insert_nonempty _ _) = dist a b := by
  simpa [dist_comm b a] using meanWidth_triangle a b b

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Book_BookNormal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The outward increment in the three-page construction

Section `sec:book` compares two sphere integrals at an exterior differentiability
point. A strict violation at a test normal persists on a neighborhood of
positive sphere measure. Testing the entire ray of lifted normals then forces
the gradient to have norm one and nonnegative outward component.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean space of the tangent construction, with one extra coordinate. -/
abbrev Lift (E : Type*) := WithLp 2 (E × ℝ)

/-- The sphere on which the normal cones are measured. -/
abbrev LiftSphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : Lift E) 1

/-- Embed the page in the first coordinates of the tangent construction. -/
def horizontal (v : E) : Lift E := WithLp.toLp 2 (v, 0)

/-- The Euclidean representative of the tangent direction toward the other page. -/
noncomputable def liftedDirection (g : E) (r : ℝ) : Lift E :=
  r • WithLp.toLp 2 (-g, Real.sqrt (1 - ‖g‖ ^ 2))

/-- The sphere directions in which `y` dominates the common inner cube `K`. -/
def normalCone (K : Set E) (y : E) : Set (LiftSphere E) :=
  {n | ∀ z ∈ K, ⟪(n : Lift E), horizontal (z - y)⟫_ℝ ≤ 0}

/-- The outward width increment per test normal. -/
noncomputable def outwardWeight (e : E) (n : LiftSphere E) : ℝ :=
  max 0 ⟪(n : Lift E), horizontal e⟫_ℝ

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Book_BookMarginal
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two outward width increments

For a finite configuration containing the origin, dilating its old sites sends
the width increment for a new site to an integral on the normal cone.
Submodularity lets us include the additional tangent direction in this cone
when the contracted sites can be added at no cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace Book

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace Classical

section Width

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The limit of the width increment, integrated over the supporting directions. -/
def sphereMarginal [MeasurableSpace (Metric.sphere (0 : V) 1)]
    (σ : Measure (Metric.sphere (0 : V) 1)) (S : Finset V) (v : V) : ℝ :=
  ∫ n in Subtype.val ⁻¹' normalConeAtZero S, max 0 ⟪(n : V), v⟫_ℝ ∂σ

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The finite width difference from adjoining `v` to `a • S`. -/
def widthIncrement (S : Finset V) (hS : S.Nonempty) (v : V) (a : ℝ) : ℝ :=
  meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
    meanWidth (S.image (a • ·)) (hS.image _)

end Width

section CornerCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The occupied origin and the centered corners of the common cube. -/
def centeredCorners (C : Finset E) (y : E) : Finset (Lift E) :=
  insert 0 (C.image fun z => horizontal (z - y))

end CornerCone

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Book_BookPriceFlat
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

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The finite old configuration includes the center `y`, the points of `C`
in the chart, and the point `x` in the other page. -/
def oldConfiguration {X : Type*} (c : E → X) (x : X) (C : Finset E) (y : E) : Finset X :=
  insert x ((insert y C).image c)

variable {X : Type*}

/-- The contracted configuration at fraction `t`, based at the chart point `y`. -/
def contractedSites (γ : X → X → ℝ → X) (y : X) (P : Finset X) (t : ℝ) : Finset X :=
  insert y (P.image fun q => γ y q t)

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FacetChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cross distances in the doubled Euclidean cubes

The normal-cone comparison is needed only at interior differentiability
points above the facet, for feet in the relative interior and positive
heights. The lower bound then extends to the entire closed slab.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SharpIntegralFillings Book MeasureTheory Filter Set
open scoped InnerProductSpace Topology

section

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
variable [MeasurableSpace (LiftSphere (EuclideanSpace ℝ ι))] [BorelSpace (LiftSphere (EuclideanSpace ℝ ι))]

/-- The sphere integral comparison of the outward-increment argument, stated
in the coordinates of the doubled cube. Here `f` measures the distance to a
fixed point on the other page. -/
def FacetOutwardComparison (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) (i : ι) (f : (EuclideanSpace ℝ ι) → ℝ) : Prop :=
  ∀ y ∈ interior (coordinateCube ι 2), 1 < y i → 0 < f y → DifferentiableAt ℝ f y →
    ∫ n in normalCone (coordinateCube ι 1) y, outwardWeight (EuclideanSpace.single i 1) n ∂σ ≤
    ∫ n in normalCone (coordinateCube ι 1) y ∩
      {n | ⟪(n : Lift (EuclideanSpace ℝ ι)), liftedDirection (gradient f y) (f y)⟫_ℝ ≤ 0},
      outwardWeight (EuclideanSpace.single i 1) n ∂σ

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FlatHullEmbedding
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

/-- The convex hull of the horizontal copy of `E` and the point `(a,H)` in the
Euclidean product of `E` with a line. -/
def flatApexHull (a : E) (H : ℝ) : Set (WithLp 2 (E × ℝ)) :=
  convexHull ℝ (insert (WithLp.toLp 2 (a, H)) (range (fun v : E ↦ WithLp.toLp 2 (v, (0 : ℝ)))))

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Book_BookTangentLimit
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tangent flat and the point on the other page in the metric ultralimit

In the pointed ultralimit with distances divided by `hₙ`, the points with
coordinates `y + hₙ v` realize a whole Euclidean flat. The points at fraction
`hₙ M` on the geodesic toward `x` realize the point `b_M` in `eq:book-tangent`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
  {U : Set E} {φ : E → X} (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
  {y : E} (hy : U ∈ 𝓝 y)

/-- The bounded representative of a page direction, using the center until
the coordinates are inside the patch. -/
noncomputable def pageSection (v : E) : BlowupSection ω hs (φ y) := by
  classical
  refine ⟨fun n ↦ ⟨if y + s n • v ∈ U then φ (y + s n • v) else φ y⟩, ‖v‖, fun n ↦ ?_⟩
  rw [MetricScale.dist_eq]
  dsimp only
  split_ifs with hn
  · rw [hφ y (mem_of_mem_nhds hy) _ hn, dist_comm, dist_eq_norm]
    simp [norm_smul, Real.norm_of_nonneg (hs n).le, (hs n).ne']
  · simp

/-- The page coordinates in the pointed ultralimit. -/
noncomputable def tangentFlat (v : E) : Blowup ω hs (φ y) :=
  MetricLimit.point (pageSection ω hs hφ hy v)

variable (hX : CATZero X) (x : X) {M : ℝ} (hM : 0 ≤ M)

/-- The bounded representative on the segment to the fixed ambient point. -/
noncomputable def raySection : BlowupSection ω hs (φ y) := by
  classical
  refine ⟨fun n ↦ ⟨if s n * M ≤ 1 then CATZero.segment hX (φ y) x (s n * M) else φ y⟩,
    M * dist (φ y) x, fun n ↦ ?_⟩
  rw [MetricScale.dist_eq]
  dsimp only
  split_ifs with hn
  · rw [CATZero.segment_left hX (φ y) x ⟨mul_nonneg (hs n).le hM, hn⟩]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hs n).ne', one_mul]
  · simpa using mul_nonneg hM (dist_nonneg (x := φ y) (y := x))

/-- The manuscript's `b_M` in the metric ultralimit. -/
noncomputable def tangentRayPoint : Blowup ω hs (φ y) :=
  MetricLimit.point (raySection ω hs hX x hM)

variable (hω : (ω : Filter ℕ) ≤ atTop) (h₀ : Tendsto s atTop (𝓝 0))

include hy h₀ in
theorem eventually_in_patch (v : E) : ∀ᶠ n in atTop, y + s n • v ∈ U := by
  have hlim : Tendsto (fun n ↦ y + s n • v) atTop (𝓝 y) := by
    simpa using (h₀.smul_const v).const_add y
  exact hlim hy

include hω h₀ in
/-- The rescaled page gives an isometric copy of the entire Euclidean space. -/
theorem isometry_tangentFlat : Isometry (tangentFlat ω hs hφ hy) := by
  classical
  apply Isometry.of_dist_eq
  intro v w
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist _ _)
  apply (tendsto_const_nhds (x := dist v w)).congr'
  filter_upwards [hω (eventually_in_patch hy h₀ v), hω (eventually_in_patch hy h₀ w)]
    with n hv hw
  rw [MetricScale.dist_eq]
  dsimp only [pageSection]
  rw [ite_eq_left hv, ite_eq_left hw, hφ _ hv _ hw, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (hs n).le, ← mul_assoc,
    inv_mul_cancel₀ (hs n).ne', one_mul]

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CubeGrid
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite approximations to the doubled coordinate cube

At every mesh size one can retain the center and all the doubled corners.
Chosen grid approximations of cube points converge as the mesh goes to zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Metric
open scoped Topology

section

variable {ι : Type*} [Fintype ι]

theorem exists_cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) :
    ∃ s : Finset (EuclideanSpace ℝ ι),
      (s : Set _) ⊆ coordinateCube ι 2 ∧ 0 ∈ s ∧
      (∀ z ∈ coordinateCubeCorners ι 1, (2 : ℝ) • z ∈ s) ∧
      ∀ x ∈ coordinateCube ι 2, ∃ y ∈ s, dist x y < 1 / ((n : ℝ) + 1) := by
  classical
  obtain ⟨t, hsub, hfin, hcov⟩ :=
    (isCompact_coordinateCube (ι := ι) 2).finite_cover_balls
      (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  let corners := (coordinateCubeCorners ι 1).image (fun z ↦ (2 : ℝ) • z)
  have hcsub : (coordinateCubeCorners ι 1 : Set _) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (by norm_num : 0 ≤ (1 : ℝ))]
    exact subset_convexHull _ _
  refine ⟨insert 0 (corners ∪ hfin.toFinset), ?_, Finset.mem_insert_self .., ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · intro i
      norm_num
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_image.mp h with ⟨z, hz, rfl⟩
      intro i
      have hi := hcsub hz i
      change -2 ≤ 2 * z i ∧ 2 * z i ≤ 2
      constructor <;> linarith [hi.1, hi.2]
    · exact hsub (hfin.mem_toFinset.mp h)
  · intro z hz
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  · intro x hx
    obtain ⟨y, hy, he⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hy)), he⟩

/-- A finite mesh of the doubled coordinate cube, including its center and doubled corners. -/
noncomputable def cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) : Finset (EuclideanSpace ℝ ι) :=
  (exists_cubeGrid ι n).choose

theorem cubeGrid_subset (ι : Type*) [Fintype ι] (n : ℕ) :
    (cubeGrid ι n : Set _) ⊆ coordinateCube ι 2 :=
  (exists_cubeGrid ι n).choose_spec.1

theorem zero_mem_cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) :
    0 ∈ cubeGrid ι n :=
  (exists_cubeGrid ι n).choose_spec.2.1

theorem double_corner_mem_cubeGrid (n : ℕ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ coordinateCubeCorners ι 1) : (2 : ℝ) • z ∈ cubeGrid ι n :=
  (exists_cubeGrid ι n).choose_spec.2.2.1 z hz

theorem exists_gridPoint (n : ℕ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ coordinateCube ι 2) :
    ∃ y ∈ cubeGrid ι n, dist x y < 1 / ((n : ℝ) + 1) :=
  (exists_cubeGrid ι n).choose_spec.2.2.2 x hx

/-- Choose a nearby grid point for each point of the cube, fixing all grid points. -/
noncomputable def gridPoint (n : ℕ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical
  exact if x ∈ cubeGrid ι n then x else
    if hx : x ∈ coordinateCube ι 2 then (exists_gridPoint n hx).choose else 0

theorem gridPoint_eq_of_mem {n : ℕ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cubeGrid ι n) : gridPoint n x = x := by
  classical
  simp [gridPoint, hx]

theorem gridPoint_mem (n : ℕ) (x : EuclideanSpace ℝ ι) :
    gridPoint n x ∈ cubeGrid ι n := by
  classical
  by_cases hx : x ∈ cubeGrid ι n
  · rwa [gridPoint_eq_of_mem hx]
  by_cases hc : x ∈ coordinateCube ι 2
  · simpa [gridPoint, hx, hc] using (exists_gridPoint n hc).choose_spec.1
  · simpa [gridPoint, hx, hc] using zero_mem_cubeGrid ι n

theorem dist_gridPoint_lt (n : ℕ) {x : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) :
    dist (gridPoint n x) x < 1 / ((n : ℝ) + 1) := by
  classical
  by_cases h : x ∈ cubeGrid ι n
  · rw [gridPoint_eq_of_mem h, dist_self]
    positivity
  · simpa [dist_comm x, gridPoint, h, hx] using (exists_gridPoint n hx).choose_spec.2

theorem tendsto_gridPoint {x : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) :
    Tendsto (fun n ↦ gridPoint n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
  exact h.mono fun n hn ↦ (dist_gridPoint_lt n hx).trans hn

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DoubledCubes
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two doubled cubes in the pointed metric ultralimit

The input to this construction is the pair of finite grids after private wire
prices have doubled. Grid points are indexed in doubled coordinates in `[-2,2]^ι`,
so their distances within each grid are the ordinary Euclidean distances of the
indices. Every inner corner comes with a common auxiliary site whose distances
to the center and the two copies of the corresponding outer corner are bounded.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set HyperbolicObstruction SharpIntegralFillings
open scoped Topology

section

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]

/-- Metric data from the finite configurations produced by doubling on successively finer grids. -/
structure DoubledGridFamily (ι : Type*) [Fintype ι] {X : ℕ → Type*}
    [∀ n, MetricSpace (X n)] (o : ∀ n, X n) where
  site : ∀ n, Bool → (cubeGrid ι n) → X n
  center : ∀ n k, site n k ⟨0, zero_mem_cubeGrid ι n⟩ = o n
  wire : ∀ n k x y, dist (site n k x) (site n k y) = dist (x : EuclideanSpace ℝ ι) y
  auxiliary : ∀ n z (hz : z ∈ coordinateCubeCorners ι 1), ∃ p : X n,
    dist (o n) p ≤ ‖z‖ ∧ ∀ k, dist (site n k ⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩) p ≤ ‖z‖

namespace DoubledGridFamily

variable {o : ∀ n, X n} (G : DoubledGridFamily ι o) (U : Ultrafilter ℕ)

/-- The bounded sequence of approximating points for a fixed point of either chart. -/
noncomputable def gridSection (k : Bool) (x : EuclideanSpace ℝ ι) : MetricLimit.Bounded U X o where
  val n := G.site n k ⟨_, gridPoint_mem n x⟩
  bound := by
    obtain ⟨R, hR⟩ := (isCompact_coordinateCube (ι := ι) 2).isBounded.subset_closedBall 0
    refine ⟨R, fun n ↦ ?_⟩
    rw [← G.center n k, G.wire, dist_comm]
    exact hR (cubeGrid_subset ι n (gridPoint_mem n x))

theorem gridSection_at_grid {n : ℕ} (k : Bool) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cubeGrid ι n) : (G.gridSection U k x).val n = G.site n k ⟨x, hx⟩ :=
  congrArg (G.site n k) (Subtype.ext (gridPoint_eq_of_mem hx))

/-- Each chart of the doubled cube in the same pointed metric ultralimit. -/
noncomputable def chart (k : Bool) (x : EuclideanSpace ℝ ι) :
    MetricLimit.Space (U := U) (X := X) (o := o) := MetricLimit.point (G.gridSection U k x)

/-- The whole doubled cube appears isometrically, by convergence of the grid coordinates. -/
theorem chart_dist (hU : (U : Filter ℕ) ≤ atTop) (k : Bool)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) (hy : y ∈ coordinateCube ι 2) :
    dist (G.chart U k x) (G.chart U k y) = dist x y := by
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist (G.gridSection U k x) (G.gridSection U k y))
  exact (((tendsto_gridPoint hx).dist (tendsto_gridPoint hy)).mono_left hU).congr
    (fun n ↦ (G.wire n k ⟨_, gridPoint_mem n x⟩ ⟨_, gridPoint_mem n y⟩).symm)

/-- The two ultralimit charts of the doubled cube agree at every point of the inner cube. -/
theorem charts_agree (hU : (U : Filter ℕ) ≤ atTop) (hX : ∀ n, CATZero (X n)) :
    (coordinateCube ι 1).EqOn (G.chart U false) (G.chart U true) := by
  have hcat := isCAT0_of_catZero (MetricLimit.catZero (U := U) (o := o) hX)
  apply cat0_doubled_charts_agree_of_auxiliaries hcat
    (fun _ hx _ hy ↦ G.chart_dist U hU false hx hy) (fun _ hx _ hy ↦ G.chart_dist U hU true hx hy)
  · apply congrArg MetricLimit.point
    ext n
    rw [G.gridSection_at_grid U false (zero_mem_cubeGrid ι n),
      G.gridSection_at_grid U true (zero_mem_cubeGrid ι n), G.center, G.center]
  · intro z hz
    choose p hp htip using fun n ↦ G.auxiliary n z hz
    let aux : MetricLimit.Bounded U X o := ⟨p, ‖z‖, hp⟩
    refine ⟨MetricLimit.point aux, ?_, ?_⟩
    · apply le_of_tendsto' (MetricLimit.tendsto_point_dist (G.gridSection U false 0) aux)
      intro n
      rw [G.gridSection_at_grid U false (zero_mem_cubeGrid ι n), G.center]
      exact hp n
    · have h (k : Bool) : dist (G.chart U k ((2 : ℝ) • z)) (MetricLimit.point aux) ≤ ‖z‖ := by
        apply le_of_tendsto' (MetricLimit.tendsto_point_dist (G.gridSection U k _) aux)
        intro n
        rw [G.gridSection_at_grid U k (double_corner_mem_cubeGrid n hz)]
        exact htip n k
      exact ⟨h false, h true⟩

end DoubledGridFamily
end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridCornerPrice
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The mixed diagonal price on finite grids

Diminishing returns lets each page of a union be replaced by a nonempty
subset of equal diagonal price. For the doubled grids these subsets are the
center and outer corners, a fixed number of sites as the mesh is refined.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

section FiniteSets
variable {X : Type*} [DecidableEq X] {δ : Finset X → ℝ}

/-- Replacing two nonempty sets by larger sets of the same prices preserves
the price of their union, for a monotone intersecting-submodular price. -/
theorem union_price_eq_of_eq_on_subsets (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    {A B C D : Finset X} (hA : A.Nonempty) (hC : C.Nonempty)
    (hAB : A ⊆ B) (hCD : C ⊆ D) (eAB : δ A = δ B) (eCD : δ C = δ D) :
    δ (A ∪ C) = δ (B ∪ D) := by
  have h₁ := intersectingSubmodular_union_increment hs hm hA
    (Finset.subset_union_left (s₂ := C)) B
  rw [Finset.union_right_comm, Finset.union_eq_right.mpr hAB, eAB] at h₁
  have h₂ := intersectingSubmodular_union_increment hs hm hC
    (Finset.subset_union_right (s₁ := B)) D
  rw [Finset.union_assoc, Finset.union_eq_right.mpr hCD, eCD] at h₂
  exact le_antisymm (hm (hA.mono Finset.subset_union_left) (Finset.union_subset_union hAB hCD))
    (by linarith)

end FiniteSets

noncomputable section

open scoped Classical

namespace DoubledGridFamily

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {o : ∀ n, X n} (G : DoubledGridFamily ι o)

/-- The complete finite grid of sites on one doubled page. -/
def gridSites (n : ℕ) (k : Bool) : Finset (X n) :=
  Finset.univ.image (G.site n k)

end DoubledGridFamily
end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PermutationStretch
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

namespace PermutationStretch

variable {M R W Tag UB UC : Type*} {X : B → Type*} {Y : C → Type*}

/-- A power of a private tensor, keeping its power coordinates at the original sites. -/
def privatePower [Fintype M] (P : UB → (∀ b, X b) → K)
    (u : M → UB) (x : ∀ b, M → X b) : K := ∏ t, P (u t) (fun b => x b t)

/-- A common diagonal on the center and every site of one side of the book. -/
noncomputable def diagonalCoeff (w : W) (x : B → W) : K := by
  classical
  exact if ∀ b, x b = w then 1 else 0

/-- The coefficient of `X^⊗m`, with word coordinates grouped separately from the
coordinates of the two private powers. -/
def sharedPower [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K ((M → R) × (M → UB) × (M → UC))
      (∀ b, (M → R) × (M → X b)) (∀ c, (M → R) × (M → Y c)) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.1 (fun c => (y c).1) *
    privatePower P u.2.1 (fun b => (x b).2) * privatePower Q u.2.2 (fun c => (y c).2)

/-- Tag each permutation at the center and permute its power coordinates at each
site of `C`. Evaluating a coefficient with a fixed tag selects exactly its summand. -/
def tagged [Fintype M] (π : Tag → Equiv.Perm M)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (Tag × (M → R) × (M → UB) × (M → UC))
      (∀ b, (M → R) × (M → X b)) (∀ c, (M → R) × (M → Y c)) :=
  fun u x y => sharedPower P Q u.2 x
    (fun c => ((y c).1 ∘ π u.1, (y c).2 ∘ π u.1))

/-- The two private powers times two independent `W`-diagonals, one on each side. -/
def independent [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (W × W × (M → UB) × (M → UC))
      (∀ b, W × (M → X b)) (∀ c, W × (M → Y c)) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.2.1 (fun c => (y c).1) *
    privatePower P u.2.2.1 (fun b => (x b).2) * privatePower Q u.2.2.2 (fun c => (y c).2)

end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SiteRestrictionBridge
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

/-- The common site, followed by the two families of private sites. -/
abbrev BookSite (B C : Type*) := Unit ⊕ (B ⊕ C)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPlacement
attribute [-instance] _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three finite placements of the doubled-grid construction

The indices consist of one shared center, a private copy of every other grid
index on each side, and one auxiliary index for each inner corner. The shared
placement is `none` and the two private placements are `some false` and `some true`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The private list in each copy of the grid excludes its center. -/
abbrev NoncentralGrid (ι : Type*) [Fintype ι] (n : ℕ) :=
  {x : cubeGrid ι n // (x : EuclideanSpace ℝ ι) ≠ 0}

/-- The center, the two lists of noncentral grid indices, and the corner auxiliary indices. -/
abbrev DoubledGridSite (ι : Type*) [Fintype ι] (n : ℕ) :=
  BookSite (NoncentralGrid ι n) (NoncentralGrid ι n) ⊕ (coordinateCubeCorners ι 1)

/-- The common center index. -/
abbrev gridCenter : DoubledGridSite ι n := .inl (.inl ())

/-- Use the single center index for the origin in both grids. -/
def gridLabel (k : Bool) (x : cubeGrid ι n) : DoubledGridSite ι n :=
  if hx : (x : EuclideanSpace ℝ ι) = 0 then gridCenter else
    if k then .inl (.inr (.inr ⟨x,hx⟩)) else .inl (.inr (.inl ⟨x,hx⟩))

/-- The three placements in the manuscript's original unit cube. -/
def gridPlacement (page : Option Bool) : DoubledGridSite ι n → EuclideanSpace ℝ ι
  | .inl (.inl _) => 0
  | .inl (.inr (.inl x)) =>
    if page = none ∨ page = some false then (1 / 2 : ℝ) • (x.val : EuclideanSpace ℝ ι) else 0
  | .inl (.inr (.inr x)) =>
    if page = none ∨ page = some true then (1 / 2 : ℝ) • (x.val : EuclideanSpace ℝ ι) else 0
  | .inr z => if page = none then z.val else 0

@[simp] theorem gridPlacement_gridLabel (page : Option Bool) (k : Bool) (x : cubeGrid ι n) :
    gridPlacement page (gridLabel k x) =
      if page = none ∨ page = some k then (1 / 2 : ℝ) • (x : EuclideanSpace ℝ ι) else 0 := by
  cases k <;> by_cases hx : (x : EuclideanSpace ℝ ι) = 0 <;> simp [gridLabel, gridPlacement, gridCenter, hx]

/-- The upper sum of the three wire prices before doubling. -/
def sumPlacedWires (s t : DoubledGridSite ι n) : ℝ :=
  dist (gridPlacement none s) (gridPlacement none t) +
    dist (gridPlacement (some false) s) (gridPlacement (some false) t) +
    dist (gridPlacement (some true) s) (gridPlacement (some true) t)

/-- Exactly two placements retain the original distances of a private grid. -/
theorem sumPlacedWires_gridLabel (k : Bool) (x y : cubeGrid ι n) :
    sumPlacedWires (gridLabel k x) (gridLabel k y) = dist (x : EuclideanSpace ℝ ι) y := by
  cases k <;> simp [sumPlacedWires, dist_smul₀] <;> ring

/-- The finite metric family furnished by a doubled price with the private
equalities and the global upper bound on binary wires. -/
def doubledGridFamilyOfWires {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (p : ∀ n, DoubledGridSite ι n → X n)
    (hupper : ∀ n s t, dist (p n s) (p n t) ≤ sumPlacedWires s t)
    (hprivate : ∀ n k (x y : cubeGrid ι n), dist (p n (gridLabel k x)) (p n (gridLabel k y)) =
      sumPlacedWires (gridLabel k x) (gridLabel k y)) :
    DoubledGridFamily ι (fun n ↦ p n gridCenter) where
  site n k x := p n (gridLabel k x)
  center _ _ := by simp [gridLabel]
  wire n k x y := (hprivate n k x y).trans (sumPlacedWires_gridLabel k x y)
  auxiliary n z hz := by
    refine ⟨p n (.inr ⟨z, hz⟩), ?_, fun k ↦ ?_⟩
    · exact (hupper ..).trans (by simp [sumPlacedWires, gridPlacement])
    · apply (hupper ..).trans
      have he : (1 / 2 : ℝ) • (2 : ℝ) • z = z := by rw [smul_smul]; norm_num
      simp only [sumPlacedWires, gridPlacement_gridLabel, he]
      cases k <;> simp [gridPlacement]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPlacementSum
attribute [-instance] _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three original diagonal prices of a family of grid labels -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
open MeasureTheory

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The sum `a + b + c` on a binary diagonal, computed by the flat law in the original cube. -/
def sumPlacedDiagonal (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty) : ℝ :=
  meanWidth (S.image (gridPlacement none)) (hS.image _) +
    meanWidth (S.image (gridPlacement (some false))) (hS.image _) +
    meanWidth (S.image (gridPlacement (some true))) (hS.image _)

theorem sumPlacedDiagonal_pair (x y : DoubledGridSite ι n) :
    sumPlacedDiagonal {x,y} (Finset.insert_nonempty ..) = sumPlacedWires x y := by
  simp only [sumPlacedDiagonal, Finset.image_insert, Finset.image_singleton, meanWidth_pair, sumPlacedWires]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPlacementWidth
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mean widths of the finite doubled-grid placements

In each active grid, the corner labels attain all vertices of the unit cube,
and the remaining labels stay inside their convex hull. In an inactive grid
every label is placed at zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Set
open scoped Classical

section

variable (ι : Type*) [Fintype ι]

/-- Center and private labels of a grid in the finite doubling construction. -/
def gridLabels (n : ℕ) (k : Bool) : Finset (DoubledGridSite ι n) :=
  Finset.univ.image (gridLabel k)

/-- The common center and the corner labels of a single grid. -/
def cornerLabels (n : ℕ) (k : Bool) : Finset (DoubledGridSite ι n) :=
  insert gridCenter (Finset.univ.image (fun z : coordinateCubeCorners ι 1 ↦
    gridLabel k ⟨(2 : ℝ) • z.val, double_corner_mem_cubeGrid n z.property⟩))

theorem cornerLabels_nonempty (n : ℕ) (k : Bool) : (cornerLabels ι n k).Nonempty :=
  Finset.insert_nonempty _ _

theorem cornerLabels_subset_gridLabels (n : ℕ) (k : Bool) :
    cornerLabels ι n k ⊆ gridLabels ι n k := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact Finset.mem_image.mpr ⟨⟨0, zero_mem_cubeGrid ι n⟩, Finset.mem_univ _, by simp [gridLabel]⟩
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem gridLabels_nonempty (n : ℕ) (k : Bool) : (gridLabels ι n k).Nonempty :=
  (cornerLabels_nonempty ι n k).mono (cornerLabels_subset_gridLabels ι n k)

theorem gridPlacement_grid_mem (n : ℕ) (page : Option Bool) (k : Bool)
    {s : DoubledGridSite ι n} (hs : s ∈ gridLabels ι n k) :
    gridPlacement page s ∈ coordinateCube ι 1 := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
  rw [gridPlacement_gridLabel]
  split
  · intro j
    have hj := cubeGrid_subset ι n x.property j
    change -1 ≤ 1 / 2 * (x.val j) ∧ 1 / 2 * (x.val j) ≤ 1
    constructor <;> linarith [hj.1, hj.2]
  · intro j
    norm_num

theorem corners_subset_placed (n : ℕ) {page : Option Bool} {k : Bool}
    (hpage : page = none ∨ page = some k) :
    coordinateCubeCorners ι 1 ⊆ (cornerLabels ι n k).image (gridPlacement page) := by
  intro z hz
  let x : cubeGrid ι n := ⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩
  refine Finset.mem_image.mpr ⟨gridLabel k x, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩)
  · simp [x, hpage, smul_smul]

theorem placed_width_of_corners_subset (n : ℕ) (page : Option Bool)
    (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty)
    (hc : coordinateCubeCorners ι 1 ⊆ S.image (gridPlacement page))
    (hs : ∀ s ∈ S, gridPlacement page s ∈ coordinateCube ι 1) :
    meanWidth (S.image (gridPlacement page)) (hS.image _) = innerCubeWidth ι := by
  classical
  have ht : ((S.image (gridPlacement page)) : Set _) ⊆
      convexHull ℝ (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)) := by
    rw [convexHull_coordinateCubeCorners (by norm_num : 0 ≤ (1 : ℝ))]
    intro x hx
    obtain ⟨s, h, rfl⟩ := Finset.mem_image.mp hx
    exact hs s h
  have he := meanWidth_union_of_subset_convexHull (coordinateCubeCorners_nonempty ι 1) ht
  convert! he using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  have eq := (Finset.union_eq_right.mpr hc).symm
  convert! eq using 1
  all_goals try with_reducible_and_instances rfl
  congr! 3

theorem meanWidth_gridLabels_union (n : ℕ) (page : Option Bool) :
    meanWidth ((gridLabels ι n false ∪ gridLabels ι n true).image (gridPlacement page))
      (((gridLabels_nonempty ι n false).mono Finset.subset_union_left).image _) = innerCubeWidth ι := by
  refine placed_width_of_corners_subset ι n page (gridLabels ι n false ∪ gridLabels ι n true) ((gridLabels_nonempty ι n false).mono Finset.subset_union_left) ?_ ?_
  · obtain ⟨k, hk⟩ : ∃ k, page = none ∨ page = some k := by cases page <;> simp
    apply (corners_subset_placed ι n hk).trans
    apply Finset.image_mono
    apply (cornerLabels_subset_gridLabels ι n k).trans
    cases k
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact gridPlacement_grid_mem ι n page false h
    · exact gridPlacement_grid_mem ι n page true h

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DoubledGridPrices
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The diagonal prices in the finite doubled-grid construction

The inputs are the diagonal evaluations of the price selected by the doubling
theorem, after placement in a metric space preserving its wire distances. The
three old prices are written as the widths of their Euclidean placements. From
the private and joint equalities we compute the price of the fixed number of
corners and centers in every grid.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

/-- The diagonal consequences of doubling at `λ = 1`, for the three concrete
placements on the grids. Local distances are the binary wire prices. -/
structure DoubledGridPrices (ι : Type*) [Fintype ι] (X : ℕ → Type*) [∀ n, MetricSpace (X n)] where
  place : ∀ n, DoubledGridSite ι n → X n
  diagonal : ∀ n, Finset (X n) → ℝ
  wire : ∀ n x y, diagonal n {x, y} = dist x y
  mono : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → diagonal n S ≤ diagonal n T
  submod : ∀ n, IntersectingSubmodular (diagonal n)
  upper : ∀ n (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty),
    diagonal n (S.image (place n)) ≤ sumPlacedDiagonal S hS
  private_eq : ∀ n k (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty), S ⊆ gridLabels ι n k →
    diagonal n (S.image (place n)) = sumPlacedDiagonal S hS
  joint_eq : ∀ n, let S := gridLabels ι n false ∪ gridLabels ι n true
    diagonal n (S.image (place n)) = sumPlacedDiagonal S ((gridLabels_nonempty ι n false).mono Finset.subset_union_left)

namespace DoubledGridPrices

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (P : DoubledGridPrices ι X)

/-- Realize the two finite, privately doubled grids and their auxiliary midpoints. -/
def family : DoubledGridFamily ι (fun n ↦ P.place n gridCenter) :=
  doubledGridFamilyOfWires P.place (by
    intro n s t
    have h := P.upper n {s,t} (Finset.insert_nonempty ..)
    simpa only [Finset.image_insert, Finset.image_singleton, P.wire, sumPlacedDiagonal_pair] using h)
    (by
      intro n k x y
      have hsub : {gridLabel k x, gridLabel k y} ⊆ gridLabels ι n k := by
        apply Finset.insert_subset_iff.mpr
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      have h := P.private_eq n k _ (Finset.insert_nonempty ..) hsub
      simpa only [Finset.image_insert, Finset.image_singleton, P.wire, sumPlacedDiagonal_pair] using h)

theorem image_gridLabels (n : ℕ) (k : Bool) :
    (gridLabels ι n k).image (P.place n) = P.family.gridSites n k := by
  simp only [gridLabels, Finset.image_image, DoubledGridFamily.gridSites]
  rfl

/-- The doubled price of all grid indices is the sum of three full cube widths. -/
theorem grid_union_price (n : ℕ) :
    P.diagonal n (P.family.gridSites n false ∪ P.family.gridSites n true) = 3 * innerCubeWidth ι := by
  have h := P.joint_eq n
  simp only [Finset.image_union, P.image_gridLabels] at h
  rw [h, sumPlacedDiagonal, meanWidth_gridLabels_union, meanWidth_gridLabels_union, meanWidth_gridLabels_union]
  ring

end DoubledGridPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPrivateWidth
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal price on an arbitrary subset of one private grid -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical

section

variable {ι : Type*} [Fintype ι]

/-- In a single page the private sites are either at half scale or at zero. -/
theorem meanWidth_private_placement (n : ℕ) (page : Option Bool) (k : Bool)
    (T : Finset (cubeGrid ι n)) (hT : T.Nonempty) :
    meanWidth ((T.image (gridLabel k)).image (gridPlacement page)) ((hT.image _).image _) =
      (if page = none ∨ page = some k then (1 / 2 : ℝ) else 0) *
        meanWidth (T.image Subtype.val) (hT.image _) := by
  let r : ℝ := if page = none ∨ page = some k then 1 / 2 else 0
  have hr : 0 ≤ r := by dsimp [r]; split <;> norm_num
  have he : (T.image (gridLabel k)).image (gridPlacement page) =
      (T.image Subtype.val).image (fun x : EuclideanSpace ℝ ι ↦ r • x) := by
    simp only [Finset.image_image]
    apply Finset.image_congr
    intro x _
    by_cases h : page = none ∨ page = some k <;> simp [r, h]
  simp only [he]
  convert! meanWidth_smul (T.image Subtype.val) (hT.image _) hr using 2
  all_goals try with_reducible_and_instances rfl
  ext x
  simp only [Finset.mem_image]

/-- Two active half-scale placements and one zero placement sum to the
Euclidean width of any nonempty subset of one private grid. -/
theorem sumPlacedDiagonal_gridLabel_image (n : ℕ) (k : Bool) (T : Finset (cubeGrid ι n))
    (hT : T.Nonempty) :
    sumPlacedDiagonal (T.image (gridLabel k)) (hT.image _) =
      meanWidth (T.image Subtype.val) (hT.image _) := by
  cases k <;> simp [sumPlacedDiagonal, meanWidth_private_placement n _ _ T hT] <;> ring

namespace DoubledGridPrices

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] (P : DoubledGridPrices ι X)

/-- The selected price restricted to one private grid agrees with Gaussian
mean width on every nonempty subset of its Euclidean coordinates. -/
theorem private_grid_price (n : ℕ) (k : Bool) (T : Finset (cubeGrid ι n)) (hT : T.Nonempty) :
    P.diagonal n (T.image (P.family.site n k)) = meanWidth (T.image Subtype.val) (hT.image _) := by
  have h := P.private_eq n k (T.image (gridLabel k)) (hT.image _)
    (Finset.image_mono _ (Finset.subset_univ T))
  rw [sumPlacedDiagonal_gridLabel_image n k T hT, Finset.image_image] at h
  exact h

end DoubledGridPrices
end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_WidthLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Continuity of Gaussian mean width for finite configurations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {A E : Type*} [Fintype A] [Nonempty A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Mean width converges when each site of a fixed finite configuration converges.
The limiting configuration may have coincident sites. -/
theorem tendsto_meanWidth_image [DecidableEq E] {f : ℕ → A → E} {g : A → E}
    (hf : ∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ meanWidth (Finset.univ.image (f n)) (Finset.univ_nonempty.image _))
      atTop (𝓝 (meanWidth (Finset.univ.image g) (Finset.univ_nonempty.image _))) := by
  let R := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖g i‖ + 1
  have hR : ∀ᶠ n in atTop, ∀ i, ‖f n i‖ ≤ R := by
    apply eventually_all.mpr
    intro i
    have hi : ‖g i‖ < ‖g i‖ + 1 := lt_add_one _
    filter_upwards [(hf i).norm.eventually_lt_const hi] with n hn
    exact hn.le.trans (Finset.le_sup' (fun j ↦ ‖g j‖ + 1) (Finset.mem_univ i))
  unfold meanWidth
  apply tendsto_const_nhds.mul
  apply tendsto_integral_filter_of_dominated_convergence (fun u : E ↦ ‖u‖ * R)
  · exact .of_forall fun n ↦ (integrable_support _ _).aestronglyMeasurable
  · filter_upwards [hR] with n hn
    refine ae_of_all _ fun u ↦ ?_
    simp only [support, Finset.sup'_image, Function.comp_apply]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ⟪u, f n i⟫)
    rw [hi]
    exact (norm_inner_le_norm u (f n i)).trans (mul_le_mul_of_nonneg_left (hn i) (norm_nonneg u))
  · exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.mul_const R
  · refine ae_of_all _ fun u ↦ ?_
    simp only [support, Finset.sup'_image, Function.comp_apply]
    exact Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty
      fun i _ ↦ tendsto_const_nhds.inner (hf i)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPriceLimit
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.totalSpace_t2 _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal prices in the ultralimit of the doubled grids

A placement of binary diagonal indices pays at most the sum of their displacements.
This gives a price on finite sets of points of the separated ultralimit, even when
indices with different representatives coincide in the limit. For the fixed list
of marked corners its price is exactly the price of the union of the finite grids.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open Filter HyperbolicObstruction MetricLimit
open scoped Topology Classical

section

/-- Transport of the binary diagonal, whose local dimensions are two. -/
def DiagonalTransport {Y : Type*} [MetricSpace Y] (δ : Finset Y → ℝ) : Prop :=
  ∀ (k : ℕ) (p q : Fin k → Y),
    dist (δ (Finset.univ.image p)) (δ (Finset.univ.image q)) ≤ ∑ a, dist (p a) (q a)

theorem DiagonalTransport.finite {Y A : Type*} [MetricSpace Y] [Fintype A]
    {δ : Finset Y → ℝ} (h : DiagonalTransport δ) (p q : A → Y) :
    dist (δ (Finset.univ.image p)) (δ (Finset.univ.image q)) ≤ ∑ a, dist (p a) (q a) := by
  let e := (Fintype.equivFin A).symm
  have himage (f : A → Y) : Finset.univ.image (f ∘ e) = Finset.univ.image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, e.surjective.exists]
  simpa only [himage, Function.comp_apply, e.sum_comp (fun a ↦ dist (p a) (q a))] using
    h _ (p ∘ e) (q ∘ e)

/-- For a diagonal, the transport bound also follows directly from the wire
law and the inequality for intersecting sets. -/
theorem diagonalTransport_of_wire {Y : Type*} [MetricSpace Y] (δ : Finset Y → ℝ)
    (hw : ∀ x y, δ {x, y} = dist x y) (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T) : DiagonalTransport δ := by
  have hz (x : Y) : δ {x} = 0 := by simpa using hw x x
  intro k p q
  by_cases hk : Nonempty (Fin k)
  · have bound (f g : Fin k → Y) : δ (Finset.univ.image f) - δ (Finset.univ.image g) ≤
        ∑ i, dist (f i) (g i) := by
      let Q := Finset.univ.image g
      have step (T : Finset (Fin k)) :
          δ (Q ∪ T.image f) ≤ δ Q + ∑ i ∈ T, dist (f i) (g i) := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert i T hi ih =>
          have hsub : {g i} ⊆ Q ∪ T.image f :=
            Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          have h := intersectingSubmodular_union_increment hs hm
            (Finset.singleton_nonempty (g i)) hsub {f i}
          rw [Finset.singleton_union, hw, hz, sub_zero, dist_comm (g i)] at h
          rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert hi]
          rw [Finset.union_singleton] at h
          linarith
      have hh := hm (Finset.univ_nonempty.image f) (Finset.subset_union_right (s₁ := Q))
      linarith [step Finset.univ]
    rw [Real.dist_eq, abs_le]
    refine ⟨?_, bound p q⟩
    have h := bound q p
    simp_rw [dist_comm (q _) (p _)] at h
    linarith
  · have : IsEmpty (Fin k) := not_nonempty_iff.mp hk
    simp

variable {U : Ultrafilter ℕ} {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

def diagRep (x : Space (U := U) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

theorem point_diagRep (x : Space (U := U) (o := o)) : point (diagRep x) = x :=
  (SeparationQuotient.surjective_mk x).choose_spec

/-- The price of the binary diagonal on a finite set in the separated ultralimit. -/
def metricLimitDiagonal (δ : ∀ n, Finset (X n) → ℝ)
    (S : Finset (Space (U := U) (o := o))) : ℝ :=
  limUnder (U : Filter ℕ) fun n ↦ δ n (S.image fun x ↦ (diagRep x).val n)

/-- A finite list of bounded representatives computes the price on its set of limit sites. -/
theorem tendsto_metricLimitDiagonal {A : Type*} [Fintype A] [Nonempty A]
    (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (hm : ∀ n, DiagonalTransport (δ n)) (p : A → Bounded U X o) :
    Tendsto (fun n ↦ δ n (Finset.univ.image fun a ↦ (p a).val n)) (U : Filter ℕ)
      (𝓝 (metricLimitDiagonal δ (Finset.univ.image (point ∘ p)))) := by
  let H := fun n (x : A → X n) ↦ δ n (Finset.univ.image x)
  have hzero (n : ℕ) (x : X n) : H n (fun _ ↦ x) = 0 := by
    dsimp [H]
    rw [Finset.image_const Finset.univ_nonempty, hz]
  have hmove (n : ℕ) (x y : A → X n) :
      dist (H n x) (H n y) ≤ ∑ a, dist (x a) (y a) * 1 := by
    simpa [H] using (hm n).finite x y
  let q := diagRep ∘ point ∘ p
  have he : point ∘ q = point ∘ p := funext fun _ ↦ point_diagRep _
  have h := tendsto_metricLimitPrice (fun _ ↦ (1 : ℝ)) H hzero hmove q
  rw [he] at h
  have hq : metricLimitDiagonal δ (Finset.univ.image (point ∘ p)) =
      metricLimitPrice H (point ∘ p) := by
    simpa only [metricLimitDiagonal, Finset.image_image, H, q, Function.comp_def] using h.limUnder_eq
  rw [hq]
  exact tendsto_metricLimitPrice _ H hzero hmove p

theorem image_subtype_univ {A B : Type*} (S : Finset A) (f : A → B) :
    Finset.univ.image (fun x : S ↦ f x.val) = S.image f := by
  ext b
  simp

namespace DoubledGridFamily

variable {ι : Type*} [Fintype ι] (G : DoubledGridFamily ι o)

/-- Private equality for a finite diagonal expressed in the doubled coordinates. -/
def HasPrivateDiagonalPrices (δ : ∀ n, Finset (X n) → ℝ) : Prop :=
  ∀ n k (T : Finset (cubeGrid ι n)) (hT : T.Nonempty),
    δ n (T.image (G.site n k)) = meanWidth (T.image Subtype.val) (hT.image _)

/-- A private page in the ultralimit has its Euclidean diagonal price on every
nonempty finite configuration of the doubled cube. -/
theorem chart_diagonal_price (hU : (U : Filter ℕ) ≤ atTop)
    (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (ht : ∀ n, DiagonalTransport (δ n)) (hpriv : G.HasPrivateDiagonalPrices δ)
    (k : Bool) (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty)
    (hc : (S : Set _) ⊆ coordinateCube ι 2) :
    metricLimitDiagonal δ (S.image (G.chart U k)) = meanWidth S hS := by
  let := hS.to_subtype
  let a (n : ℕ) (x : S) : cubeGrid ι n := ⟨_, gridPoint_mem n x.val⟩
  let p (x : S) := G.gridSection U k x.val
  have hl := tendsto_metricLimitDiagonal δ hz ht p
  have hw := tendsto_meanWidth_image (fun x : S ↦ tendsto_gridPoint (hc x.property))
  have he (n : ℕ) : δ n (Finset.univ.image (fun x : S ↦ (p x).val n)) =
      meanWidth (Finset.univ.image (fun x : S ↦ gridPoint n x.val)) (Finset.univ_nonempty.image _) := by
    simpa only [Finset.image_image, Function.comp_def, p, gridSection, a] using
      hpriv n k (Finset.univ.image (a n)) (Finset.univ_nonempty.image _)
  have hh := tendsto_nhds_unique hl ((hw.mono_left hU).congr fun n ↦ (he n).symm)
  change metricLimitDiagonal δ (Finset.univ.image (fun x : S ↦ G.chart U k x.val)) = _ at hh
  rw [image_subtype_univ S (G.chart U k)] at hh
  simp only [Finset.univ_eq_attach, Finset.attach_image_val] at hh
  exact hh

theorem corners_mem_grid (n : ℕ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ coordinateCubeCorners ι 2) : z ∈ cubeGrid ι n := by
  rw [doubled_cube_corners] at hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  exact double_corner_mem_cubeGrid n hv

theorem width_cubeGrid_eq_corners (n : ℕ) :
    meanWidth (cubeGrid ι n) ⟨_, zero_mem_cubeGrid ι n⟩ =
      meanWidth (coordinateCubeCorners ι 2) (coordinateCubeCorners_nonempty ι 2) := by
  have hsub : coordinateCubeCorners ι 2 ⊆ cubeGrid ι n := fun _ hz ↦ corners_mem_grid n hz
  have h := meanWidth_union_of_subset_convexHull (coordinateCubeCorners_nonempty ι 2)
    (T := cubeGrid ι n) (by rw [convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 2)]
                            exact cubeGrid_subset ι n)
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  convert! (Finset.union_eq_right.mpr hsub).symm using 1
  all_goals try with_reducible_and_instances rfl
  congr! 3

theorem image_bool_prod {A Y : Type*} [Fintype A] (f : Bool → A → Y) :
    Finset.univ.image (fun j : Bool × A ↦ f j.1 j.2) =
      Finset.univ.image (f false) ∪ Finset.univ.image (f true) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Prod.exists, Bool.exists_bool]

/-- The diagonal on the union of the outer corner sets in the two limiting
pages costs three times the width of the inner cube. The finite grid unions
are allowed to have unbounded cardinality. -/
theorem corner_union_limit_price
    (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (ht : ∀ n, DiagonalTransport (δ n))
    (hm : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → δ n S ≤ δ n T)
    (hs : ∀ n, IntersectingSubmodular (δ n))
    (hpriv : G.HasPrivateDiagonalPrices δ)
    (hfull : ∀ n, δ n (G.gridSites n false ∪ G.gridSites n true) = 3 * innerCubeWidth ι) :
    metricLimitDiagonal δ ((coordinateCubeCorners ι 2).image (G.chart U false) ∪
      (coordinateCubeCorners ι 2).image (G.chart U true)) = 3 * innerCubeWidth ι := by
  let W := coordinateCubeCorners ι 2
  have hW : W.Nonempty := coordinateCubeCorners_nonempty ι 2
  let := hW.to_subtype
  let a (n : ℕ) (z : W) : cubeGrid ι n := ⟨z.val, corners_mem_grid n z.property⟩
  let p (j : Bool × W) := G.gridSection U j.1 j.2.val
  have hfix (n : ℕ) (k : Bool) (z : W) :
      (p (k,z)).val n = G.site n k (a n z) :=
    congrArg (G.site n k) (Subtype.ext (gridPoint_eq_of_mem (corners_mem_grid n z.property)))
  have hlim := tendsto_metricLimitDiagonal δ hz ht p
  have him : Finset.univ.image (point ∘ p) =
      W.image (G.chart U false) ∪ W.image (G.chart U true) := by
    change Finset.univ.image (fun j : Bool × W ↦ G.chart U j.1 j.2.val) = _
    rw [image_bool_prod (fun k (z : W) ↦ G.chart U k z.val),
      image_subtype_univ W (G.chart U false), image_subtype_univ W (G.chart U true)]
  rw [him] at hlim
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr
  intro n
  let T := Finset.univ.image (a n)
  have hT : T.Nonempty := Finset.univ_nonempty.image _
  have ha : T.image Subtype.val = W := by
    simp only [T, Finset.image_image, Function.comp_def, a, Finset.univ_eq_attach, Finset.attach_image_val]
  let : Nonempty (cubeGrid ι n) := ⟨⟨0, zero_mem_cubeGrid ι n⟩⟩
  have he (k : Bool) : δ n (T.image (G.site n k)) = δ n (G.gridSites n k) := by
    rw [hpriv n k T hT, gridSites, hpriv n k _ Finset.univ_nonempty]
    simpa only [ha, Finset.univ_eq_attach, Finset.attach_image_val, W] using
      (width_cubeGrid_eq_corners (ι := ι) n).symm
  have hi (k : Bool) : T.image (G.site n k) ⊆ G.gridSites n k :=
    Finset.image_subset_image (Finset.subset_univ _)
  have hfinite := union_price_eq_of_eq_on_subsets (hs n) (hm n) (hT.image _) (hT.image _)
    (hi false) (hi true) (he false) (he true)
  have hj : Finset.univ.image (fun j : Bool × W ↦ (p j).val n) =
      T.image (G.site n false) ∪ T.image (G.site n true) := by
    rw [image_bool_prod (fun k (z : W) ↦ (p (k,z)).val n)]
    simp only [hfix, T, Finset.image_image, Function.comp_def]
  rw [hj, hfinite, hfull]

end DoubledGridFamily

namespace DoubledGridPrices

variable {ι : Type*} [Fintype ι] (P : DoubledGridPrices ι X)

/-- The price retained on finite sets of points in the pointed ultralimit of
the doubled configurations. -/
abbrev limitDiagonal (U : Ultrafilter ℕ) :=
  metricLimitDiagonal (U := U) (o := fun n ↦ P.place n gridCenter) P.diagonal

theorem diagonal_singleton (n : ℕ) (x : X n) : P.diagonal n {x} = 0 := by
  simpa using P.wire n x x

theorem diagonal_transport (n : ℕ) : DiagonalTransport (P.diagonal n) :=
  diagonalTransport_of_wire _ (P.wire n) (P.submod n) (P.mono n)

theorem chart_width (hU : (U : Filter ℕ) ≤ atTop) (k : Bool)
    (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty) (hc : (S : Set _) ⊆ coordinateCube ι 2) :
    P.limitDiagonal U (S.image (P.family.chart U k)) = meanWidth S hS :=
  P.family.chart_diagonal_price hU _ P.diagonal_singleton P.diagonal_transport
    P.private_grid_price k S hS hc

theorem chart_corner_union_price (U : Ultrafilter ℕ) :
    P.limitDiagonal U ((coordinateCubeCorners ι 2).image (P.family.chart U false) ∪
      (coordinateCubeCorners ι 2).image (P.family.chart U true)) = 3 * innerCubeWidth ι :=
  P.family.corner_union_limit_price _ P.diagonal_singleton P.diagonal_transport
    P.mono P.submod P.private_grid_price P.grid_union_price

end DoubledGridPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ScalarRestriction
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absorbing a scalar in one tensor leg -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {I K : Type*} [Fintype I] [Nonempty I] [CommSemiring K]
  {A : I → Type*} [∀ i, Fintype (A i)]

/-- Scaling the identity matrix at one site realizes a scalar multiple as a
restriction. The scalar may be zero. -/
theorem scalar_mul_restricts (c : K) (T : (∀ i, A i) → K) :
    Crossing.IsRestriction (c • T) T := by
  classical
  let i₀ := Classical.arbitrary I
  refine ⟨fun i y x ↦ if x = y then (if i = i₀ then c else 1) else 0, fun x ↦ ?_⟩
  simp_rw [Fintype.prod_ite_zero]
  simp [← funext_iff, mul_ite, mul_comm]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IncrementFieldTransfer
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

theorem Crossing.map_basisTensor {K E I J : Type*} [CommSemiring K] [CommSemiring E]
    [Fintype I] [Fintype J] {A : I → Type*} (f : K →+* E) (a : J → ∀ i, A i) (x : ∀ i, A i) :
    f (basisTensor (F := K) a x) = basisTensor (F := E) a x := by
  simp [basisTensor]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Book_BookOutward
attribute [-instance] _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The outward sphere comparison from the doubled cubes

The equalities on the corner diagonals give independence. The tangent
construction and the flat law on its Euclidean hull compute the contracted
price limits required for the opposite-page distance function.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology Classical

/-- The flat diagonal law for finite placements on the Euclidean hull of the
tangent flat and the opposite-page apex. -/
def TangentHullWidth (V X : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace (Lift V)] [MetricSpace X]
    (δ : Finset X → ℝ) (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (p : X) : Prop :=
  ∀ (a : V) (H : ℝ) (F : flatApexHull a H → Blowup ω hs p), Isometry F →
    ∀ (T : Finset (flatApexHull a H)) (hT : T.Nonempty),
      blowupDiagonal ω hs p δ (T.image F) = meanWidth (T.image Subtype.val) (hT.image _)

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BorderCircuit
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree-component border circuit size

The circuits are division-free straight-line programs with arbitrary fanout. Their scalar and
variable inputs are free, and each binary addition, subtraction or multiplication costs one.
Only coefficients of the specified total degree enter the affine space of the border model.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Arithmetic MvPolynomial

variable {F σ ρ : Type*}

section PolynomialEvaluation

variable [CommRing F]

/-- Every formal polynomial occurs at an output register of a finite circuit. -/
theorem exists_registerPolynomial (f : MvPolynomial σ F) :
    ∃ (r : ℕ) (p : Program F σ r) (o : Fin r), registerPolynomial p o = f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨1, Program.nil.step (.constant a), 0, rfl⟩
  | add f g hf hg =>
    obtain ⟨r, p, i, rfl⟩ := hf
    obtain ⟨s, q, j, rfl⟩ := hg
    refine ⟨_, (p.append q).step (.add (Program.oldIndex _ _ i) (Program.newIndex _ _ j)), 0, ?_⟩
    exact congrArg₂ (· + ·) (registerPolynomial_append_old p q i) (registerPolynomial_append_new p q j)
  | mul_X f j hf =>
    obtain ⟨r, p, i, rfl⟩ := hf
    exact ⟨_, (p.step (.input j)).step (.mul i.succ 0), 0, rfl⟩

end PolynomialEvaluation

variable [Field F]

/-- One coordinate for each monomial of total degree exactly `d`. -/
abbrev DegreeMonomial (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.degree = d}

/-- Coefficients of the degree-`d` homogeneous component in the monomial basis. -/
def degreeCoefficientVector {R : Type*} [CommSemiring R] (d : ℕ) (f : MvPolynomial σ R) :
    DegreeMonomial σ d → R :=
  fun m ↦ f.coeff m.val

@[simp] theorem degreeCoefficientVector_homogeneousComponent (d : ℕ) (f : MvPolynomial σ F) :
    degreeCoefficientVector d (homogeneousComponent d f) = degreeCoefficientVector d f := by
  funext m
  simp [degreeCoefficientVector, coeff_homogeneousComponent, m.property]

/-- Degree-`d` coefficient vectors of outputs with at most `s` arithmetic gates. -/
def circuitCoefficientVectors (F σ : Type*) [Field F] (d s : ℕ) : Set (DegreeMonomial σ d → F) :=
  {v | ∃ (r : ℕ) (p : Program F σ r) (o : Fin r),
    p.cost ≤ s ∧ degreeCoefficientVector d (registerPolynomial p o) = v}

/-- Membership in the Zariski closure of the degree-component circuit outputs over the algebraic
closure. This is the inequality `L̲_F^[d](f) ≤ s` for homogeneous `f`. -/
def DegreeBorderSizeAtMost (d s : ℕ) (f : MvPolynomial σ F) : Prop :=
  degreeCoefficientVector d (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∈
    zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
      (circuitCoefficientVectors (AlgebraicClosure F) σ d s))

theorem exists_degreeBorderSizeAtMost (d : ℕ) (f : MvPolynomial σ F) :
    ∃ s, DegreeBorderSizeAtMost d s f := by
  obtain ⟨r, p, o, hp⟩ := exists_registerPolynomial
    (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f)
  refine ⟨p.cost, zeroLocus_vanishingIdeal_le _ ⟨r, p, o, le_rfl, ?_⟩⟩
  rw [hp]

/-- The least size of a circuit in the degree-component border model. -/
def degreeBorderSize (d : ℕ) (f : MvPolynomial σ F) : ℕ := by
  classical exact Nat.find (exists_degreeBorderSizeAtMost d f)

/-- Lower bound with a real threshold, as used for the bound `2^(n^ε)`. -/
def DegreeBorderSizeAtLeast (d : ℕ) (b : ℝ) (f : MvPolynomial σ F) : Prop :=
  b ≤ (degreeBorderSize d f : ℝ)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_BorderCircuitShapes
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

/-- A size-bounded circuit shape with one designated output. The size bound counts binary
operations, so it is independent of scalar labels. -/
structure CircuitShape (σ : Type*) (s : ℕ) where
  registers : ℕ
  program : Program Unit σ registers
  output : Fin registers
  cost_le : program.cost ≤ s

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DivisionModel
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

/-- Straight-line programs over the field of rational functions in the inputs. -/
inductive RationalProgram (F I : Type*) : ℕ → Type _ where
  | nil : RationalProgram F I 0
  | step {r : ℕ} (p : RationalProgram F I r) (g : Gate F I (Fin r)) :
      RationalProgram F I (r + 1)
  | quot {r : ℕ} (p : RationalProgram F I r) (i j : Fin r) : RationalProgram F I (r + 1)

namespace RationalProgram

variable {F I R : Type*} {r : ℕ}

/-- Total number of scalar arithmetic operations. -/
def cost : {r : ℕ} → RationalProgram F I r → ℕ
  | _, .nil => 0
  | _, .step p g => p.cost + g.cost
  | _, .quot p _ _ => p.cost + 1

/-- Regard a division-free program as a rational program with the same registers. -/
def ofDivisionFree : {r : ℕ} → Program F I r → RationalProgram F I r
  | _, .nil => .nil
  | _, .step p g => .step (ofDivisionFree p) g

@[simp] theorem cost_ofDivisionFree (p : Program F I r) : (ofDivisionFree p).cost = p.cost := by
  induction p <;> simp_all [ofDivisionFree, cost, Program.cost]

noncomputable section

variable [Field F]

/-- Interpret the ordinary gates in the rational function field. -/
def gateValue (g : Gate F I R) (v : R → FractionRing (MvPolynomial I F)) :
    FractionRing (MvPolynomial I F) :=
  g.casesOn (fun c => algebraMap _ _ (C c : MvPolynomial I F)) (fun i => algebraMap _ _ (X i : MvPolynomial I F))
    (fun i j => v i + v j) (fun i j => v i - v j) (fun i j => v i * v j)

/-- The rational function recorded at a register. Register zero holds the latest gate. -/
def value : {r : ℕ} → RationalProgram F I r → Fin r → FractionRing (MvPolynomial I F)
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (gateValue g p.value) p.value
  | _, .quot p i j => Fin.cases (p.value i / p.value j) p.value

/-- Every denominator occurring during the computation is generically nonzero. -/
def Valid : {r : ℕ} → RationalProgram F I r → Prop
  | _, .nil => True
  | _, .step p _ => p.Valid
  | _, .quot p _ j => p.Valid ∧ p.value j ≠ 0

@[simp] theorem valid_ofDivisionFree (p : Program F I r) : (ofDivisionFree p).Valid := by
  induction p <;> simp_all [ofDivisionFree, Valid]

@[simp] theorem value_ofDivisionFree (p : Program F I r) (i : Fin r) :
    (ofDivisionFree p).value i = algebraMap _ _ (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ ih i
    cases g <;> simp [ofDivisionFree, value, gateValue, gatePolynomial, ih]

end
end RationalProgram

/-- A rectangular matrix multiplication algorithm with division gates. -/
structure RationalMatrixAlgorithm (F : Type*) (a b c : ℕ) where
  registers : ℕ
  program : RationalProgram F (MatrixInput a b c) registers
  output : Fin a → Fin c → Fin registers

namespace RationalMatrixAlgorithm

variable {F : Type*} {a b c : ℕ}

def cost (P : RationalMatrixAlgorithm F a b c) : ℕ := P.program.cost

/-- Embed a division-free matrix multiplication algorithm in the division model. -/
def ofDivisionFree (P : MatrixAlgorithm F a b c) : RationalMatrixAlgorithm F a b c :=
  ⟨P.registers, RationalProgram.ofDivisionFree P.program, P.output⟩

@[simp] theorem cost_ofDivisionFree (P : MatrixAlgorithm F a b c) :
    (ofDivisionFree P).cost = P.cost := RationalProgram.cost_ofDivisionFree P.program

variable [Field F]

/-- Validity of the divisions and the formal identities for all output coordinates. -/
def Correct (P : RationalMatrixAlgorithm F a b c) : Prop :=
  P.program.Valid ∧ ∀ i k, P.program.value (P.output i k) = algebraMap _ _
    (∑ j : Fin b, X (Sum.inl (i, j)) * X (Sum.inr (j, k)) : MvPolynomial (MatrixInput a b c) F)

end RationalMatrixAlgorithm

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DivisionExponent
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

/-- Admissible arithmetic exponents when division by nonzero rational functions is allowed. -/
def DivisionAdmissibleExponent (F : Type*) [Field F] (w12 w23 w31 τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : RationalMatrixAlgorithm F (wireDimension N w31) (wireDimension N w12) (wireDimension N w23),
      P.Correct ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CrossingTensor
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The crossing tensor on the signed coordinate axes

A coordinate at either end of a diameter is an `m`-bit string. The tensor
`C_{D,m}` tests equality on each of the `D` diameters independently. Its
single coordinate at the center represents the trivial leg.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators

abbrev BitString (m : ℕ) := Fin m → Bool

abbrev AxisStrings (D m : ℕ) := Fin D → BitString m

/-- The entry of one equality wire on its endpoint labels. -/
def equalityEntry (k : Type*) [Zero k] [One k] {m : ℕ} (x y : BitString m) : k :=
  if x = y then 1 else 0

/-- The manuscript's tensor `C_{D,m}` in terminal coordinates. -/
def crossingEntry (k : Type*) [CommSemiring k] {D m : ℕ} (_center : Unit)
    (minus plus : AxisStrings D m) : k :=
  ∏ i, equalityEntry k (minus i) (plus i)

theorem crossingEntry_eq_indicator (k : Type*) [CommSemiring k] {D m : ℕ}
    (c : Unit) (minus plus : AxisStrings D m) :
    crossingEntry k c minus plus = if minus = plus then 1 else 0 := by
  simp only [crossingEntry, equalityEntry, Fintype.prod_boole]
  by_cases h : minus = plus
  · simp [h]
  · simp [h, show ¬ ∀ i, minus i = plus i from fun H ↦ h (funext H)]

/-- Split each width-`mj` terminal into the strings carried by the `j`
copies of a width-`m` crossing, with a fixed order on the bit coordinates. -/
def stringBlock {D m j : ℕ} (x : AxisStrings D (m * j)) (a : Fin j) : AxisStrings D m :=
  fun i t ↦ x i (finProdFinEquiv (t, a))

/-- Under the bit-coordinate identification, `C_{D,mj} = C_{D,m}^{⊗j}`. -/
theorem crossingEntry_tensorPower (k : Type*) [CommSemiring k] {D m j : ℕ} (c : Unit)
    (minus plus : AxisStrings D (m * j)) :
    crossingEntry k c minus plus =
      ∏ a : Fin j, crossingEntry k c (stringBlock minus a) (stringBlock plus a) := by
  have h : (∀ a : Fin j, stringBlock minus a = stringBlock plus a) ↔ minus = plus := by
    constructor
    · intro hb
      funext i u
      obtain ⟨⟨t, a⟩, rfl⟩ := finProdFinEquiv.surjective u
      exact congrFun (congrFun (hb a) i) t
    · rintro rfl a
      rfl
  simp_rw [crossingEntry_eq_indicator]
  rw [Fintype.prod_boole]
  by_cases he : minus = plus
  · simp [he]
  · simp [he, h]

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CrossingShortening
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed-format shortening from strict spectral comparison

The terminals and pair costs here are concrete. The only spectral inputs to the
final theorem are the price gap and its implication, by strict spectral comparison,
for restrictions of tensor powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

noncomputable section

/-- The center's coordinate is trivial; each signed endpoint carries a bit string. -/
def AxisLeg {D : ℕ} (m : ℕ) : AxisSite D → Type
  | none => Unit
  | some _ => BitString m

/-- `C_{D,m}` as a tensor with a separate coordinate at every site. -/
def crossingTensor (F : Type*) [CommSemiring F] (D m : ℕ)
    (x : ∀ i : AxisSite D, AxisLeg m i) : F :=
  crossingEntry F (x none) (fun i => x (some (i, false))) (fun i => x (some (i, true)))

/-- A wire on the given pair. Its order only names its two ends. -/
def axisWire {D : ℕ} (e : AxisPair D) (width : ℕ) : Wire (AxisSite D) :=
  ⟨e.val.out.1, e.val.out.2, endpoints_ne e, width⟩

/-- The fixed-format hypothesis of the shortening criterion, witnessed by networks all
of whose wires join marked positions. Arbitrary local tables are allowed. -/
def ShortenedCrossing (F : Type*) [CommSemiring F] (D m : ℕ) : Prop :=
  ∃ (A : ℕ) (budget : ℝ) (count : Fin A → ℕ)
      (wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D))
      (T : (a : Fin A) → LocalTables (B := AxisLeg m) (wires a) F),
    0 < A ∧
    (∀ x, crossingTensor F D m x = ∑ a, network (wires a) (T a) x) ∧
    (∀ a, ∑ t, wireCost (fun p q => dist (axisPoint p) (axisPoint q)) (wires a t) ≤ budget) ∧
    budget + 2 * D * Real.logb 2 A < 2 * D * m

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ProfileNetworkProduct
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parallel products of wire networks

Concatenating the wire lists lets each local table evaluate all factors on their
respective blocks. The shared strings of different factors vary independently.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

namespace Crossing

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]

/-- A parallel product of networks, pulled back along a block map at each site,
is a single network whose wire cost is the sum of the costs of the factors. -/
theorem exists_parallelNetwork {B C : I → Type*} {t : ℕ} (c : Fin t → ℕ)
    (W : (r : Fin t) → Fin (c r) → Wire I)
    (T : (r : Fin t) → LocalTables (B := B) (W r) F)
    (block : ∀ i, C i → Fin t → B i) :
    ∃ (n : ℕ) (V : Fin n → Wire I) (U : LocalTables (B := C) V F),
      (∀ x, network V U x = ∏ r, network (W r) (T r) (fun i => block i (x i) r)) ∧
      ∀ length : I → I → ℝ, (∑ k, wireCost length (V k)) =
        ∑ r, ∑ k, wireCost length (W r k) := by
  classical
  let J := (r : Fin t) × Fin (c r)
  let e := (Fintype.equivFin J).symm
  let w : J → Wire I := fun p => W p.1 p.2
  let U : LocalTables (B := C) (w ∘ e) F := fun i x a =>
    ∏ r, T r i (block i x r)
      (fun k => Equiv.piCongrLeft (fun p => (w p).Leg i) e a ⟨r, k⟩)
  refine ⟨_, w ∘ e, U, ?_, ?_⟩
  · intro x
    let S := fun (p : J) => Fin (w p).width → Bool
    let assignments := (Equiv.piCongrLeft S e).trans (Equiv.piCurry fun r k => S ⟨r, k⟩)
    unfold network
    rw [Fintype.prod_sum]
    symm
    apply Fintype.sum_equiv assignments.symm
    intro s
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [U]
    apply Finset.prod_congr rfl
    intro r _
    congr 1
    funext k
    change (w ⟨r, k⟩).basisTerm (s r k) i =
      (Equiv.piCongrLeft (fun p => (w p).Leg i) e
        (fun a => (w (e a)).basisTerm (s (e a).1 (e a).2) i)) ⟨r, k⟩
    let legs := fun (p : J) => (w p).basisTerm (s p.1 p.2) i
    exact (congrFun ((Equiv.piCongrLeft (fun p => (w p).Leg i) e).apply_symm_apply legs)
      ⟨r, k⟩).symm
  · intro length
    exact (e.sum_comp (fun p => wireCost length (w p))).trans (Fintype.sum_sigma _)

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ProfileAmplification
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplifying a fixed-format sum of crossing networks

Expanding a tensor power assigns one network to each word of summand indices. Concatenating
the wires of that word and multiplying its local tables realizes its summand. A common block
of copies amortizes the cost of rounding selector tags to an integral bit width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators Classical

noncomputable section

/-- An exact sum of networks with a common bound on their individual costs. -/
structure CrossingNetworkSum (F : Type*) [CommSemiring F] (D m A : ℕ) (budget : ℝ) where
  count : Fin A → ℕ
  wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D)
  tables : (a : Fin A) → LocalTables (B := AxisLeg m) (wires a) F
  realizes : ∀ x, crossingTensor F D m x = ∑ a, network (wires a) (tables a) x
  cost_le : ∀ a, ∑ i, wireCost (fun p q => dist (axisPoint p) (axisPoint q)) (wires a i) ≤ budget

variable {F : Type*} [CommSemiring F] {A D m : ℕ} {budget : ℝ}

def axisLegBlock {t : ℕ} (i : AxisSite D) (x : AxisLeg (m * t) i) (r : Fin t) :
    AxisLeg m i := match i with
  | none => ()
  | some _ => fun s => x (finProdFinEquiv (s, r))

theorem crossingTensor_blocks (t : ℕ) (x : ∀ i : AxisSite D, AxisLeg (m * t) i) :
    crossingTensor F D (m * t) x =
      ∏ r : Fin t, crossingTensor F D m (fun i => axisLegBlock i (x i) r) := by
  exact crossingEntry_tensorPower F () (fun i => x (some (i, false))) (fun i => x (some (i, true)))

/-- A tensor power of an exact sum has one network for every word of summands. Its wires
are the concatenation of the chosen networks' wires and their costs add. -/
def CrossingNetworkSum.amplify (S : CrossingNetworkSum F D m A budget) (t : ℕ) :
    CrossingNetworkSum F D (t * m) (A ^ t) (t * budget) := by
  rw [Nat.mul_comm t m]
  let ord : (Fin t → Fin A) ≃ Fin (A ^ t) := Fintype.equivFinOfCardEq (by simp)
  let block := @axisLegBlock D m t
  have hprod (w : Fin t → Fin A) := exists_parallelNetwork
    (fun r => S.count (w r)) (fun r => S.wires (w r)) (fun r => S.tables (w r)) block
  choose c W T hentry hcost using hprod
  refine ⟨c ∘ ord.symm, W ∘' ord.symm, T ∘' ord.symm, ?_, ?_⟩
  · intro x
    rw [crossingTensor_blocks]
    simp_rw [S.realizes, Fintype.prod_sum]
    calc
      _ = ∑ w : Fin t → Fin A, network (W w) (T w) x :=
        Finset.sum_congr rfl fun w _ => (hentry w x).symm
      _ = _ := (ord.symm.sum_comp _).symm
  · intro a
    change ∑ i, wireCost _ (W (ord.symm a) i) ≤ _
    rw [hcost]
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ)
      (fun r _ => S.cost_le (ord.symm a r))

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ProfileBroadcast
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selector cables of a fixed-profile contraction

The center chooses a word with the specified multiplicities. Every endpoint gets one copy of its
binary encoding. Invalid words and inconsistent copies contribute zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators Classical

noncomputable section

variable {W S V F : Type*} [Fintype W] [Fintype S] [Fintype V] [CommSemiring F]

/-- An endpoint reads one selector cable and rejects invalid codes. -/
def readSelector (code : W ↪ S) (g : W → F) (c : S) : F :=
  if h : ∃ w, code w = c then g h.choose else 0

omit [Fintype S] in
@[simp] theorem readSelector_code (code : W ↪ S) (g : W → F) (w : W) :
    readSelector code g (code w) = g w := by
  simp [readSelector]

/-- Sum over independently assigned selector cables. The center enforces a common code. -/
def selectorBroadcast (code : W ↪ S) (g : Option V → W → F) : F :=
  ∑ cable : V → S,
    (∑ w, if cable = fun _ ↦ code w then g none w else 0) *
      ∏ v, readSelector code (g (some v)) (cable v)

/-- Coordinates of the selector cable. Order is the order of the external slots. -/
def profileCode {A : Type*} [DecidableEq A] {π : A → ℕ} {b j : ℕ} (code : A ↪ (Fin b → Bool)) :
    WordsOfContent (Fin j) A π ↪ (Fin j → Fin b → Bool) where
  toFun w i := code (w.1 i)
  inj' := fun _ _ h ↦ Subtype.ext (funext fun i ↦ code.injective (congrFun h i))

end

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ProfileNetworkGrouping
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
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

/-- The positions bearing letter `a`, enumerated in increasing order. -/
def occurrence (w : WordsOfContent (Fin j) A π) (a : A) :
    Fin (π a) ≃o {i : Fin j // w.1 i = a} :=
  Fintype.orderIsoFinOfCardEq _ (w.2 a)

end WordsOfContent

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ProfileWireCost
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cost of the grouped wires and selector cables of one profile -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators
noncomputable section

/-- The number of cables is fixed by the one-copy configuration. Data widths are multiples of
letter counts, and each center-to-endpoint selector cable carries `j*b` bits. -/
def profileWireCost {D A : ℕ} (count : Fin A → ℕ)
    (wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D)) (π : Fin A → ℕ) (j b : ℕ) : ℝ :=
  (∑ a, ∑ u, ((π a * (wires a u).width : ℕ) : ℝ) *
    dist (axisPoint (wires a u).left) (axisPoint (wires a u).right)) +
  ∑ v : Fin D × Bool, ((j * b : ℕ) : ℝ) * dist (axisPoint none) (axisPoint (some v))

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ProfileShortening
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shortening with profiles from an exact sum of crossing networks

The finite set of term cables is reused at every power. The endpoints reorder their external
slots by the common selector. A cable of one term carries the strings of its consecutive
occurrences, ordered by their positions in the selected word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

noncomputable section
open scoped BigOperators Classical

variable {F : Type*} [CommSemiring F] {D M A b j : ℕ} {budget : ℝ}

/-- Data assigned to all shared wires of one summand. -/
abbrev CrossingNetworkSum.Assignment (S : CrossingNetworkSum F D M A budget) (a : Fin A) :=
  (u : Fin (S.count a)) → BitString (S.wires a u).width

/-- At one vertex use its incident bits and the external data in the original word slot. -/
def profileEntry (S : CrossingNetworkSum F D M A budget)
    (x : Fin j → (v : AxisSite D) → AxisLeg M v)
    (a : Fin A) (i : Fin j) (s : S.Assignment a) (v : AxisSite D) : F :=
  S.tables a v (x i v) (fun u ↦ (S.wires a u).basisTerm (s u) v)

/-- Local contraction for a fixed histogram. The selectors have `j*b` bits each. For each wire
of summand `a`, the corresponding block in `z` has `π a` strings of that wire's width. -/
def profileContraction (S : CrossingNetworkSum F D M A budget)
    (code : Fin A ↪ BitString b) (π : Fin A → ℕ)
    (x : Fin j → (v : AxisSite D) → AxisLeg M v) : F :=
  ∑ z : (a : Fin A) → Fin (π a) → S.Assignment a,
    selectorBroadcast (profileCode (π := π) (j := j) code) fun v w ↦
      ∏ a, ∏ k, profileEntry S x a (w.occurrence a k).val (z a k) v

/-- A fixed one-copy identity and profile shortening at every power. The same local wiring rule
and finite sets of terminals and data cables work for every histogram, and all selector cables
are included in the relative saving. -/
def HasProfileShortening (F : Type*) [CommSemiring F] (D : ℕ) : Prop :=
    ∃ (m A b : ℕ) (budget ν : ℝ) (S : CrossingNetworkSum F D m A budget)
      (code : Fin A ↪ BitString b), 0 < m ∧ 0 < A ∧ 0 < ν ∧ ν < 1 ∧
      ∀ (j : ℕ) (π : Fin A → ℕ), ∑ a, π a = j →
        profileWireCost S.count S.wires π j b ≤ (1 - ν) * 2 * D * m * j ∧
        ∀ x : Fin j → (v : AxisSite D) → AxisLeg m v,
          profileContraction S code π x =
            ∑ w : WordsOfContent (Fin j) (Fin A) π,
              ∏ i, network (S.wires (w.val i)) (S.tables (w.val i)) (x i)

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_WireCutRank
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix rank of a wire across a cut -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

namespace Crossing

variable {I K : Type*} [Fintype I] [Field K] (s : I → Prop) [DecidablePred s]

namespace Wire

variable (e : Wire I)

open SiteTensor

/-- The width-bit equality tensor on the two endpoints, with scalar legs elsewhere. -/
def raw (K : Type*) [CommSemiring K] (e : Wire I) : Raw.{0} I K :=
  ⟨e.Leg, fun _ ↦ inferInstance, basisTensor e.basisTerm⟩

end Wire
end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CrossingWireClass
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

/-- The marked diameter wire of width `m`. -/
def diameterWire (i : Fin D) (m : ℕ) : Wire (AxisSite D) :=
  ⟨some (i, false), some (i, true), by simp, m⟩

/-- The crossing tensor as a finite-site raw tensor. -/
def crossingRaw (F : Type*) [Field F] (D m : ℕ) : Raw.{0} (AxisSite D) F where
  Leg := AxisLeg m
  finiteLeg
    | none => inferInstanceAs (Fintype Unit)
    | some _ => inferInstanceAs (Fintype (BitString m))
  coeff := crossingTensor F D m

end Crossing
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SpectralCrossingShortening
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shortening the actual crossing from a spectral price gap -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal Classical
noncomputable section

namespace Crossing

open SiteTensor

variable {F : Type*} [Field F]

/-- Normalized spectral evaluations on the concrete `2D+1`-site tensor semiring. -/
abbrev AxisSpectrum (F : Type*) [Field F] (D : ℕ) :=
  normalizedSpectrum (S := TensorClass.{0} (AxisSite D) F) (· ≤ ·)

/-- The log price of a binary identity wire at the indicated pair of sites. -/
def pairLogPrice {D : ℕ} (e : AxisPair D) (φ : AxisSpectrum F D) : ℝ :=
  Real.logb 2 (φ.val (ofRaw ((axisWire e 1).raw F)) : ℝ)

/-- The log price of the crossing with one bit on every diameter. -/
def crossingLogPrice {D : ℕ} (φ : AxisSpectrum F D) : ℝ :=
  Real.logb 2 (φ.val (ofRaw (crossingRaw F D 1)) : ℝ)

end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CharacteristicAlternative
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The characteristic-wise alternative

The matrix branch quantifies over every finite format and the circuit branch uses the degree-`n`
component of the explicit signed-path polynomial. The exponent in the circuit branch is chosen
before the field. `CharacteristicAlternative` is the statement of the theorem in the manuscript.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter

universe u

universe v

/-- The price-preserving realization of the marked sites used from the CAT(0) extension theorem.
Every nonzero tensor on the old sites retains its normalized log price. -/
def HasSpectralAxisExtensions (F : Type*) [Field F] (D : ℕ) : Prop :=
  ∀ φ : Crossing.AxisSpectrum F D, ∃ (X : Type v) (metric : MetricSpace X),
    letI := metric
    ∃ (_ : HyperbolicObstruction.CATZero X) (P : SpectralPlacementPrices F X)
        (y : Crossing.AxisSite D → X),
      ∀ T : SiteTensor.Raw.{0} (Crossing.AxisSite D) F, T.coeff ≠ 0 →
        P.price T y = Real.logb 2 (φ.val (SiteTensor.ofRaw T) : ℝ)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_ChordGeometry
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uncrossing chords of a polygon

For four cyclically ordered vertices, each adjacent matching preserves all
incident widths. Replacing the crossing by either adjacent matching strictly
decreases the sum of the chord potentials, weighted by their bit widths.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ChordGraph

noncomputable section

/-- A chord is named in increasing order of its two vertices. -/
abbrev Chord (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

/-- A width of zero indicates the absence of the chord. -/
abbrev Widths (k : ℕ) := Chord k →₀ ℕ

variable {k : ℕ}

def edge (i j : Fin k) (h : i < j) : Chord k := ⟨(i, j), h⟩

def unitChord (e : Chord k) : Widths k := Finsupp.single e 1

def weightedSum (weight : Chord k → ℕ) : Widths k →+ ℕ :=
  Finsupp.liftAddHom fun e =>
    { toFun := fun w => weight e * w
      map_zero' := Nat.mul_zero _
      map_add' := Nat.mul_add _ }

@[simp] theorem weightedSum_single (weight : Chord k → ℕ) (e : Chord k) (w : ℕ) :
    weightedSum weight (Finsupp.single e w) = weight e * w := by
  simp [weightedSum]

/-- The number of bit wires, counted with multiplicity. -/
def total : Widths k →+ ℕ := weightedSum (fun _ => 1)

/-- Incident width at a vertex, counting each endpoint of each chord. -/
def load (i : Fin k) : Widths k →+ ℕ :=
  weightedSum fun e => (if i = e.1.1 then 1 else 0) + (if i = e.1.2 then 1 else 0)

/-- The product of the two cyclic arc lengths between the endpoints. -/
def chordPotential (e : Chord k) : ℕ :=
  let s := e.1.2.val - e.1.1.val
  s * (k - s)

/-- The sum of the potentials of all bit wires. -/
def potential : Widths k →+ ℕ := weightedSum chordPotential

@[simp] theorem total_single (e : Chord k) (w : ℕ) :
    total (Finsupp.single e w) = w := by simp [total]

@[simp] theorem load_single (i : Fin k) (e : Chord k) (w : ℕ) :
    load i (Finsupp.single e w) =
      ((if i = e.1.1 then 1 else 0) + (if i = e.1.2 then 1 else 0)) * w := by simp [load]

@[simp] theorem potential_single (e : Chord k) (w : ℕ) :
    potential (Finsupp.single e w) = chordPotential e * w := by simp [potential]

variable {a b c d : Fin k}

def crossing (hab : a < b) (hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a c (hab.trans hbc)) + unitChord (edge b d (hbc.trans hcd))

def parallel (hab : a < b) (_hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a b hab) + unitChord (edge c d hcd)

def nested (hab : a < b) (hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a d (hab.trans (hbc.trans hcd))) + unitChord (edge b c hbc)

variable (hab : a < b) (hbc : b < c) (hcd : c < d)

@[simp] theorem total_crossing : total (crossing hab hbc hcd) = 2 := by
  simp [crossing, unitChord]

@[simp] theorem total_parallel : total (parallel hab hbc hcd) = 2 := by
  simp [parallel, unitChord]

@[simp] theorem total_nested : total (nested hab hbc hcd) = 2 := by
  simp [nested, unitChord]

end
end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_WireSymmetry
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relabeling the ends of a placed wire -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

open scoped Classical
universe u

/-- Permuting the indices of a common-label tensor does not change its
mutual-restriction class at the occupied sites. -/
theorem grouped_diagonal_reindex {A B : Type u} {J : Type*} [Fintype A] [Fintype B] [Fintype J]
    (K D : Type*) [CommSemiring K] [Fintype D] (e : A ≃ B) (σ : B → J) :
    ((diagonal B K D).group σ).Equivalent ((diagonal A K D).group (σ ∘ e)) := by
  let fiber (j : J) : {i : A // σ (e i) = j} ≃ {i : B // σ i = j} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  apply reindex_equivalent (fun j => Equiv.arrowCongr (fiber j).symm (Equiv.refl D))
  intro x
  apply Finset.sum_congr rfl
  intro d _
  change (if (fun i => x (σ i) ⟨i, rfl⟩) = (fun _ => d) then (1 : K) else 0) =
    (if (fun i => x (σ (e i)) ⟨e i, rfl⟩) = (fun _ => d) then 1 else 0)
  let labels (i : B) : D := x (σ i) ⟨i, rfl⟩
  have heq : (labels = fun _ => d) ↔ ((labels ∘ e) = fun _ => d) := by
    constructor
    · intro h
      exact funext fun i => congrFun h (e i)
    · intro h
      exact funext fun i => by simpa [Function.comp] using congrFun h (e.symm i)
  exact if_congr heq rfl rfl

/-- Interchanging the ends of a placed wire gives a mutual restriction,
including when the two endpoints coincide. -/
theorem grouped_wire_symm {J : Type*} [Fintype J] (K D : Type*) [CommSemiring K]
    [Fintype D] (s t : J) :
    ((diagonal (Fin 2) K D).group ![s, t]).Equivalent
      ((diagonal (Fin 2) K D).group ![t, s]) := by
  have h : ![s, t] ∘ Fin.revPerm = ![t, s] := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  exact grouped_diagonal_reindex K D (Fin.revPerm (n := 2)) ![s, t]

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_WireTransport
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moving one index along an identity wire

For two placements differing only at one index, its old site contracts that
index with the first end of a wire of the same dimension. Its new site reads
the second end of the wire. The equality of the two wire labels recovers
exactly the coefficients of the original tensor at the new placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

open scoped Classical BigOperators

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]

theorem diagonal_pair_coeff {D : Type*} [Fintype D] (z : Fin 2 → D) :
    (diagonal (Fin 2) K D).coeff z = if z 0 = z 1 then 1 else 0 := by
  classical
  have he (a : D) : (z = fun _ => a) ↔ z 0 = a ∧ z 1 = a := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · intro h
      funext i
      fin_cases i <;> simp [h]
  unfold diagonal
  dsimp only
  rw [Finset.sum_eq_single (z 0)]
  · simp only [he, true_and, eq_comm]
  · intro a _ ha
    exact ite_eq_right (fun h => ha ((he a).mp h).1.symm)
  · simp

/-- Moving a single index between two placed tensors is a local restriction
after tensoring with the two-site diagonal of that index dimension. -/
theorem move_restricts_with_wire (T : Raw I K) (p q : I → J) (i₀ : I)
    (hagree : ∀ i, i ≠ i₀ → p i = q i) :
    (T.group q).Restricts ((T.group p).mul ((diagonal (Fin 2) K (T.Leg i₀)).group
      ![p i₀, q i₀])) := by
  classical
  let loc : Fin 2 → J := ![p i₀, q i₀]
  let W := (diagonal (Fin 2) K (T.Leg i₀)).group loc
  let S := (T.group p).mul W
  let ok (j : J) (x : (T.group q).Leg j) (y : S.Leg j) : Prop :=
    (∀ (i : I), i ≠ i₀ → ∀ (h : p i = j) (h' : q i = j),
      y.1 ⟨i, h⟩ = x ⟨i, h'⟩) ∧
    (∀ h : p i₀ = j, y.1 ⟨i₀, h⟩ = y.2 ⟨0, h⟩) ∧
    (∀ h : q i₀ = j, y.2 ⟨1, h⟩ = x ⟨i₀, h⟩)
  refine ⟨fun j x y => if ok j x y then 1 else 0, ?_⟩
  intro x
  let v (i : I) := x (q i) ⟨i, rfl⟩
  let keep (j : J) : S.Leg j := (fun i => v i.val, fun _ => v i₀)
  have hok (j : J) : ok j (x j) (keep j) := by
    refine ⟨?_, fun _ => rfl, ?_⟩
    · rintro i _ h rfl
      rfl
    · rintro rfl
      rfl
  have hcoeff (y : ∀ j, S.Leg j) : S.coeff y =
      T.coeff (fun i => (y (p i)).1 ⟨i, rfl⟩) *
        (if (y (p i₀)).2 ⟨0, rfl⟩ = (y (q i₀)).2 ⟨1, rfl⟩ then 1 else 0) :=
    congrArg (_ * ·) (diagonal_pair_coeff (fun k => (y (loc k)).2 ⟨k, rfl⟩))
  change T.coeff v = ∑ y : ∀ j, S.Leg j, S.coeff y * ∏ j, if ok j (x j) (y j) then 1 else 0
  have hp (y : ∀ j, S.Leg j) : (∏ j, if ok j (x j) (y j) then (1 : K) else 0) =
      if ∀ j, ok j (x j) (y j) then 1 else 0 := Fintype.prod_boole
  simp_rw [hp]
  rw [Finset.sum_eq_single keep]
  · rw [hcoeff keep]
    have hw : (keep (p i₀)).2 ⟨0, rfl⟩ = (keep (q i₀)).2 ⟨1, rfl⟩ := rfl
    rw [ite_eq_left hw, ite_eq_left hok, mul_one, mul_one]
  · intro y _ hy
    by_cases hc : ∀ j, ok j (x j) (y j)
    · by_cases hw : (y (p i₀)).2 ⟨0, rfl⟩ = (y (q i₀)).2 ⟨1, rfl⟩
      · exfalso
        apply hy
        have hright : (y (q i₀)).2 ⟨1,rfl⟩ = v i₀ := (hc _).2.2 rfl
        have hleft := hw.trans hright
        funext j
        apply Prod.ext
        · funext ⟨i, hi⟩
          subst j
          by_cases h : i = i₀
          · subst i
            exact ((hc _).2.1 rfl).trans hleft
          · have transport (j : J) (hj : q i = j) : x j ⟨i, hj⟩ = v i := by
              subst j
              rfl
            exact ((hc _).1 i h rfl (hagree i h).symm).trans (transport _ _)
        · funext ⟨k, hk⟩
          subst j
          fin_cases k
          · exact hleft
          · exact hright
      · simp [hcoeff, hw]
    · simp [hc]
  · simp

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_RawPriceTransport
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofCoeffs_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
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

theorem rawWireDistance_symm (s t : J) : rawWireDistance φ c s t = rawWireDistance φ c t s := by
  unfold rawWireDistance rawLogPrice
  rw [ofRaw_eq_iff.mpr (Raw.grouped_wire_symm K (Fin 2) s t)]

theorem diagonal_pair_ne_zero (D : Type) [Fintype D] [Nonempty D] :
    (Raw.diagonal (Fin 2) K D).coeff ≠ 0 := by
  classical
  let d := Classical.arbitrary D
  intro hzero
  have h := congrFun hzero (fun _ => d)
  have he (a : D) : (fun _ : Fin 2 => d) = (fun _ => a) ↔ d = a :=
    ⟨fun h => congrFun h 0, by rintro rfl; rfl⟩
  change (Raw.diagonal (Fin 2) K D).coeff (fun _ => d) = (0 : K) at h
  simp [Raw.diagonal, he] at h

omit [Nonempty J] in
/-- At a single occupied site the tensor is an ordinary vector, supplied by a
local map from the one-dimensional unit. -/
theorem Raw.group_const_restricts_one (T : Raw.{0} I K) (s : J) :
    (T.group (fun _ => s)).Restricts (Raw.one J K) := by
  classical
  let M (j : J) (b : (T.group (fun _ => s)).Leg j) (_ : (Raw.one J K).Leg j) : K :=
    if h : s = j then T.coeff (fun i => b ⟨i, h⟩) else 1
  refine ⟨M, fun x => ?_⟩
  let (j : J) : Unique ((Raw.one J K).Leg j) := inferInstanceAs (Unique PUnit)
  rw [Fintype.sum_unique]
  change T.coeff (fun i => x s ⟨i, rfl⟩) = 1 * ∏ j, M j (x j) PUnit.unit
  rw [one_mul, Finset.prod_eq_single s]
  · simp [M]
  · intro j _ hj
    simp [M, Ne.symm hj]
  · simp

/-- A placement with all indices at one point has price zero. -/
theorem rawLogPrice_const (hc : 0 ≤ c) (T : Raw.{0} I K) (s : J) :
    rawLogPrice φ c (T.group (fun _ => s)) = 0 := by
  apply le_antisymm _ (rawLogPrice_nonneg φ hc _)
  have h := rawLogPrice_mono φ hc (T.group_const_restricts_one s)
  simpa [rawLogPrice, φ.property.2.1] using h

@[simp] theorem rawWireDistance_self (hc : 0 ≤ c) (s : J) : rawWireDistance φ c s s = 0 := by
  have h : (![s, s] : Fin 2 → J) = fun _ => s := by funext i; fin_cases i <;> rfl
  simpa only [rawWireDistance, h] using rawLogPrice_const φ c hc (Raw.diagonal (Fin 2) K (Fin 2)) s

/-- The price increase under one move is bounded by the binary wire distance
times the base-two logarithm of the transported local dimension. -/
theorem rawLogPrice_move_le (hc : 0 ≤ c) (T : Raw.{0} I K) (hT : T.coeff ≠ 0)
    (a b : I → J) (i : I) (hagree : ∀ j, j ≠ i → a j = b j) :
    rawLogPrice φ c (T.group b) ≤ rawLogPrice φ c (T.group a) +
      rawWireDistance φ c (a i) (b i) * Real.logb 2 (Fintype.card (T.Leg i)) := by
  classical
  obtain ⟨x, _⟩ : ∃ x, T.coeff x ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let : Nonempty (T.Leg i) := ⟨x i⟩
  let f := ![a i, b i]
  have hd := ((Raw.diagonal (Fin 2) K (T.Leg i)).group_ne_zero_iff f).mpr
    (diagonal_pair_ne_zero (K := K) (T.Leg i))
  have h := rawLogPrice_mono φ hc (Raw.move_restricts_with_wire T a b i hagree)
  rw [rawLogPrice_mul φ c _ _ ((T.group_ne_zero_iff a).mpr hT) hd,
    rawLogPrice_group_diagonal] at h
  exact h

/-- Transporting one end of a binary wire through a third site gives the
triangle inequality for its price. -/
theorem rawWireDistance_triangle (hc : 0 ≤ c) (s t u : J) :
    rawWireDistance φ c s u ≤ rawWireDistance φ c s t + rawWireDistance φ c t u := by
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have h := rawLogPrice_move_le φ c hc W (diagonal_pair_ne_zero (Fin 2))
    ![s, t] ![s, u] 1 (by intro i hi; fin_cases i <;> simp_all)
  simpa [W, rawWireDistance, Raw.diagonal, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    using h

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_ChordWiring
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restriction classes of chord graphs

A chord of width `m` carries `m` binary equality tensors between its
endpoints. An ordinary packet decomposition straightens two crossing chords
in the restriction order on the entire polygon.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ChordGraph

open SiteTensor
open scoped BigOperators

variable {k : ℕ} (K : Type*) [Field K] [Nonempty (Fin k)]

/-- A binary equality tensor placed at the endpoints of one chord. -/
def wire (e : Chord k) : TensorClass.{0} (Fin k) K :=
  ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![e.1.1, e.1.2])

/-- Tensor product over the chords with their prescribed widths. -/
def graphClass (w : Widths k) : TensorClass.{0} (Fin k) K :=
  w.prod fun e m => wire K e ^ m

@[simp] theorem graphClass_zero : graphClass (k := k) K 0 = 1 :=
  Finsupp.prod_zero_index

@[simp] theorem graphClass_add (w w' : Widths k) :
    graphClass K (w + w') = graphClass K w * graphClass K w' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

@[simp] theorem graphClass_single (e : Chord k) (m : ℕ) :
    graphClass K (Finsupp.single e m) = wire K e ^ m :=
  Finsupp.prod_single_index (pow_zero _)

@[simp] theorem graphClass_unitChord (e : Chord k) :
    graphClass K (unitChord e) = wire K e := by simp [unitChord]

@[simp] theorem graphClass_nsmul (m : ℕ) (w : Widths k) :
    graphClass K (m • w) = graphClass K w ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, graphClass_add, ih, pow_succ]

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortNetwork
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar contraction and decorations of a network

Each oriented edge has a tail port and a head port. Loops still have two
ports, and distinct edges may have the same endpoints. The local coordinate
at a vertex is one index for each incident port. The transformation below
implements the sum over vertex decorations by adding the two endpoint
decorations to the index of every wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

/-- A network with distinguishable wires and two ports per wire. -/
structure PortGraph (V E : Type*) where
  tail : E → V
  head : E → V

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

/-- Incoming and outgoing ports are distinguished even for a loop. -/
def vertex (e : E) : Bool → V
  | false => G.tail e
  | true => G.head e

/-- The ports belonging to one vertex. -/
abbrev Port (v : V) := {p : E × Bool // G.vertex p.1 p.2 = v}

/-- Read the entries on all ports of a vertex from a global wire assignment. -/
def atVertex {A : E → Type*} (a : (e : E) → A e) (v : V) (p : G.Port v) : A p.1.1 := a p.1.1

variable {K : Type*} [CommSemiring K] [Fintype V] [Fintype E]

/-- Multiply local entries and sum over all shared wire indices. -/
def contraction {A : E → Type*} [∀ e, Fintype (A e)]
    (U : (v : V) → ((p : G.Port v) → A p.1.1) → K) : K :=
  ∑ a, ∏ v, U v (G.atVertex a v)

end PortGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortWiring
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

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E) (A : E → Type*) {K : Type*} [CommSemiring K]

/-- The independent states at a vertex give one index for each incident port. -/
abbrev State (v : V) := (p : G.Port v) → A p.1.1

/-- The tensor product of the identity wires, grouped by vertex. -/
def wiring (x : (v : V) → G.State A v) : K :=
  if ∀ e : E, x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ then 1 else 0

end PortGraph

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_BoundedPatchReplacementWiring
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The coordinate wiring of an integer-width polygon graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
noncomputable section

namespace ChordGraph

open SiteTensor

variable {k : ℕ}

/-- A bundle of parallel wires is one chord. Unused chords have singleton alphabet. -/
def portGraph (k : ℕ) : PortGraph (Fin k) (Chord k) := ⟨fun e => e.1.1, fun e => e.1.2⟩

abbrev Index (g : Widths k) (e : Chord k) := Fin (2 ^ g e)

abbrev State (g : Widths k) (i : Fin k) := (portGraph k).State (Index g) i

/-- Equality of the two copies of every chord index in the independent vertex states. -/
def raw (F : Type*) [Field F] (g : Widths k) : Raw.{0} (Fin k) F :=
  ⟨State g, fun _ => inferInstance, (portGraph k).wiring (Index g)⟩

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_ChordPeeling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing crossing bundles

In the uncrossing induction a large crossing supplies a common number of bits
on each of its two diagonals. If no such crossing exists, discarding bundles
below the threshold leaves a noncrossing graph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ChordGraph

variable {k : ℕ}

/-- No two diagonals with alternating endpoints both carry positive width. -/
def Noncrossing (g : Widths k) : Prop :=
  ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
    g (edge a c (hab.trans hbc)) = 0 ∨ g (edge b d (hbc.trans hcd)) = 0

end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PermutationControl
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.FinitePolyhedron.Voltage.deckAction _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two upper restrictions for permutation stretch

Tensor coordinates are ordered as the common site, the sites of `B`, and the sites
of `C`. A tag selects a permutation of the tensor factors. For the first restriction
each site of `C` reads its own copy of the tag. For the collapsed placements the maps
act on one grouped site. Distinct tags with the same reordered sequence come from a
single copy of that product tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PermutationControl

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

noncomputable section

variable {K U B C Tag : Type*} [CommSemiring K]

/-- Coefficients of the tagged sum `𝓟(T)`, with the tag in the first slot. -/
def tagged (readC : Tag → C → C) (T : Tensor K U B C) :
    Tensor K (Tag × U) B C :=
  fun x b c => T x.2 b (readC x.1 c)

section LocalControl

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)] [Fintype Tag] [Fintype U] [Fintype B]

/-- Product with a common diagonal label at `u` and at every site of `C`. -/
def diagonalControl (T : Tensor K U B (∀ i, V i)) :
    Tensor K (Tag × U) B (∀ i, Tag × V i) := by
  classical
  exact fun x b c =>
    if ∀ i, (c i).1 = x.1 then T x.2 b (fun i => (c i).2) else 0

end LocalControl

/-- When `u,C` are grouped, the entire tagged sum is one linear map on that site. -/
def groupedCMap (readC : Tag → C → C) :
    ((U × C) → K) →ₗ[K] (((Tag × U) × C) → K) where
  toFun v := fun x => v (x.1.2, readC x.1.1 x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Product

variable {J L H I : Type*} [Fintype J] {X : H → Type*} {Y : I → Type*}

/-- An elementary product summand, with its power coordinates kept at each site. -/
def wordProduct (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) :
    Tensor K (J → U) (∀ h, J → X h) (∀ i, J → Y i) :=
  fun u b c => ∏ j, T (s j) (u j) (fun h => b h j) (fun i => c i j)

/-- The single map on the grouped site `u,B` supplying all tags in the fiber of
one reordered sequence. A coefficient at an output tag is read from precisely one
basis coordinate and is zero if the tag belongs to another fiber. -/
def groupedBMap (perm : Tag → Equiv.Perm J) (s q : J → L) :
    (((J → U) × (∀ h, J → X h)) → K) →ₗ[K] (((Tag × (J → U)) × (∀ h, J → X h)) → K) := by
  classical
  exact
    { toFun := fun v x =>
        if s ∘ (perm x.1.1).symm = q then
          v (x.1.2 ∘ (perm x.1.1).symm, fun h => x.2 h ∘ (perm x.1.1).symm)
        else 0
      map_add' := by
        intro f g
        funext x
        split <;> simp_all
      map_smul' := by
        intro a f
        funext x
        split <;> simp_all }

end Product
end
end PermutationControl

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_StretchProducts
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

namespace PermutationStretch

variable {R W M UB UC : Type} {X : B → Type} {Y : C → Type}

/-- A private tensor supported on the common site and the sites in `B`. -/
def placeB (C : Type) (P : UB → (∀ b, X b) → K) : Tensor K UB (∀ b, X b) (C → Unit) :=
  fun u x _ => P u x

/-- A private tensor supported on the common site and the sites in `C`. -/
def placeC (B : Type) (Q : UC → (∀ c, Y c) → K) : Tensor K UC (B → Unit) (∀ c, Y c) :=
  fun u _ y => Q u y

/-- The product of the two private tensors, omitting one-dimensional slots. -/
def joinedPrivate (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (UB × UC) (∀ b, X b) (∀ c, Y c) :=
  fun u x y => P u.1 x * Q u.2 y

/-- Diagonal on `{u} ∪ B`, with one-dimensional slots on `C`. -/
def diagB (B C W : Type) := placeB (K := K) C (diagonalCoeff (W := W) (B := B))

/-- Diagonal on `{u} ∪ C`, with one-dimensional slots on `B`. -/
def diagC (B C W : Type) := placeC (K := K) B (diagonalCoeff (W := W) (B := C))

/-- Diagonal on the union of the two sides. -/
def diagAll (B C W : Type) : Tensor K W (B → W) (C → W) :=
  fun w x y => diagonalCoeff w x * diagonalCoeff w y

/-- The shared diagonal times the two original private tensors
(`doubling-target` in the manuscript). -/
def sharedTarget (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (R × UB × UC) (∀ b, R × X b) (∀ c, R × Y c) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.1 (fun c => (y c).1) *
      P u.2.1 (fun b => (x b).2) * Q u.2.2 (fun c => (y c).2)

omit [Fintype B] [Fintype C] in
theorem joinedPrivate_ne_zero {P : UB → (∀ b, X b) → K} {Q : UC → (∀ c, Y c) → K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) : joinedPrivate P Q ≠ 0 := by
  contrapose! hP
  obtain ⟨v, y, hv⟩ : ∃ v y, Q v y ≠ 0 := by
    by_contra! hn
    exact hQ (funext fun v => funext (hn v))
  funext u x
  exact (mul_eq_zero.mp (congrFun (congrFun (congrFun hP (u, v)) x) y)).resolve_right hv

omit [Fintype B] [Fintype C] in
theorem sharedTarget_ne_zero [Nonempty R]
    {P : UB → (∀ b, X b) → K} {Q : UC → (∀ c, Y c) → K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    sharedTarget (R := R) P Q ≠ 0 := by
  obtain ⟨w⟩ := ‹Nonempty R›
  intro hz
  apply joinedPrivate_ne_zero hP hQ
  funext u x y
  simpa [sharedTarget, diagonalCoeff, joinedPrivate] using
    congrFun (congrFun (congrFun hz (w, u)) (fun b => (w, x b))) (fun c => (w, y c))

end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_TrivialSlots
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a tensor by one-dimensional slots -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

open scoped BigOperators Classical
universe v u w z

noncomputable section

variable {S : Type u} (O : Type z) {K : Type w}

/-- Adjoin one scalar leg at every site outside the occupied set. -/
def withTrivial (X : Raw.{v} S K) : Raw.{v} (S ⊕ O) K where
  Leg := Sum.elim X.Leg (fun _ => PUnit)
  finiteLeg := Sum.rec (fun s => X.finiteLeg s) (fun _ => inferInstanceAs (Fintype PUnit))
  coeff x := X.coeff (fun s => x (.inl s))

/-- Reading the occupied coordinates is a bijection on basis positions. -/
def withTrivialIndex (X : Raw.{v} S K) :
    (∀ i, (withTrivial O X).Leg i) ≃ (∀ s, X.Leg s) where
  toFun x s := x (.inl s)
  invFun x := Sum.rec x fun _ => PUnit.unit
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl

variable [Fintype S] [Fintype O] [CommSemiring K]

/-- A restriction on the occupied sites acts as identity on the scalar slots. -/
theorem withTrivial_restricts {X Y : Raw.{v} S K} (h : X.Restricts Y) :
    (withTrivial O X).Restricts (withTrivial O Y) := by
  classical
  let : DecidableEq (S ⊕ O) := Classical.decEq _
  obtain ⟨M, hM⟩ := h
  let N (i : S ⊕ O) : (withTrivial O X).Leg i → (withTrivial O Y).Leg i → K :=
    match i with
    | .inl s => M s
    | .inr _ => fun _ _ => 1
  refine ⟨N, fun x => ?_⟩
  rw [show (withTrivial O X).coeff x = _ from hM (fun s => x (.inl s))]
  exact Fintype.sum_equiv (withTrivialIndex O Y).symm _ _ (fun a => by
    simp [withTrivialIndex, withTrivial, Fintype.prod_sum_type, N]
    rfl)

/-- Extension preserves grouped tensor products up to local reindexing. -/
theorem withTrivial_mul_equivalent (X Y : Raw.{v} S K) :
    (withTrivial O (mul X Y)).Equivalent (mul (withTrivial O X) (withTrivial O Y)) := by
  let e (i : S ⊕ O) : (withTrivial O (mul X Y)).Leg i ≃
      (mul (withTrivial O X) (withTrivial O Y)).Leg i := match i with
    | .inl _ => Equiv.refl _
    | .inr _ => ⟨fun _ => (PUnit.unit, PUnit.unit), fun _ => PUnit.unit, fun _ => rfl, fun _ => rfl⟩
  exact reindex_equivalent e (fun _ => rfl)

theorem withTrivial_one_equivalent :
    (withTrivial O (one S K : Raw.{v} S K)).Equivalent (one (S ⊕ O) K) := by
  apply reindex_equivalent (fun i => ?_)
  · intro x; rfl
  · cases i <;> exact Equiv.refl _

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_SubsetPriceOrdinary
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self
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

/-- Append scalar slots to each representative of a tensor class. -/
def withTrivialHom (O : Type*) [Fintype O] :
    TensorClass.{v} S K →* TensorClass.{v} (S ⊕ O) K where
  toFun := Quotient.map (Raw.withTrivial O) (fun _ _ h =>
    ⟨Raw.withTrivial_restricts O h.1, Raw.withTrivial_restricts O h.2⟩)
  map_one' := ofRaw_eq_iff.mpr (Raw.withTrivial_one_equivalent O)
  map_mul' X Y := Quotient.inductionOn₂ X Y fun x y =>
    ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O x y)

@[simp] theorem withTrivialHom_zero :
    withTrivialHom O (0 : TensorClass.{v} S K) = 0 :=
  (ofRaw_eq_zero_iff _).mpr rfl

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Cube
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exterior splitting of a many-index endpoint price table

Each mark has two endpoints. The gap of a coordinate is the price at its
first endpoint minus that at its second, holding the other marks fixed.
Splitting clips that gap at the midpoint of its range and preserves the
bounds on all other gaps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

abbrev CubeTable (r : ℕ) := (Fin r → Bool) → ℝ

namespace CubeTable

open Finset Function Set
noncomputable section
variable {r : ℕ}

def gap (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) : ℝ :=
  N (update x i false) - N (update x i true)

def lower (N : CubeTable r) (i : Fin r) : ℝ :=
  univ.inf' univ_nonempty (gap N i)

def upper (N : CubeTable r) (i : Fin r) : ℝ :=
  univ.sup' univ_nonempty (gap N i)

def width (N : CubeTable r) (i : Fin r) : ℝ := upper N i - lower N i

def midpoint (N : CubeTable r) (i : Fin r) : ℝ := (upper N i + lower N i) / 2

/-- The false child clips the first slice downward, and the true child clips
the second slice downward. -/
def child (N : CubeTable r) (i : Fin r) (b : Bool) : CubeTable r := fun x ↦
  if x i = b then min (N x) (N (update x i (!b)) + (if b then -midpoint N i else midpoint N i))
  else N x

abbrev plus (N : CubeTable r) (i : Fin r) := child N i false
abbrev minus (N : CubeTable r) (i : Fin r) := child N i true

end
end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CubeTable_CubeCost
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Endpoint coupling costs after reducing all coordinate gap widths

A small width makes each one-coordinate change almost independent of the
other coordinates. Telescoping from the all-false corner approximates the
table by a sum of one-coordinate functions, whose mean depends only on the
one-coordinate marginals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CubeTable

open Finset Function
noncomputable section

variable {r : ℕ}

/-- An endpoint probability law with prescribed probabilities at the second endpoint. -/
structure IsCoupling (w : CubeTable r) (t : Fin r → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1
  marginal : ∀ i, (∑ x, if x i then w x else 0) = t i

def cost (w N : CubeTable r) : ℝ := ∑ x, w x * N x

def independent (t : Fin r → ℝ) : CubeTable r :=
  fun x ↦ ∏ i, if x i then t i else 1 - t i

/-- Additive approximation, normalized to agree with the price at the all-false corner. -/
def additiveApprox (N : CubeTable r) : CubeTable r := fun x ↦
  N (fun _ ↦ false) + ∑ i, if x i then -gap N i (fun _ ↦ false) else 0

end
end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Exterior_Signs
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Signs of exterior creation and contraction on subset coordinates -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

variable (K : Type*) [CommRing K] {Q : ℕ}

/-- Sign for inserting or removing an index in the ordered exterior monomial. -/
def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card

@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]

@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]

@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Exterior_Exterior
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Creation and contraction in the ordered subset basis

The two orders of creation and contraction give the identity in the
wire-transport appendix, over any commutative ring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

open scoped BigOperators

/-- Ordered exterior basis of degree `b` on `Q` generators. -/
abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}

variable (K : Type*) [CommRing K] {Q b : ℕ}

/-- Matrix of left exterior multiplication by the `i`th coordinate vector. -/
def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0

/-- Matrix of contraction with the `j`th dual coordinate vector. -/
def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ManyRelocationDepth
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cycling the marked indices in a relocation tree

In each round of the many-index relocation argument all marked coordinates are
split once. The ideal table and its threshold at a node depend on its finite
branch history. Thus the finitely many wire-ratio estimates needed for a fixed
schedule can be made simultaneous before selecting an actual branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

namespace ManyRelocation

/-- A fixed order of marks, repeated once per round. -/
def rounds (r : ℕ) : ℕ → List (Fin r)
  | 0 => []
  | n + 1 => List.finRange r ++ rounds r n

@[simp] theorem count_rounds {r : ℕ} (j : Fin r) (n : ℕ) : (rounds r n).count j = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rounds, ih, Nat.add_comm]

@[simp] theorem length_rounds (r n : ℕ) : (rounds r n).length = r * n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => simp [rounds, ih, Nat.mul_succ, Nat.add_comm]

variable {ι T : Type*} (child : T → ι → Bool → T)

/-- The leaf tables reached after splitting a specified list of coordinates. -/
def Reaches : List ι → T → T → Prop
  | [], N, M => N = M
  | i :: rest, N, M => ∃ b, Reaches rest (child N i b) M

/-- A side condition holds at every internal node of the prescribed finite tree. -/
def AtEveryNode (ok : T → ι → Prop) : List ι → T → Prop
  | [], _ => True
  | i :: rest, N => ok N i ∧ ∀ b, AtEveryNode ok rest (child N i b)

end ManyRelocation

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CubeTable_ManyRelocationPricing
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From finite exterior splits to a coupled relocation inequality

The number of rounds is fixed before taking large tensor powers. At each
coordinate its original transport bound controls every midpoint in the finite
tree. A selected path accumulates at most one slack per level, independently
for the interior and endpoint estimates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology
namespace CubeTable

variable {r : ℕ}

/-- Gap ranges contained in the prescribed wire-price bounds for every mark. -/
def AdmissibleGaps (g : Fin r → ℝ) (N : CubeTable r) : Prop :=
  ∀ i, -g i ≤ lower N i ∧ upper N i ≤ g i

/-- One-sided endpoint comparison of an actual node and its ideal table. -/
def EndpointBound (actual table : CubeTable r) (slack : ℝ) : Prop :=
  ∀ x, actual x ≤ table x + slack

/-- One geometric split selects a child whose interior price pays at most the
split error, including the cost of summing, and whose endpoint bounds pay at
most that error on top of their existing slack. -/
def SelectedSplit {X : Type*} (endpoint : X → CubeTable r) (inside : X → ℝ)
    (ε : ℝ) (N : CubeTable r) (i : Fin r) : Prop :=
  ∀ x σ, 0 ≤ σ → EndpointBound (endpoint x) N σ →
    ∃ y b, inside x ≤ inside y + ε ∧ EndpointBound (endpoint y) (child N i b) (σ + ε)

/-- All coordinates use the same Bernoulli outcome, including the case of no marks. -/
noncomputable def synchronized (r : ℕ) (t : ℝ) : CubeTable r := fun x =>
  (if (fun _ => false) = x then 1-t else 0) + (if (fun _ => true) = x then t else 0)

end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FinitePriceSpace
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

/-- Binary wire distance gives a pseudometric on the original sites. -/
@[instance_reducible] def wirePseudoMetric : PseudoMetricSpace J where
  dist := rawWireDistance φ c
  dist_self := rawWireDistance_self φ c hc
  dist_comm := rawWireDistance_symm φ c
  dist_triangle := rawWireDistance_triangle φ c hc

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GeodesicExtensionTower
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

/-- An isometry that preserves the price of every finite placement. -/
structure PriceEmbedding {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y) where
  map : X → Y
  isometry : Isometry map
  price {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → X) :
    Q.price T (map ∘ p) = P.price T p

/-- The two distances prescribing an exact midpoint. -/
def IsWireMidpoint {X : Type*} [PseudoMetricSpace X] (a b m : X) : Prop :=
  dist a m = dist a b / 2 ∧ dist b m = dist a b / 2

attribute [instance] FinitePriceSpace.metric FinitePriceSpace.finite

/-- Finite one-new-party interpolation in a metric realization. -/
def HasFiniteMidpointExtensions (K : Type*) [Field K] : Prop :=
  ∀ (A : FinitePriceSpace K) (a b : A.carrier), ∃ (B : FinitePriceSpace K)
    (f : PriceEmbedding A.prices B.prices) (m : B.carrier), IsWireMidpoint (f.map a) (f.map b) m

/-- A sequence in which the next finite spectral space realizes all midpoints
of the previous one. -/
structure MidpointTower (K : Type*) [Field K] where
  stage : ℕ → FinitePriceSpace K
  step n : PriceEmbedding (stage n).prices (stage (n + 1)).prices
  midpoint n (a b : (stage n).carrier) :
    ∃ m, IsWireMidpoint ((step n).map a) ((step n).map b) m

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ContractionPrice
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_embedOldProduct _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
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

/-- Contract the party indexed by `none` against a covector. -/
def contractNew (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) : Raw.{v} I K where
  Leg i := T.Leg (some i)
  finiteLeg _ := inferInstance
  coeff a := ∑ b, ξ b * T.coeff (Equiv.piOptionEquivProd.symm (b,a))

end Raw

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

omit [Fintype I] [Nonempty I] in
@[simp] theorem contractNew_coeff_sum {T : Raw.{v} (Option I) K} {L : ℕ}
    (ξ : T.Leg none → K) (Z : Fin L → (∀ i, T.Leg i) → K)
    (hs : T.coeff = ∑ l, Z l) :
    (T.contractNew ξ).coeff = ∑ l, (({T with coeff := Z l} : Raw _ K).contractNew ξ).coeff := by
  funext (a : ∀ i, T.Leg (some i))
  change (∑ b, ξ b * T.coeff (Equiv.piOptionEquivProd.symm (b,a))) = _
  simp only [hs, Finset.sum_apply, Finset.mul_sum, Raw.contractNew]
  rw [Finset.sum_comm]
  exact (Finset.sum_apply a Finset.univ (fun l : Fin L ↦ fun y : (∀ i, T.Leg (some i)) ↦ ∑ b, ξ b * Z l (Equiv.piOptionEquivProd.symm (b,y)))).symm

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_OldSiteEmbedding
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_add _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_nsmul _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_single _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_unitChord _root_.OAI.LinearAlgebra.SpectralBooks.ChordGraph.graphClass_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classOfProduct_intervalWire _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_eq _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.classPrice_zero _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.pullbackSpectrum_apply _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.rawWireDistance_self _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.withTrivialHom_zero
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

variable [Fintype I] [CommSemiring K]

/-- A map on the scalar leg acts by a scalar which an old site can absorb. -/
@[simp] theorem embedOld_restricts_iff [Nonempty I] {X Y : Raw.{v} I K} :
    X.embedOld.Restricts Y.embedOld ↔ X.Restricts Y := by
  refine ⟨?_, embedOld_restricts⟩
  rintro ⟨M, hM⟩
  let : DecidableEq (Option I) := Classical.decEq _
  let c := M none PUnit.unit PUnit.unit
  let Z : Raw.{v} I K := {Y with coeff := c • Y.coeff}
  have hZ : Z.Restricts Y := scalar_mul_restricts c Y.coeff
  refine restrict_trans (Y := Z.coeff) ?_ hZ
  refine ⟨fun i => M (some i), fun x => ?_⟩
  refine (hM (X.embedOldCoords.symm x)).trans ?_
  apply Fintype.sum_equiv Y.embedOldCoords
  intro y
  rw [Fintype.prod_option]
  let P := ∏ i, M (some i) (x i) (y (some i))
  change Y.coeff (Y.embedOldCoords y) * (c * P) = (c * Y.coeff (Y.embedOldCoords y)) * P
  ac_rfl

end Raw

variable [Fintype I] [CommSemiring K]

/-- Restriction order on the old classes is preserved and reflected. -/
@[simp] theorem embedOldClass_le_iff [Nonempty I] (X Y : TensorClass.{v} I K) :
    embedOldClass X ≤ embedOldClass Y ↔ X ≤ Y :=
  Quotient.inductionOn₂ X Y fun _ _ => Raw.embedOld_restricts_iff

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DyadicSegment_GeodesicExtensionGrid
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dyadic subdivision by exact midpoints

At level `n` the chain has `2 ^ n` edges of equal length. Its total
length equals the distance between its endpoints, so every subchain
also realizes the distance between its endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace DyadicSegment

variable {X : Type*}

/-- The dyadic subdivision of the segment from `x` to `y` using `mid`.
The indices of level `n` range from zero to `2 ^ n`, inclusive. -/
def grid (mid : X → X → X) (x y : X) : ℕ → ℕ → X
  | 0, k => if k = 0 then x else y
  | n + 1, k => if k % 2 = 0 then grid mid x y n (k / 2)
    else mid (grid mid x y n (k / 2)) (grid mid x y n (k / 2 + 1))

end DyadicSegment

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DyadicSegment_GeodesicExtensionTimes
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dyadic times for iterated midpoint segments

Rounding a nonnegative time down to the grid of mesh `2⁻ⁿ` gives nested
adjacent cells and converges to the original time.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Topology

namespace DyadicSegment

/-- The grid index immediately to the left of a nonnegative time. -/
def index (n : ℕ) (t : ℝ) : ℕ := ⌊(2 : ℝ) ^ n * t⌋₊

@[simp] theorem index_zero (n : ℕ) : index n 0 = 0 := by simp [index]

@[simp] theorem index_one (n : ℕ) : index n 1 = 2 ^ n := by
  simp only [index, mul_one]
  exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ n)

end DyadicSegment

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_Fermion
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The energy grading of integral fermionic states -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset

abbrev State := Finset ℕ

/-- Twice the fermionic energy; each occupied mode `i` costs `2*i+1`. -/
def weight (S : State) : ℕ := ∑ i ∈ S, (2*i + 1)

theorem mode_lt_weight {S : State} {i : ℕ} (hi : i ∈ S) : i < weight S := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ 2*j+1) (fun _ _ ↦ Nat.zero_le _) hi
  unfold weight
  omega

theorem card_le_weight (S : State) : S.card ≤ weight S := by
  simpa only [weight, sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := S) (f := fun _ : ℕ ↦ 1) (g := fun j ↦ 2*j+1)
      (fun i _ ↦ by omega)

/-- The finite list of all states below an integer bound on doubled energy.
A negative bound gives the empty list. -/
def states (B : ℤ) : Finset State := ((range B.toNat).powerset).filter (fun S ↦ (weight S : ℤ) ≤ B)

@[simp] theorem mem_states {S : State} {B : ℤ} : S ∈ states B ↔ (weight S : ℤ) ≤ B := by
  simp only [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h i hi
  apply mem_range.mpr
  exact (mode_lt_weight hi).trans_le (by omega)

abbrev Label (H : ℕ) := ↥((states H).erase ∅)

@[simp] theorem empty_mem_states_nat (H : ℕ) : ∅ ∈ states (H : ℤ) := by
  simp [weight]

theorem label_weight_le {H : ℕ} (i : Label H) : weight i.val ≤ H := by
  have h := mem_states.mp (Finset.mem_of_mem_erase i.property)
  exact_mod_cast h

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_FermionFactor
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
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

abbrev ModeMatrix := State → ℤ → State → State → ℤ

def order (w v : ℕ) := (w+v)/2 - 1

def multiplier (L a : ℕ) : ℤ := (-1)^a * (L.choose a : ℤ)

abbrev PlusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H+2*s))
abbrev MinusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H-2*s))

/-- The integral coefficient of the field supercommutator, with both sums
over their allowed intermediate energies. The multiplier vanishes for `a>L`. -/
def CoefficientIdentity (C : State → State → ℤ) (Y : ModeMatrix) : Prop :=
  ∀ (H E : ℕ) (s : ℤ) (i j : Label H) (_ : i.val.card = j.val.card)
    (α β : ↥(states (E : ℤ))),
    let L := order (weight i.val) (weight j.val)
    C i.val j.val * (if α = β then 1 else 0) =
      ∑ a : Fin (H+1), multiplier L a *
        ((∑ k : PlusStates H E s,
            Y i.val (-s-1-L+a) α.val k.val * Y j.val (s-a) k.val β.val) -
          (-1)^(i.val.card*j.val.card) * ∑ k : MinusStates H E s,
            Y j.val (s-a) α.val k.val * Y i.val (-s-1-L+a) k.val β.val)

/-- A pair of integral factorizations on the two transverse flattenings. -/
structure Factors (I A P M : Type*) where
  plusLeft : I → A → P → ℤ
  plusRight : I → A → P → ℤ
  minusLeft : I → A → M → ℤ
  minusRight : I → A → M → ℤ

def Factors.entry {I A P M : Type*} [Fintype P] [Fintype M] (F : Factors I A P M)
    (i j : I) (α β : A) : ℤ :=
  (∑ k, F.plusLeft i α k * F.plusRight j β k) +
    ∑ k, F.minusLeft i β k * F.minusRight j α k

abbrev BlockTag (H : ℕ) := Fin (H+1) × Fin (H+1)

abbrev Channel (H : ℕ) (K : Type*) := BlockTag H × (Fin (H+1) × K)

/-- Multiplying in the first label removes the unimodular pairing without
altering the size of either channel. -/
def Factors.rowMap {I A P M : Type*} [Fintype I] (F : Factors I A P M) (B : Matrix I I ℤ) :
    Factors I A P M where
  plusLeft i α k := ∑ l, B i l * F.plusLeft l α k
  plusRight := F.plusRight
  minusLeft i β k := ∑ l, B i l * F.minusLeft l β k
  minusRight := F.minusRight

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_Pascal
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pascal minors in the integral fermion pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Matrix Finset

/-- Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities. -/
noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else 0

/-- Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))

/-- Sign contributed by interleaving the fermions and differentiating the
first field of each contracted pair. -/
def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)

/-- Integral coefficient of the fully contracted fermion fields. -/
noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i+j).choose i : ℤ)) I J

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickModes
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integer matrix elements of the normal-ordered fermion fields

In a normal product the first differentiated field can create on the output
state, or pass through the remaining fields and delete on the input state.
This recurrence computes every coefficient using only finite sums of integers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset
open scoped BigOperators

/-- Sign for creation or deletion in the ordered basis of finite mode sets. -/
def wedgeSign (r : ℕ) (S : State) : ℤ := (-1) ^ (S.filter (· < r)).card

/-- Hasse coefficient of the negative Laurent monomial with exponent `-r-1`. -/
def negativeChoose (r j : ℕ) : ℤ := (-1) ^ j * ((r+j).choose j : ℤ)

/-- Coefficients of the normal product for an ordered list of Hasse derivatives.
The row is the output state and the column is the input state. -/
def listMode : List ℕ → ℤ → State → State → ℤ
  | [], b, α, β => if b = 0 ∧ α = β then 1 else 0
  | j :: l, b, α, β =>
      (∑ r ∈ α, (r.choose j : ℤ) * wedgeSign r α *
        listMode l (b-r+j) (α.erase r) β) +
      (-1) ^ l.length * ∑ r ∈ β, negativeChoose r j * wedgeSign r β *
        listMode l (b+r+1+j) α (β.erase r)

/-- The coefficient of `z^b` in the field indexed by the increasing mode list `I`. -/
def blockMode (I : State) := listMode (I.sort (· ≤ ·))

def listWeight (l : List ℕ) := (l.map (fun r ↦ 2*r+1)).sum

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_FermionCutoff
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite truncations of the fermionic coefficient identity

For each multiplier monomial the matrix product in one order uses an
intermediate state of doubled energy at most `E+H+2s`. The reversed order
uses at most `E+H-2s`. These estimates apply directly to the integral field
coefficients, including cutoffs below zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset Filter
open scoped BigOperators

/-- The entrywise field identity after a sufficiently large finite cutoff
on occupied modes. The threshold may depend on the specific coefficients. -/
def TruncatedIdentity : Prop :=
  ∀ (i j α β : State) (_ : i.Nonempty) (_ : i.card = j.card) (s : ℤ),
    let L := order (weight i) (weight j)
    ∀ᶠ N : ℕ in atTop,
      pairing i j * (if α = β then 1 else 0) =
        ∑ a ∈ range (L+1), multiplier L a *
          ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
            (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
              blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ShiftedCrossing_ShortenTensor
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_coeff_ne_zero_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.embedOld_restricts_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.contractNew_coeff_sum _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutRank_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.cutSpectrum_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.embedOldClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.mapScalars_ofRaw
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

local instance (priority := 4000) instDecidableEq_solutions {α : Type*} : DecidableEq α := Classical.decEq α

abbrev Site := Fin 2 ⊕ Fin 2

/-- Each wire carries its own dimension at both ends. -/
def Leg (dX dY : ℕ) : Site → Type := Sum.elim (fun _ ↦ Fin dX) (fun _ ↦ Fin dY)

instance instFintypeLeg (dX dY : ℕ) : ∀ i, Fintype (Leg dX dY i)
  | .inl _ => inferInstanceAs (Fintype (Fin dX))
  | .inr _ => inferInstanceAs (Fintype (Fin dY))

variable {K : Type*} [Field K] {dX dY r : ℕ}

def target (K : Type*) [Field K] (dX dY : ℕ) : Raw Site K :=
  ⟨Leg dX dY, inferInstance, fun a =>
    if a (.inl 0) = a (.inl 1) ∧ a (.inr 0) = a (.inr 1) then 1 else 0⟩

/-- On the minus cut the second pair of terminals is exchanged. -/
def partner : Bool → Fin 2 → Fin 2
  | false => id
  | true => Fin.rev

@[simp] theorem partner_partner (b : Bool) (i : Fin 2) : partner b (partner b i) = i := by
  cases b <;> simp [partner]

def term (b : Bool) (W : Fin 2 → Fin dX → Fin dY → Fin r → K) : Raw Site K :=
  ⟨Leg dX dY, inferInstance, fun a =>
    ∑ k, ∏ j, W j (a (.inl j)) (a (.inr (partner b j))) k⟩

/-- Ordinary sum decomposition into two factorizations on their respective cuts. -/
structure Factorization (K : Type*) [Field K] (dX dY rp rm : ℕ) where
  plus : Fin 2 → Fin dX → Fin dY → Fin rp → K
  minus : Fin 2 → Fin dX → Fin dY → Fin rm → K
  identity : ∀ x : ∀ i, Leg dX dY i, (target K dX dY).coeff x =
    (term false plus).coeff x + (term true minus).coeff x

/-- The integral matrix identity yields exactly the two fixed-format tensors over each field. -/
def Factorization.ofInt {rp rm : ℕ}
    (Lp Rp : Fin dX → Fin dY → Fin rp → ℤ) (Lm Rm : Fin dX → Fin dY → Fin rm → ℤ)
    (h : ∀ i j a b, (if i = j ∧ a = b then (1 : ℤ) else 0) =
      (∑ k, Lp i a k * Rp j b k) + ∑ k, Lm i b k * Rm j a k) :
    Factorization K dX dY rp rm where
  plus j i a k := (![Lp,Rp] j i a k : ℤ)
  minus j i a k := (![Lm,Rm] j i a k : ℤ)
  identity := by
    intro x
    let i : Fin dX := x (.inl 0)
    let j : Fin dX := x (.inl 1)
    let a : Fin dY := x (.inr 0)
    let b : Fin dY := x (.inr 1)
    have p := h i j a b
    change (if i = j ∧ a = b then (1 : K) else 0) =
      (∑ k, ∏ s, ((![Lp,Rp] s (x (.inl s)) (x (.inr (partner false s))) k : ℤ) : K)) +
        ∑ k, ∏ s, ((![Lm,Rm] s (x (.inl s)) (x (.inr (partner true s))) k : ℤ) : K)
    simp only [Fin.prod_univ_two]
    change (if i = j ∧ a = b then (1 : K) else 0) =
      (∑ k, (Lp i a k : K) * (Rp j b k : K)) + ∑ k, (Lm i b k : K) * (Rm j a k : K)
    split_ifs at p ⊢ with he
    · simpa using congrArg (Int.castRingHom K) p
    · simpa using congrArg (Int.castRingHom K) p

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_FermionTensor
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two integral fermionic channels over every coefficient field -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace Fermion

open scoped BigOperators Classical

/-- Reindex the ordered states and both channels by finite ordinals, then
reduce the integral identity over the chosen field. -/
def Factors.toFactorization {I A P M : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Fintype P] [Fintype M]
    (F : Factors I A P M) (hF : ∀ i j α β, F.entry i j α β = if i=j ∧ α=β then 1 else 0)
    (K : Type*) [Field K] : ShiftedCrossing.Factorization K
      (Fintype.card I) (Fintype.card A) (Fintype.card P) (Fintype.card M) := by
  let c (T : Type) [Fintype T] := (Fintype.equivFin T).symm
  apply ShiftedCrossing.Factorization.ofInt
    (fun i α k ↦ F.plusLeft (c I i) (c A α) (c P k))
    (fun j β k ↦ F.plusRight (c I j) (c A β) (c P k))
    (fun i β k ↦ F.minusLeft (c I i) (c A β) (c M k))
    (fun j α k ↦ F.minusRight (c I j) (c A α) (c M k))
  intro i j α β
  have h := hF (c I i) (c I j) (c A α) (c A β)
  simp only [Equiv.apply_eq_iff_eq, Factors.entry] at h
  by_cases he : i = j ∧ α = β <;> simp only [he, ↓reduceIte] at h ⊢ <;> rw [← h] <;> congr 1
  all_goals
    apply Fintype.sum_equiv (Fintype.equivFin _) _ _
    simp [c]

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_PascalTriangular
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The energy filtration of the exterior Pascal matrix -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset Matrix

/-- A principal minor is lower triangular with every diagonal entry equal to one. -/
@[simp] theorem pascalMinor_self (I : Finset ℕ) : pascalMinor I I = 1 := by
  classical
  unfold pascalMinor stateMinor
  rw [dite_eq_left rfl]
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    change i < j at hij
    simp [Nat.choose_eq_zero_of_lt ((I.orderEmbOfFin rfl).strictMono hij)]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CurvatureBlowup_Blowup
attribute [-instance] _root_.OAI.BinPackingGames.Foundations.PCP.InitialGraph.vertexNonempty
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Infinitesimal rays of a Busemann convex space

The rescalings at the common source of finitely many segments all use the
same ultrafilter. On the resulting rays the equal-parameter distances are
linear, with slopes given by the infima of the original distance ratios.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace CurvatureBlowup

open HyperbolicObstruction Filter Topology Set

variable {X : Type*} [MetricSpace X]

/-- The original scale corresponding to magnification by `n + 1`. -/
def scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

abbrev ultrafilter := Ultrafilter.of (atTop : Filter ℕ)
abbrev Space (o : X) := Book.Blowup ultrafilter scale_pos o
abbrev Section (o : X) := Book.BlowupSection ultrafilter scale_pos o

def sectionOf {o x : X} {a : ℝ → X} (ha : IsSegment a o x) (r : ℝ) : Section o where
  val n := ⟨if r / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 then a (r / ((n : ℝ) + 1)) else o⟩
  bound := by
    refine ⟨max 0 r * dist o x, fun n ↦ ?_⟩
    rw [MetricScale.dist_eq]
    dsimp only
    split_ifs with hn
    · rw [ha.dist_from_source hn, scale, inv_inv, ← mul_assoc,
        mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · simp [mul_nonneg (le_max_left 0 r) dist_nonneg]

/-- The ray obtained by evaluating a segment at `r / (n+1)`. -/
def ray {o x : X} {a : ℝ → X} (ha : IsSegment a o x) (r : ℝ) : Space o :=
  MetricLimit.point (sectionOf ha r)

end CurvatureBlowup

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FiniteMetricModel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite metric configurations for spectral norm rigidity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Every finite labeled configuration of `E` occurs isometrically in `X`. -/
def FiniteMetricModel (X E : Type*) [PseudoMetricSpace X] [PseudoMetricSpace E] : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → E), ∃ q : I → X, ∀ i j, dist (q i) (q j) = dist (p i) (p j)

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_NormPatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite spectral realizations on an open patch of a normed space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Topology

universe w
variable {K V : Type*} [Field K] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Each nonempty finite subset of a patch has the distances, up to positive scale,
of a configuration in a spectral space over the fixed field. Values of the placement
away from the finite subset are unrestricted. -/
def HasFiniteSpectralRealizationsOn (K : Type*) [Field K] {Y : Type*} [MetricSpace Y]
    (U : Set Y) : Prop :=
  ∀ S : Finset Y, S.Nonempty → (S : Set Y) ⊆ U →
    ∃ (X : Type w) (_ : MetricSpace X) (_ : SpectralPlacementPrices K X) (c : ℝ),
      0 < c ∧ ∃ f : Y → X, ∀ p ∈ S, ∀ q ∈ S, dist (f p) (f q) = c * dist p q

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Coupling
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Endpoint couplings in the exterior-algebra wire decomposition

The exponent table records the four placements of two marked indices. Splitting
the first index reduces the range of the two column gaps by an exact factor
of two in each child. Consequently the independent endpoint cost at each leaf
is controlled by the cost of any coupling of the initial marginals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

abbrev EndpointTable := Fin 2 → Fin 2 → ℝ

namespace EndpointTable

noncomputable section

/-- Endpoint masses of a point at fraction `u` along an interval. -/
def bernoulliWeight (u : ℝ) : Fin 2 → ℝ := ![1 - u, u]

/-- Product distribution of the two endpoint choices. -/
def independent (u v : ℝ) : EndpointTable := fun i j ↦ bernoulliWeight u i * bernoulliWeight v j

/-- Cost of the endpoint coupling `w` on the table `N`. -/
def cost (w N : EndpointTable) : ℝ := ∑ i, ∑ j, w i j * N i j

/-- A coupling of the two prescribed Bernoulli distributions. -/
structure IsCoupling (w : EndpointTable) (u v : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  row_sum : ∀ i, ∑ j, w i j = bernoulliWeight u i
  col_sum : ∀ j, ∑ i, w i j = bernoulliWeight v j

/-- The coupling supported on synchronized choices of endpoints. -/
def synchronized (u : ℝ) : EndpointTable := fun i j ↦ if i = j then bernoulliWeight u i else 0

/-- Difference of the upper and lower entries in a column. -/
def gap (N : EndpointTable) (j : Fin 2) : ℝ := N 0 j - N 1 j

/-- Width of the two column gaps. -/
def width (N : EndpointTable) : ℝ := |gap N 0 - gap N 1|

/-- The threshold for the two exterior levels at a node. -/
def midpoint (N : EndpointTable) : ℝ := (gap N 0 + gap N 1) / 2

/-- Exponent tables of the two children in the exterior decomposition. -/
def plus (N : EndpointTable) : EndpointTable := ![fun j ↦ min (N 0 j) (N 1 j + midpoint N), N 1]

def minus (N : EndpointTable) : EndpointTable := ![N 0, fun j ↦ min (N 1 j) (N 0 j - midpoint N)]

/-- The initial gap bound follows from the two triangle inequalities for an
endpoint wire, and remains valid through all splits. -/
def GapBound (t : ℝ) (N : EndpointTable) : Prop := ∀ j, |gap N j| ≤ t

/-- All actual endpoint exponents lie within the specified one-sided slack
of an ideal exponent table. -/
def BoundedBy (actual ideal : EndpointTable) (slack : ℝ) : Prop :=
  ∀ i j, actual i j ≤ ideal i j + slack

end
end EndpointTable

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_EndpointTable_Recursion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from exterior splits of finite wires to a coupled distance bound

At wire dimension `2^n` the root exponents have size `n`. The cost of
choosing a summand and the error in the two adjacent exterior dimensions
are bounded independently of `n`. Their total cost at a fixed depth thus
vanishes after division by `n`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace EndpointTable

open Filter
open scoped Topology

/-- The concrete finite split estimates for the two possible orderings of
the exterior operators. All exponents include the ancestor wire normalization. -/
def HasSplit {X : Type*} (endpoint : X → EndpointTable) (interior : X → ℝ) (t e : ℝ) : Prop :=
  ∀ x c, |c| ≤ t → ∃ y, interior x ≤ interior y + e ∧ endpoint y ≤ endpoint x ∧
    ((∀ j, endpoint y 0 j ≤ endpoint x 1 j + c + e) ∨
     (∀ j, endpoint y 1 j ≤ endpoint x 0 j - c + e))

end EndpointTable

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_FermionBalanced
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Energy conservation in the truncated crossing identity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset
open scoped BigOperators

/-- The finite supercommutator entry, including its binomial multiplier. -/
noncomputable def truncatedRhs (i j α β : State) (s : ℤ) (N : ℕ) : ℤ :=
  let L := order (weight i) (weight j)
  ∑ a ∈ range (L+1), multiplier L a *
    ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
      (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
        blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickFields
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

/-- Normal ordering puts the creator part of the first field on the left and
its annihilator part on the right, crossing every remaining field. -/
def normal (k : Type*) [CommRing k] [Algebra k E] (C A : α → E) : List α → E
  | [] => 1
  | f :: r => C f * normal k C A r + (-1 : k) ^ r.length • (normal k C A r * A f)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_Fock
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite fermion creation and annihilation matrices

The basis vectors are ordered subsets of the modes below a finite cutoff.
Inserting or erasing a mode has the sign of sorting it past the smaller occupied modes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset
open scoped BigOperators

abbrev FockState (N : ℕ) := ↥((range N).powerset)

def FockState.erase {N : ℕ} (S : FockState N) (r : ℕ) : FockState N :=
  ⟨S.val.erase r, mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp S.property))⟩

def FockState.insert {N : ℕ} (S : FockState N) (r : Fin N) : FockState N :=
  ⟨Insert.insert r.val S.val, mem_powerset.mpr <|
    insert_subset (mem_range.mpr r.isLt) (mem_powerset.mp S.property)⟩

variable (K : Type*) [CommRing K] {N : ℕ}

/-- Exterior multiplication by the basis vector at mode `r`. -/
def creation (r : Fin N) : Matrix (FockState N) (FockState N) K := Matrix.of fun α β ↦
  if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0

/-- Contraction against the basis vector at mode `r`. -/
def annihilation (r : Fin N) : Matrix (FockState N) (FockState N) K := (creation K r).transpose

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickPolynomial
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Laurent polynomial entries of mixed normal products

Evaluate the first formal variable at one and the second at the Laurent indeterminate.
For fixed input and output states, a creation at the left can use only an output mode,
and a deletion at the right can use only an input mode. The resulting Laurent polynomial
does not depend on the truncation once these two states fit inside the cutoff.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open LaurentPolynomial

/-- A field is labeled by the choice of variable and its divided derivative order. -/
abbrev FieldLabel := Bool × ℕ

/-- The first variable is set to one, and the second is the Laurent indeterminate. -/
def fieldExponent (side : Bool) (d : ℤ) : ℤ := if side then d else 0

def creationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (r.choose f.2 : ℤ) * T (fieldExponent f.1 ((r : ℤ) - f.2))

def annihilationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (negativeChoose r f.2) * T (fieldExponent f.1 (-(r : ℤ) - 1 - f.2))

/-- The mixed two-block normal product between basis states, as a finite polynomial. -/
def mixedNormal : List FieldLabel → State → State → LaurentPolynomial ℤ
  | [], α, β => if α = β then 1 else 0
  | f :: l, α, β =>
    (∑ r ∈ α, creationCoeff f r * C (wedgeSign r α) * mixedNormal l (α.erase r) β) +
    (-1) ^ l.length * ∑ r ∈ β,
      annihilationCoeff f r * C (wedgeSign r β) * mixedNormal l α (β.erase r)

/-- The only possible Laurent exponent of a monochromatic normal product. -/
def modeDegree (l : List ℕ) (α β : State) : ℤ :=
  ((weight α : ℤ) - weight β - listWeight l) / 2

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickContraction
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scalar contractions between finite fermionic fields -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

/-- The scalar obtained when the annihilation part of one field crosses the
creation part of the other, with the modes truncated at `N`. -/
noncomputable def contractionPolynomial (N : ℕ) (f g : FieldLabel) : LaurentPolynomial ℤ :=
  ∑ r : Fin N, annihilationCoeff f r.val * creationCoeff g r.val

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickFinite
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite exterior-algebra matrices for the Laurent fields -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

/-- Creation part of a differentiated field with modes below `N`. -/
def creationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, creationCoeff f r.val • creation (LaurentPolynomial ℤ) r

/-- Annihilation part of a differentiated field with modes below `N`. -/
def annihilationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, annihilationCoeff f r.val • annihilation (LaurentPolynomial ℤ) r

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickNormalMatrix
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stabilization of normal products on finite Fock spaces -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open Finset LaurentPolynomial

/-- The increasing word of divided derivatives for a single block at one variable. -/
def fieldWord (side : Bool) (I : State) : List FieldLabel :=
  (I.sort (· ≤ ·)).map (Prod.mk side)

/-- The matrix of a normal block in the cutoff Fock space. -/
def fieldMatrix (N : ℕ) (side : Bool) (I : State) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (fieldWord side I)

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_FermionLaurent
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The equal-energy Laurent coefficient of the finite fermionic supercommutator -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Filter LaurentPolynomial

/-- The two truncated product expansions at a fixed equal-energy pair of
states. The states are held fixed while the occupied-mode cutoff goes to infinity. -/
def LaurentCrossingIdentity : Prop :=
  ∀ (i j a b : State), i.Nonempty → i.card = j.card → weight a = weight b → ∀ s : ℤ,
    ∀ᶠ N : ℕ in atTop, ∀ (α β : FockState N), α.val = a → β.val = b →
      (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
        pairing i j * (if a = b then 1 else 0)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integral expansions of the fermionic contraction kernel

After setting `z = 1` and `w = X`, the creation-deletion contraction
is the expansion of a power of `(1-X)⁻¹`. Forward and reversed products
expand at zero and infinity respectively. Multiplication by `1-X` is the
backward difference of their integer-indexed coefficient sequences.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion
open PowerSeries
open scoped PowerSeries

/-- Numerator from differentiating the two ends of the propagator. -/
def kernelNumerator (i j : ℕ) : ℤ := (-1)^i * ((i+j).choose i : ℤ)

/-- The forward expansion of `(1-X)^(-k)`, extended by zero at negative degrees. -/
def forwardKernel (k : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n (invOneSubPow ℤ k).val
  | .negSucc _ => 0

/-- The expansion at infinity of the same rational function. -/
def reverseKernel (k : ℕ) (s : ℤ) : ℤ := (-1)^k * forwardKernel k (-s-k)

/-- On coefficient sequences this is multiplication by `1-X`. -/
def kernelDifference (f : ℤ → ℤ) (s : ℤ) := f s - f (s-1)

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickClear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clearing contraction kernels in a Laurent matrix entry

At a fixed degree, a Laurent polynomial residual uses finitely many
coefficients of the propagator. Clearing a pole of order `L` takes `L`
backward differences before this finite convolution.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion
open Filter LaurentPolynomial

/-- The coefficient action of a Laurent polynomial on a two-sided sequence. -/
def laurentAction (P : LaurentPolynomial ℤ) (f : ℤ → ℤ) (s : ℤ) : ℤ :=
  ∑ t ∈ P.coeff.support, f (s-t) * P.coeff t

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickOrder
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Partial matchings in the product of two normal-ordered fermion words

A matching either retains the first field of the left word, or pairs it with
one remaining field of the right word and erases that field. The matched
scalar is central, and its sign counts the intervening fields.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open scoped BigOperators

variable {α : Type*}

/-- Partial bipartite matchings of the positions of two words. -/
def Matching : List α → List α → Type
  | [], _ => Unit
  | _ :: l, r => Matching l r ⊕ Σ j : Fin r.length, Matching l (r.eraseIdx j.val)

instance matchingFintype : (l r : List α) → Fintype (Matching l r)
  | [], _ => inferInstanceAs (Fintype Unit)
  | _ :: l, r => by
    letI := matchingFintype l r
    letI (j : Fin r.length) := matchingFintype l (r.eraseIdx j.val)
    exact inferInstanceAs (Fintype (_ ⊕ Σ _ : Fin r.length, _))

namespace Matching

/-- All unmatched fields, in their original order across both blocks. -/
def residual : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | x :: _, _, .inl m => x :: residual m
  | _ :: _, _, .inr ⟨_, m⟩ => residual m

/-- The product of all scalar kernels, with the sign from bringing each matched
pair together in the order first-field then second-field. -/
def weight {k : Type*} [CommRing k] (κ : α → α → k) :
    {l r : List α} → Matching l r → k
  | [], _, _ => 1
  | _ :: _, _, .inl m => weight κ m
  | x :: l, r, .inr ⟨j, m⟩ =>
    ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) * weight κ m

end Matching

variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/-- Evaluate each signed matching on an arbitrary function of its residual word. -/
def wickSum (κ : α → α → k) (H : List α → E) (l r : List α) : E :=
  ∑ p : Matching l r, p.weight κ • H p.residual

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickPoles
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pole orders of partial Wick contractions

A matched pair of derivative orders `i,j` contributes `i+j+1` poles.
Each unmatched field has strictly positive doubled energy, so a partial
matching of equal-size lists loses at least one pole.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

variable {α : Type*}

/-- Doubled energy of a list of possibly labeled differentiated fields. -/
def wordWeight (mode : α → ℕ) (l : List α) : ℕ := (l.map (fun x ↦ 2 * mode x + 1)).sum

theorem wordWeight_erase (mode : α → ℕ) (l : List α) (j : Fin l.length) :
    wordWeight mode (l.eraseIdx j.val) + (2 * mode l[j.val] + 1) = wordWeight mode l := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons x l ih =>
    cases j using Fin.cases with
    | zero => simp [wordWeight, Nat.add_comm]
    | succ k =>
      have h := ih k
      simp only [wordWeight, List.map_cons, List.sum_cons, Fin.val_succ,
        List.eraseIdx_cons_succ, List.getElem_cons_succ] at *
      omega

namespace Matching

/-- Total Laurent pole order for the pairs in a Wick matching. -/
def poleOrder (mode : α → ℕ) : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => poleOrder mode p
  | x :: _, r, .inr ⟨j, p⟩ => mode x + mode r[j.val] + 1 + poleOrder mode p

end Matching
end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickApproximation
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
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

def poleEmbed (rev : Bool) (k : ℕ) (P : Polynomial ℤ) : LaurentPolynomial ℤ :=
  if rev then LaurentPolynomial.C ((-1)^k) * (T (-(k:ℤ)) * invert P.toLaurent)
  else P.toLaurent

/-- Coefficientwise approximation of the order-`k` pole with numerator `c`.
The polynomial witnesses use the ordinary variable even in the reverse chart. -/
def PoleApprox (rev : Bool) (k : ℕ) (c : ℤ) (p : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∃ P : ℕ → Polynomial ℤ, (∀ N, p N = poleEmbed rev k (P N)) ∧
    ∀ n : ℕ, ∀ᶠ N in atTop, (P N).coeff n = c * forwardKernel k n

/-- A single kernel retaining precisely the first `n` nonnegative coefficients
in its chosen expansion variable. -/
def trimPole (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  if rev then ∑ t ∈ Finset.range n,
    LaurentPolynomial.C ((-1)^k * c * forwardKernel k (t:ℤ)) * T (-(t:ℤ)-k)
  else ∑ t ∈ Finset.range n, LaurentPolynomial.C (c * forwardKernel k (t:ℤ)) * T t

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickReversal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interchanging the two blocks of a Wick matching -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion.Matching

variable {α : Type*}

/-- Keep a new first field of the right block unpaired. -/
def skipCol (x : α) : {l r : List α} → Matching l r → Matching l (x :: r)
  | [], _, _ => ()
  | _ :: _, _, .inl p => .inl (skipCol x p)
  | _ :: _, _, .inr ⟨j, p⟩ => .inr ⟨j.succ, skipCol x p⟩

/-- Insert a pair joining the row at position `j` to a new right-hand field `x`. -/
def pairAt (x : α) : {l r : List α} → (j : Fin l.length) →
    Matching (l.eraseIdx j.val) r → Matching l (x :: r)
  | [], _, j, _ => Fin.elim0 j
  | _ :: _, _, ⟨0, _⟩, p => .inr ⟨0, p⟩
  | _ :: l, r, ⟨j+1, h⟩, p =>
    match (p : Matching (_ :: l.eraseIdx j) r) with
    | .inl q => .inl (pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q)
    | .inr ⟨k,q⟩ => .inr ⟨k.succ, pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q⟩

/-- The empty matching against a block of length zero. -/
def noCols : (l : List α) → Matching l []
  | [] => ()
  | _ :: l => .inl (noCols l)

/-- The same edges, with the left and right blocks exchanged. -/
def reverse : {l r : List α} → Matching l r → Matching r l
  | [], r, _ => noCols r
  | x :: _, _, .inl p => skipCol x (reverse p)
  | x :: _, _, .inr ⟨j,p⟩ => pairAt x j (reverse p)


end Fermion.Matching

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered unmatched fields under exchange of the two Wick blocks -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion.Matching

variable {α : Type*}

/-- The fields of the left word that survive the contractions, in their original order. -/
def leftRest : {l r : List α} → Matching l r → List α
  | [], _, _ => []
  | x :: _, _, .inl p => x :: leftRest p
  | _ :: _, _, .inr ⟨_,p⟩ => leftRest p

/-- The fields of the right word that survive the contractions, in their original order. -/
def rightRest : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | _ :: _, _, .inl p => rightRest p
  | _ :: _, _, .inr ⟨_,p⟩ => rightRest p

end Fermion.Matching

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickReversalSign
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Signs of Wick contractions under exchange of the blocks -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion.Matching

variable {α k : Type*} [CommRing k]

/-- The number of contracted pairs. -/
def edges : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => edges p
  | _ :: _, _, .inr ⟨_,p⟩ => edges p + 1

@[simp] theorem edges_skipCol (x : α) {l r : List α} (p : Matching l r) :
    edges (skipCol x p) = edges p := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [skipCol, edges, ih]

@[simp] theorem edges_pairAt (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) : edges (pairAt x j p) = edges p + 1 := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · rfl
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩ <;> simp [pairAt, edges, ih]

@[simp] theorem edges_noCols (l : List α) : edges (noCols l) = 0 := by
  induction l <;> simp [noCols, edges, *]

@[simp] theorem edges_reverse {l r : List α} (p : Matching l r) : edges (reverse p) = edges p := by
  induction l generalizing r with
  | nil => simp [reverse, edges]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [reverse, edges, ih]

@[simp] theorem weight_noCols (κ : α → α → k) (l : List α) : weight κ (noCols l) = 1 := by
  induction l <;> simp [noCols, weight, *]

end Fermion.Matching

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickReversalEquiv
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.Fermion.Matching.edges_pairAt _root_.OAI.LinearAlgebra.SpectralBooks.Fermion.Matching.edges_reverse _root_.OAI.LinearAlgebra.SpectralBooks.Fermion.Matching.edges_skipCol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reversing a partial Wick matching twice -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion.Matching

variable {α : Type*}

@[simp] theorem reverse_skipCol (x : α) (l r : List α) (p : Matching l r) :
    reverse (skipCol x p) = (.inl (reverse p) : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [skipCol, reverse, ih]
      rfl
    · exact (congrArg (pairAt (l := x :: r) (r := l) y j.succ) (ih _ p)).trans rfl

@[simp] theorem reverse_pairAt (x : α) (l r : List α) (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    reverse (pairAt x j p) = (.inr ⟨j, reverse p⟩ : Matching (x :: r) l) := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero => rfl
    | succ j =>
      change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩
      · simp only [pairAt, reverse, skipCol, ih]
        rfl
      · exact (congrArg (pairAt (l := x :: r) (r := l) y k.succ)
          (ih _ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ p)).trans rfl

@[simp] theorem reverse_reverse (l r : List α) (p : Matching l r) : reverse (reverse p) = p := by
  induction l generalizing r with
  | nil => exact Subsingleton.elim (α := Unit) _ _
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, reverse_skipCol, ih]
      rfl
    · simp only [reverse, reverse_pairAt, ih]
      rfl

/-- Interchanging blocks induces a bijection on all partial Wick matchings. -/
def reverseEquiv (l r : List α) : Matching l r ≃ Matching r l where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse l r
  right_inv := reverse_reverse r l

end Fermion.Matching

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_Fermion_WickDeterminant
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The full contractions in the fermionic crossing identity

In a complete matching the first field must be contracted. Removing this
field and its partner is precisely the minor occurring in Laplace expansion.
The signs from moving past fields of the left block total a triangular number.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open scoped BigOperators

variable {α k : Type*} [CommRing k]

/-- Scalar contribution of the Wick matchings with no unmatched fields. -/
def fullContractions (κ : α → α → k) (l r : List α) : k :=
  ∑ p : Matching l r, if p.residual.isEmpty then p.weight κ else 0

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_FinitePlaneCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The plane side of the spectral tree-or-plane alternative

The four-point defect is measured at an actual normalized point of the
finite-party tensor spectrum. Its complete geodesic realization is CAT(0).
The geometric non-tree implication produces a Euclidean spectral plane, and
the price of every fixed tensor is convex in the tuple of all its positions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

/-- A characteristic is on the plane side when some finite tensor spectrum in
that characteristic violates the four-point condition of a tree metric. -/
def HasNonTreeWireMetric (K : Type*) [Field K] : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (a b z w : J),
    let d := rawWireDistance φ 1
    max (d a z + d b w) (d a w + d b z) < d a b + d z w

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_ChordGraph_ChordStraightening
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straightening a graph of wires in cyclic order

Choose a packet width for each of the finitely many alternating quadruples.
While two crossing chords carry a packet, straighten it. The sum of the two
cyclic arc lengths' products, weighted by the bit widths, drops by at least
the packet width in each branch. Expanding the bounded-width remainder
costs a constant depending only on the number of sites and the tolerance.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace ChordGraph

open SiteTensor

variable {k : ℕ} {K : Type*} [Field K] [Nonempty (Fin k)]

/-- Four distinct polygon vertices listed in cyclic order. -/
abbrev Quad (k : ℕ) :=
  {p : Fin k × Fin k × Fin k × Fin k // p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2}

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_CompanionProfileScalarExtension
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Transport the certified one-copy decomposition to the field where the companion
measures its image closure. Every table entry is mapped by the supplied ring homomorphism. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CompanionBridge

open scoped BigOperators Classical
open OAI.Computability.BorderVNP.Crossing
noncomputable section
variable {K L : Type*} [Field K] [Field L] {D m : ℕ}

def mapPaid (φ : K →+* L) (e : PaidIdentity K D m) : PaidIdentity L D m where
  count := e.count
  net := e.net
  table := fun a v s x => φ (e.table a v s x)
  placed := e.placed
  identity x := by
    calc
      antipodalTensor L D m x = φ (antipodalTensor K D m x) := by simp [antipodalTensor, apply_ite]
      _ = φ (∑ a, (e.net a).value (e.table a) x) := congrArg φ (e.identity x)
      _ = ∑ a, (e.net a).value (fun v s u => φ (e.table a v s u)) x := by
        simp [Network.value, Network.read, map_sum, map_prod]
  cap := e.cap
  cost_le := e.cost_le
  strict := e.strict

end
end CompanionBridge

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPruneAlgebra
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

abbrev LinTable (K : Type*) (q i : ℕ) := Fin q → Fin i → K
abbrev TriTable (K : Type*) (q i j : ℕ) := Fin q → Fin i → Fin j → K

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarFace_PlanarFaceCertificate
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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
open HyperbolicObstruction.PictureSwitch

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

/-- The manuscript's local tests involve only the port and its face successor. -/
structure Valid (record : D → D × ℕ) : Prop where
  constant : ∀ d, (record (φ d)).1 = (record d).1
  lower : ∀ d, (record d).1 ≤ d
  zero : ∀ d, (record d).1 = d → (record d).2 = 0
  step : ∀ d, (record d).1 ≠ d → (record d).2 = (record (φ d)).2 + 1

variable {φ} {record : D → D × ℕ}

omit [Fintype D] in
theorem Valid.constant_pow (h : Valid φ record) (d : D) (k : ℕ) :
    (record ((φ ^ k) d)).1 = (record d).1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, h.constant, ih]

omit [Fintype D] in
/-- Following the stated number of forward steps actually attains the claimed
minimum. -/
theorem Valid.hits (h : Valid φ record) (d : D) : (φ ^ (record d).2) d = (record d).1 := by
  generalize hn : (record d).2 = n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases hd : (record d).1 = d
    · rw [← hn, h.zero d hd, pow_zero, one_apply, hd]
    · have hs := h.step d hd
      have hrec := ih (record (φ d)).2 (by omega) (φ d) rfl
      rw [← hn, hs, pow_succ, mul_apply, hrec, h.constant]

theorem Valid.eq_leastPort (h : Valid φ record) (d : D) : (record d).1 = leastPort φ d := by
  have hhit := h.hits d
  have hin : φ.SameCycle d (record d).1 := hhit ▸ SameCycle.rfl.pow_right
  refine le_antisymm ?_ (leastPort_le φ hin)
  rw [← forwardDistance_hits φ d, ← h.constant_pow d (forwardDistance φ d)]
  exact h.lower _

/-- The tests have exactly one accepted record at every port. -/
theorem Valid.eq_canonical (h : Valid φ record) (d : D) :
    record d = (leastPort φ d, forwardDistance φ d) := by
  refine Prod.ext (h.eq_leastPort d) ?_
  generalize hn : (record d).2 = n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases hd : (record d).1 = d
    · rw [← hn, h.zero d hd, (forwardDistance_zero_iff φ).2 ((h.eq_leastPort d).symm.trans hd)]
    · have hs := h.step d hd
      have hrec := ih (record (φ d)).2 (by omega) (φ d) rfl
      rw [← hn, hs, forwardDistance_succ φ (fun h' => hd ((h.eq_leastPort d).trans h')), hrec]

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
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchRounds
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

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchCertificates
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
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPartition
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

/-- The simple graph underlying a list of oriented edge endpoints. -/
def underlying (tail head : E → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)
  symm := by
    constructor
    rintro u v ⟨huv, e, he⟩
    exact ⟨huv.symm, e, he.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Connectivity is tested within the patch. -/
def Connected (tail head : E → V) (P : Finset V) : Prop :=
  ((underlying tail head).induce (P : Set V)).Connected

variable [DecidableEq V] [Fintype E]

/-- Edges leaving a patch in the graph induced by the remaining vertices. -/
def boundary (tail head : E → V) (R P : Finset V) : Finset E :=
  Finset.univ.filter fun e =>
    (tail e ∈ P ∧ head e ∈ R \ P) ∨ (head e ∈ P ∧ tail e ∈ R \ P)

/-- A candidate in one removal round. -/
def Candidate (tail head : E → V) (K : ℕ) (ε : ℝ) (R P : Finset V) : Prop :=
  P.Nonempty ∧ P ⊆ R ∧ Connected tail head P ∧ P.card ≤ K ∧
    ((boundary tail head R P).card : ℝ) ≤ ε * P.card

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarTreeNames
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

/-- A zero test, a unit difference bound on edges, and descent at every nonroot. -/
structure DistanceChecks (G : SimpleGraph V) (r : V) (d : V → ℕ) : Prop where
  zero : ∀ v, d v = 0 ↔ v = r
  step : ∀ ⦃v w⦄, G.Adj v w → d v ≤ d w + 1
  descend : ∀ v, v ≠ r → ∃ w, G.Adj v w ∧ d w < d v

/-- The far endpoint of a port's oriented wire. -/
def otherEnd (G : PortGraph V E) {v : V} (p : G.Port v) : V := G.vertex p.1.1 (!p.1.2)

theorem exists_port_of_adj (G : PortGraph V E) {v w : V}
    (h : (underlying G.tail G.head).Adj v w) : ∃ p : G.Port v, otherEnd G p = w := by
  obtain ⟨_, e, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩ := h
  · exact ⟨⟨(e, false), ht⟩, hh⟩
  · exact ⟨⟨(e, true), ht⟩, hh⟩

/-- The selected parent port leads closer and has the least local number among
all ports doing so. -/
def IsParentPort (G : PortGraph V E) (portNum : (v : V) → G.Port v → ℕ) (d : V → ℕ)
    (v : V) (p : G.Port v) : Prop :=
  d (otherEnd G p) < d v ∧ ∀ q : G.Port v, d (otherEnd G q) < d v → portNum v p ≤ portNum v q

theorem existsUnique_parentPort (G : PortGraph V E) (portNum : (v : V) → G.Port v → ℕ)
    (hinj : ∀ v, Function.Injective (portNum v)) {r : V} {d : V → ℕ}
    (hd : DistanceChecks (underlying G.tail G.head) r d) (v : V) (hne : v ≠ r) :
    ∃! p, IsParentPort G portNum d v p := by
  classical
  obtain ⟨w, h, hw⟩ := hd.descend v hne
  obtain ⟨p, hp⟩ := exists_port_of_adj G h
  let desc := fun (n : ℕ) => ∃ q : G.Port v, portNum v q = n ∧ d (otherEnd G q) < d v
  have hex : ∃ n, desc n := ⟨_, p, rfl, hp ▸ hw⟩
  obtain ⟨q, hq, hlt⟩ := Nat.find_spec hex
  have hmin : IsParentPort G portNum d v q :=
    ⟨hlt, fun q' hq' => hq ▸ Nat.find_min' hex ⟨q', rfl, hq'⟩⟩
  exact ⟨q, hmin, fun q' hq' => hinj v (le_antisymm (hq'.2 q hlt) (hmin.2 q' hq'.1))⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPortViews
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

/-- Port numbers, with the four possible port positions indexed from zero. -/
abbrev FourPortNumbering := (v : V) → G.Port v ↪ Fin 4

/-- The paired port on the same wire, retaining its new incoming/outgoing side. -/
def pairedPort {v : V} (p : G.Port v) : G.Port (G.vertex p.1.1 (!p.1.2)) :=
  ⟨(p.1.1, !p.1.2), rfl⟩

/-- The neighbor and its arrival port as seen from a numbered departure slot. -/
noncomputable def portStep (num : G.FourPortNumbering) (v : V) (i : Fin 4) : Option (V × Fin 4) := by
  classical
  exact if h : ∃ p : G.Port v, num v p = i then
    let p := h.choose
    some (G.vertex p.1.1 (!p.1.2), num _ (G.pairedPort p)) else none

@[simp] theorem portStep_port (num : G.FourPortNumbering) {v : V} (p : G.Port v) :
    G.portStep num v (num v p) = some (G.vertex p.1.1 (!p.1.2), num _ (G.pairedPort p)) := by
  classical
  have h : ∃ q : G.Port v, num v q = num v p := ⟨p, rfl⟩
  unfold portStep
  rw [dite_eq_left h]
  exact congrArg (fun q : G.Port v => some (G.vertex q.1.1 (!q.1.2), num _ (G.pairedPort q)))
    ((num v).injective h.choose_spec)

@[simp] theorem portStep_missing (num : G.FourPortNumbering) (v : V) (i : Fin 4)
    (h : ¬∃ p : G.Port v, num v p = i) : G.portStep num v i = none := by
  classical
  simp [portStep, h]

universe u

end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarCertSize_PlanarCertificateSize
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

/-- Degree counts ports, so each loop contributes twice. -/
theorem card_ports_le (G : PortGraph V E) {N : ℕ} (hv : Fintype.card V ≤ N)
    (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4) : Fintype.card (E × Bool) ≤ 4*N := by
  calc
    Fintype.card (E × Bool) = Fintype.card ((v : V) × G.Port v) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv fun p : E × Bool => G.vertex p.1 p.2)).symm
    _ = ∑ v, Fintype.card (G.Port v) := Fintype.card_sigma
    _ ≤ ∑ _ : V, 4 := Finset.sum_le_sum fun v _ => hdeg v
    _ ≤ 4*N := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 4 hv

theorem card_edges_le (G : PortGraph V E) {N : ℕ} (hv : Fintype.card V ≤ N)
    (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4) : Fintype.card E ≤ 2*N := by
  have h := card_ports_le G hv hdeg
  simp only [Fintype.card_prod, Fintype.card_bool] at h
  omega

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

/-- Each face's forward-distance field is bounded by the number of darts.
This includes faces traversing repeated vertices. -/
theorem faceDistance_le (G : PortGraph V E) [LinearOrder (E × Bool)]
    {N : ℕ} (hv : Fintype.card V ≤ N) (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4)
    (φ : Equiv.Perm (E × Bool)) {record : E × Bool → (E × Bool) × ℕ}
    (hc : PlanarFace.Valid φ record) (p : E × Bool) : (record p).2 ≤ 4*N := by
  rw [hc.eq_canonical]
  exact (PlanarFace.forwardDistance_lt_card φ p).le.trans (card_ports_le G hv hdeg)

/-- Scalar fields at a vertex, including the parent port with zero at the root. -/
inductive VertexField
  | distance | parentPort | subtreeSize | preorderName | subtreeEdges | subtreeFaces
  | removalRound | patchName
  deriving DecidableEq

instance instFintypeVertexField : Fintype VertexField :=
  Fintype.ofList [.distance, .parentPort, .subtreeSize, .preorderName,
    .subtreeEdges, .subtreeFaces, .removalRound, .patchName] (by intro f; cases f <;> simp)

/-- Fields attached to each of the four port positions. -/
inductive PortField
  | minimumVertex | minimumPort | forwardDistance
  deriving DecidableEq

instance instFintypePortField : Fintype PortField :=
  Fintype.ofList [.minimumVertex, .minimumPort, .forwardDistance] (by intro f; cases f <;> simp)

/-- Root flag, port directions in order (with an unused code), and the
bounded numerical fields. -/
abbrev BaseAlphabet (N : ℕ) :=
  Bool × (Fin 4 → Option Bool) × (VertexField ⊕ (Fin 4 × PortField) → Fin (4*N+1))

theorem baseAlphabet_card (N : ℕ) : Fintype.card (BaseAlphabet N) = 162 * (4*N+1)^20 := by
  have hV : Fintype.card VertexField = 8 := by decide
  have hP : Fintype.card PortField = 3 := by decide
  simp [BaseAlphabet, Fintype.card_sum, hV, hP, ← Nat.mul_assoc]

/-- The polynomial alphabet bound for one base label. It can be composed with
the constant number of entries in the bounded port-walk view. -/
theorem baseAlphabet_card_le {N : ℕ} (hN : 1 ≤ N) :
    Fintype.card (BaseAlphabet N) ≤ (2*N)^68 := by
  have h2 : 2 ≤ 2*N := by omega
  have hconst : 162 ≤ (2*N)^8 := (by decide : 162 ≤ 2^8).trans (Nat.pow_le_pow_left h2 8)
  have h4 : 4 ≤ (2*N)^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left h2 2)
  have hfield : 4*N+1 ≤ (2*N)^3 := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (2*N) h4]
  rw [baseAlphabet_card]
  calc
    162 * (4*N+1)^20 ≤ (2*N)^8 * ((2*N)^3)^20 := Nat.mul_le_mul hconst (Nat.pow_le_pow_left hfield 20)
    _ = (2*N)^68 := by rw [← pow_mul, ← pow_add]

end PlanarCertSize

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPortParents
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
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

/-- The port of the same wire at its opposite end. -/
def reversePort {v : V} (p : G.Port v) : G.Port (otherEnd G p) :=
  ⟨(p.val.1, !p.val.2), rfl⟩

@[simp] theorem otherEnd_reversePort {v : V} (p : G.Port v) :
    otherEnd G (reversePort G p) = v := by
  simpa [otherEnd, reversePort] using p.property

variable (portNum : (v : V) → G.Port v → ℕ)
  (hinj : ∀ v, Function.Injective (portNum v)) {r : V} {d : V → ℕ}
  (hd : DistanceChecks (underlying G.tail G.head) r d)

/-- The port with the least number among those leading toward the root. -/
noncomputable def canonicalParentPort (v : V) (hv : v ≠ r) : G.Port v :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose

/-- Follow the canonical port toward the root; the root is its own parent. -/
noncomputable def canonicalParent (v : V) : V :=
  if hv : v ≠ r then otherEnd G (canonicalParentPort G portNum hinj hd v hv) else r

@[simp] theorem canonicalParent_root : canonicalParent G portNum hinj hd r = r := by
  simp [canonicalParent]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PortPinning
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pinning a connected rooted port graph by local names

If the vertex and edge names form a local bijection onto a connected graph,
every name has the same fiber size. Having exactly one preimage of the root
forces a global isomorphism. Distinct port numbers at a vertex make this
root-preserving naming unique, including edge names in a multigraph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E W D : Type*} {G : PortGraph V E} {H : PortGraph W D}

/-- One can move across a wire in either direction. -/
def Adj (G : PortGraph V E) (x y : V) : Prop :=
  ∃ e : E, ∃ b : Bool, G.vertex e b = x ∧ G.vertex e (!b) = y

/-- All vertices are reachable from the distinguished root. -/
def ConnectedFrom (G : PortGraph V E) (root : V) : Prop :=
  ∀ v, Relation.ReflTransGen G.Adj root v

/-- A consistent naming is a local bijection on incident ports, preserving
incoming and outgoing directions. -/
structure Covering (G : PortGraph V E) (H : PortGraph W D) where
  vertexName : V → W
  edgeName : E → D
  incidence : ∀ e b, vertexName (G.vertex e b) = H.vertex (edgeName e) b
  lift : ∀ (d : D) (b : Bool) (v : V), vertexName v = H.vertex d b →
    ∃! e : E, G.vertex e b = v ∧ edgeName e = d

namespace Covering

theorem unique_next (f : Covering G H) {x y : W}
    (hx : ∃! v, f.vertexName v = x) (hxy : H.Adj x y) : ∃! v, f.vertexName v = y := by
  obtain ⟨d,b,rfl,rfl⟩ := hxy
  obtain ⟨v,hv,hu⟩ := hx
  obtain ⟨e,he,heu⟩ := f.lift d b v hv
  refine ⟨G.vertex e (!b), (f.incidence _ _).trans (by rw [he.2]), ?_⟩
  intro u huf
  obtain ⟨e',he',_⟩ := f.lift d (!b) u huf
  have htail : G.vertex e' b = v := hu _ ((f.incidence _ _).trans (by rw [he'.2]))
  have ee : e' = e := heu _ ⟨htail, he'.2⟩
  exact he'.1.symm.trans (congrArg (fun t => G.vertex t (!b)) ee)

/-- With a single root preimage the fiber of each other vertex is a singleton. -/
theorem unique_vertex (f : Covering G H) {r : W} (connected : H.ConnectedFrom r)
    (root : ∃! v, f.vertexName v = r) (x : W) : ∃! v, f.vertexName v = x := by
  induction connected x with
  | refl => exact root
  | tail _ hxy ih => exact unique_next f ih hxy

/-- The local tests uniquely identify both endpoints and wires of the pinned graph. -/
theorem bijective_names (f : Covering G H) {r : W} (connected : H.ConnectedFrom r)
    (root : ∃! v, f.vertexName v = r) :
    Function.Bijective f.vertexName ∧ Function.Bijective f.edgeName := by
  have verts := f.unique_vertex connected root
  have edges (d : D) : ∃! e, f.edgeName e = d := by
    obtain ⟨v,hv,hu⟩ := verts (H.tail d)
    obtain ⟨e,he,heu⟩ := f.lift d false v hv
    refine ⟨e, he.2, fun e' he' => heu _ ⟨hu _ ((f.incidence _ false).trans (by rw [he']; rfl)), he'⟩⟩
  exact ⟨(Function.bijective_iff_existsUnique _).mpr verts, (Function.bijective_iff_existsUnique _).mpr edges⟩

/-- Number the two kinds of ports at each vertex. Two consistent namings
agree at the root, and each port then determines the unique next edge and
vertex name. -/
theorem names_unique (f g : Covering G H) (label : D → Bool → ℕ)
    (local_inj : ∀ e d b, H.vertex e b = H.vertex d b → label e b = label d b → e = d)
    (sameLabels : ∀ e b, label (f.edgeName e) b = label (g.edgeName e) b)
    {r : V} (connected : G.ConnectedFrom r) (root : f.vertexName r = g.vertexName r) :
    f.vertexName = g.vertexName ∧ f.edgeName = g.edgeName := by
  have atEdge (e : E) (b : Bool) (h : f.vertexName (G.vertex e b) = g.vertexName (G.vertex e b)) :
      f.edgeName e = g.edgeName e :=
    local_inj _ _ _ ((f.incidence _ _).symm.trans (h.trans (g.incidence _ _))) (sameLabels _ _)
  have v (x : V) : f.vertexName x = g.vertexName x := by
    induction connected x with
    | refl => exact root
    | tail _ hxy ih =>
      obtain ⟨e,b,rfl,rfl⟩ := hxy
      rw [f.incidence, g.incidence, atEdge e b ih]
  exact ⟨funext v, funext fun e => atEdge e false (v _)⟩

end Covering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_MapType
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local types for the sum over rooted numbered maps -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

/-- Root flag and ordered list of port directions. Numbers start at zero and
`true` denotes the head port of an oriented edge. -/
structure MapType where
  degree : Fin 5
  root : Bool
  direction : Fin degree.val → Bool
  deriving DecidableEq, Fintype

end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarSeparatorCharge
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
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPortRotation
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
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

/-- The cyclic successor on ports has exactly one cycle at each nonisolated vertex. -/
structure Rotation where
  turn : Equiv.Perm (E × Bool)
  sameCycle : ∀ a b, turn.SameCycle a b ↔ G.vertex a.1 a.2 = G.vertex b.1 b.2

/-- Switch to the port at the other end of this edge. -/
def cross : Equiv.Perm (E × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := by rintro ⟨e, b⟩; cases b <;> rfl
  right_inv := by rintro ⟨e, b⟩; cases b <;> rfl

theorem cross_sq : (cross (E := E)) * cross = 1 := by
  apply Equiv.ext
  rintro ⟨e, b⟩
  cases b <;> rfl

namespace Rotation

variable {G} (ρ : G.Rotation)

/-- The boundary permutation of an oriented ribbon graph turns immediately
after crossing the edge. -/
def picture : PictureMap (E × Bool) where
  face := ρ.turn * cross
  edge := cross
  edge_sq := cross_sq
  edge_ne := by
    rintro ⟨e, b⟩ h
    have := congrArg Prod.snd h
    cases b <;> contradiction

@[simp] theorem picture_vertex : ρ.picture.vertex = ρ.turn := by
  change (ρ.turn * cross) * cross = ρ.turn
  rw [mul_assoc, cross_sq, mul_one]

/-- Map each vertex to its literal dart cycle. All vertices are incident when
a connected graph has more than one vertex. -/
noncomputable def vertexCycle (hp : ∀ v, Nonempty (G.Port v)) (v : V) : ρ.picture.GraphVertex :=
  ρ.picture.vertexClass (Classical.choice (hp v)).val

@[simp] theorem vertexCycle_port (hp : ∀ v, Nonempty (G.Port v)) (p : E × Bool) :
    ρ.vertexCycle hp (G.vertex p.1 p.2) = ρ.picture.vertexClass p := by
  apply (ρ.picture.vertexClass_eq_iff _ _).mpr
  rw [ρ.picture_vertex, ρ.sameCycle]
  exact (Classical.choice (hp _)).property

end Rotation
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarNumberedRotation
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rotation obtained by reading port numbers cyclically -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : PortGraph V E)

/-- The ports at each vertex are numbered consecutively, starting from zero. -/
abbrev Numbering := (v : V) → G.Port v ≃ Fin (Fintype.card (G.Port v))

namespace Numbering

variable {G} (num : G.Numbering)

/-- The next local port number, with wrapping at the last port. -/
def successor (v : V) : Perm (G.Port v) := (num v).symm.permCongr (finRotate _)

def groupPorts : (Σ v, G.Port v) ≃ E × Bool :=
  Equiv.sigmaFiberEquiv (fun p : E × Bool => G.vertex p.1 p.2)

/-- Apply the cyclic successor in the appropriate vertex fiber. -/
def turn : Perm (E × Bool) :=
  (groupPorts (G := G)).permCongr (Equiv.sigmaCongrRight num.successor)

theorem turn_port {v : V} (p : G.Port v) : num.turn p.val = (num.successor v p).val := by
  rcases p with ⟨p, rfl⟩
  rfl

theorem finRotate_sameCycle {n : ℕ} (a b : Fin n) : (finRotate n).SameCycle a b := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    cases n with
    | zero => exact (show a = b by apply Fin.ext; omega).sameCycle _
    | succ n => exact isCycle_finRotate.sameCycle (by simp) (by simp)

/-- The cyclic order obtained from port numbers has precisely the vertex fibers as cycles. -/
def rotation : G.Rotation where
  turn := num.turn
  sameCycle := by
    intro a b
    constructor
    · intro h
      apply sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm V))
        (j := fun p => G.vertex p.1 p.2) ?_ h)
      intro p
      have ht := num.turn_port (⟨p, rfl⟩ : G.Port (G.vertex p.1 p.2))
      change G.vertex (num.turn p).1 (num.turn p).2 = G.vertex p.1 p.2
      rw [ht]
      exact (num.successor _ ⟨p, rfl⟩).property
    · intro h
      let v := G.vertex a.1 a.2
      let f : Fin (Fintype.card (G.Port v)) → E × Bool := fun i => ((num v).symm i).val
      have hh : ∀ i, f (finRotate _ i) = num.turn (f i) := by
        intro i
        rw [show num.turn (f i) = _ from num.turn_port ((num v).symm i)]
        simp [f, successor]
      have t := semiconj_perm_sameCycle hh
        (finRotate_sameCycle (num v ⟨a, rfl⟩) (num v ⟨b, h.symm⟩))
      simpa [f] using t

end Numbering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_PlanarPortEuler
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

theorem port_eq_of_number_eq (num : (v : V) → G.Port v ↪ Fin 4)
    {v w : V} (p : G.Port v) (q : G.Port w) (hv : v = w)
    (hn : num v p = num w q) : p.val = q.val := by
  subst w
  exact congrArg Subtype.val ((num v).injective hn)

/-- Name a port by the name of its incident vertex followed by its number
there. Injectivity holds for the two distinct ports of a loop as well. -/
def namedPortKey (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) :
    (E × Bool) ↪ (ℕ ×ₗ Fin 4) where
  toFun d := toLex (key (G.vertex d.1 d.2), num _ ⟨d, rfl⟩)
  inj' := by
    intro a b h
    have h₁ := congrArg (fun k : ℕ ×ₗ Fin 4 => (ofLex k).1) h
    have h₂ := congrArg (fun k : ℕ ×ₗ Fin 4 => (ofLex k).2) h
    exact port_eq_of_number_eq G num ⟨a, rfl⟩ ⟨b, rfl⟩ (key.injective h₁) h₂

/-- The exact port order used to identify the least port on a face. -/
@[instance_reducible] def namedPortOrder (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) : LinearOrder (E × Bool) :=
  LinearOrder.lift' (G.namedPortKey key num) (G.namedPortKey key num).injective

end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RootedMap
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite set of rooted, numbered spherical maps

A map includes the edge directions and the consecutive numbers of all ports.
A drawing supplies no extra data. The root and port numbers make the
isomorphism between any two named presentations unique.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph

variable {V E W D X Y : Type*}

/-- A connected, rooted, oriented multigraph with at most four numbered ports
at each vertex. The root supplies a vertex even when the graph has no edges. -/
structure RootedMap (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] where
  graph : PortGraph V E
  root : V
  num : graph.Numbering
  degree : ∀ v, Fintype.card (graph.Port v) ≤ 4
  connected : graph.ConnectedFrom root

namespace RootedMap

variable [Fintype V] [Fintype E] [DecidableEq V]
variable [Fintype W] [Fintype D] [DecidableEq W]
variable [Fintype X] [Fintype Y] [DecidableEq X]
variable (M : RootedMap V E) (H : RootedMap W D)

/-- The genus of the rotation determined by the numbering is zero. -/
def Spherical [DecidableEq E] : Prop := M.num.rotation.picture.GenusZero

/-- The root flag and port directions read in order of the port numbers. -/
def typeAt (v : V) : MapType where
  degree := ⟨_, Nat.lt_succ_of_le (M.degree v)⟩
  root := decide (v = M.root)
  direction i := ((M.num v).symm i).val.2

/-- Number of the given end of an oriented edge at its incident vertex. -/
def portNumber (e : E) (b : Bool) : ℕ := (M.num _ ⟨(e,b),rfl⟩).val

theorem portNumber_injective {e d : E} {b : Bool}
    (hv : M.graph.vertex e b = M.graph.vertex d b)
    (hn : M.portNumber e b = M.portNumber d b) : e = d := by
  have h := port_eq_of_number_eq' ⟨(e,b),rfl⟩ ⟨(d,b),rfl⟩ hv hn
  exact congrArg Prod.fst h
where
  port_eq_of_number_eq' {v w : V} (p : M.graph.Port v) (q : M.graph.Port w)
      (h : v = w) (hs : (M.num v p).val = (M.num w q).val) : p.val = q.val := by
    subst w
    exact congrArg Subtype.val ((M.num v).injective (Fin.ext hs))

/-- A map isomorphism preserves the root, orientation, and each port number. -/
@[ext] structure Iso where
  vertex : V ≃ W
  edge : E ≃ D
  incidence : ∀ e b, vertex (M.graph.vertex e b) = H.graph.vertex (edge e) b
  root : vertex M.root = H.root
  number : ∀ e b, M.portNumber e b = H.portNumber (edge e) b

namespace Iso

variable {M H} {T : RootedMap X Y}

def refl (M : RootedMap V E) : Iso M M :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

def symm (f : Iso M H) : Iso H M where
  vertex := f.vertex.symm
  edge := f.edge.symm
  incidence e b := by
    apply f.vertex.injective
    simpa using (f.incidence (f.edge.symm e) b).symm
  root := f.vertex.symm_apply_eq.mpr f.root.symm
  number e b := by simpa using (f.number (f.edge.symm e) b).symm

def trans (f : Iso M H) (g : Iso H T) : Iso M T where
  vertex := f.vertex.trans g.vertex
  edge := f.edge.trans g.edge
  incidence e b := (congrArg g.vertex (f.incidence e b)).trans (g.incidence _ _)
  root := (congrArg g.vertex f.root).trans g.root
  number e b := (f.number e b).trans (g.number _ _)

/-- The isomorphism supplies the incidence-by-incidence covering used in
the pinning argument. -/
def covering (f : Iso M H) : Covering M.graph H.graph where
  vertexName := f.vertex
  edgeName := f.edge
  incidence := f.incidence
  lift d b v hv := by
    refine ⟨f.edge.symm d, ⟨f.vertex.injective ?_, f.edge.apply_symm_apply _⟩, ?_⟩
    · simpa [f.incidence] using hv.symm
    · exact fun e he => f.edge.eq_symm_apply.mpr he.2

/-- Pinning identifies even parallel edges and the separate ports of loops. -/
instance instSubsingleton : Subsingleton (Iso M H) where
  allEq f g := by
    obtain ⟨hv,he⟩ := f.covering.names_unique g.covering H.portNumber
      (fun _ _ _ => H.portNumber_injective) (fun e b => (f.number e b).symm.trans (g.number e b))
      M.connected (f.root.trans g.root.symm)
    exact Iso.ext (Equiv.ext (congrFun hv)) (Equiv.ext (congrFun he))

/-- A consistent covering preserving the numbered ports, with exactly one
preimage of the root, identifies the two maps. -/
def ofCovering (f : Covering M.graph H.graph) (root : f.vertexName M.root = H.root)
    (pinned : ∃! v, f.vertexName v = H.root)
    (number : ∀ e b, M.portNumber e b = H.portNumber (f.edgeName e) b) :
    Iso M H :=
  let h := f.bijective_names H.connected pinned
  ⟨Equiv.ofBijective _ h.1, Equiv.ofBijective _ h.2, f.incidence, root, number⟩

end Iso

instance instFinite : Finite (PortGraph V E) :=
  Finite.of_injective (fun G : PortGraph V E => (G.tail, G.head)) (by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    simpa using h)

instance instFinite_1 : Finite (RootedMap V E) :=
  Finite.of_injective (fun M : RootedMap V E => (⟨M.graph, (M.root, M.num)⟩ :
    Σ G : PortGraph V E, V × G.Numbering)) (by
      rintro ⟨G,r,n,d,c⟩ ⟨G',r',n',d',c'⟩ h
      cases h
      rfl)

end RootedMap

/-- A representative with finite integer vertex and edge names. Both
cardinalities are bounded because each edge uses two ports. -/
structure MapRep (N : ℕ) where
  vertexCount : Fin (N+1)
  edgeCount : Fin (2*N+1)
  map : RootedMap (Fin vertexCount.val) (Fin edgeCount.val)
  spherical : map.Spherical

namespace MapRep

variable {N : ℕ}

instance instFinite : Finite (MapRep N) :=
  Finite.of_injective (fun M : MapRep N => (⟨M.vertexCount, M.edgeCount, M.map⟩ :
    Σ n : Fin (N+1), Σ e : Fin (2*N+1), RootedMap (Fin n.val) (Fin e.val))) (by
      rintro ⟨v,e,m,h⟩ ⟨v',e',m',h'⟩ h
      cases h
      rfl)

def isoSetoid (N : ℕ) : Setoid (MapRep N) where
  r M H := Nonempty (RootedMap.Iso M.map H.map)
  iseqv := ⟨fun M => ⟨.refl M.map⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

end MapRep

/-- The manuscript's finite set `𝓜_N` of spherical maps up to isomorphism. -/
abbrev MapClass (N : ℕ) := Quotient (MapRep.isoSetoid N)

namespace MapClass

variable {N : ℕ}

noncomputable instance instFintype : Fintype (MapClass N) := Fintype.ofFinite _

/-- Equality of map classes is equivalent to an incidence-, numbering-, and
root-preserving isomorphism of their representatives. -/
theorem eq_iff_iso (M H : MapRep N) :
    (Quotient.mk (MapRep.isoSetoid N) M = Quotient.mk _ H) ↔ Nonempty (RootedMap.Iso M.map H.map) :=
  Quotient.eq

end MapClass
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PortGraph_RootedMapRelabel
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

/-- Restrict bijective vertex and edge names to the ports incident to a vertex. -/
def incidentEquiv {G : PortGraph V E} {H : PortGraph W D} (a : V ≃ W) (b : E ≃ D)
    (inc : ∀ e t, a (G.vertex e t) = H.vertex (b e) t) (v : V) :
    G.Port v ≃ H.Port (a v) where
  toFun p := ⟨(b p.val.1, p.val.2), (inc _ _).symm.trans (congrArg a p.property)⟩
  invFun p := ⟨(b.symm p.val.1, p.val.2), a.injective (by simpa only [inc, b.apply_symm_apply] using p.property)⟩
  left_inv p := Subtype.ext (Prod.ext (b.symm_apply_apply _) rfl)
  right_inv p := Subtype.ext (Prod.ext (b.apply_symm_apply _) rfl)

namespace RootedMap

variable [Fintype V] [Fintype E] [DecidableEq V]
variable [Fintype W] [Fintype D] [DecidableEq W]

omit [Fintype W] in
theorem slot_val_eq {G : PortGraph W D} (n : G.Numbering) {v w : W}
      (p : G.Port v) (q : G.Port w) (h : p.val = q.val) : (n v p).val = (n w q).val := by
    rcases p with ⟨p,rfl⟩
    rcases q with ⟨q,rfl⟩
    change p = q at h
    subst q
    rfl

namespace Iso

variable {M : RootedMap V E} {H : RootedMap W D} (f : M.Iso H)

abbrev portEquiv (v : V) : M.graph.Port v ≃ H.graph.Port (f.vertex v) :=
  incidentEquiv f.vertex f.edge f.incidence v

/-- A corresponding port retains its number. -/
theorem map_num (v : V) (p : M.graph.Port v) :
    (M.num v p).val = (H.num _ (f.portEquiv v p)).val := by
  rcases p with ⟨⟨e,t⟩,rfl⟩
  calc
    _ = H.portNumber (f.edge e) t := f.number e t
    _ = _ := slot_val_eq H.num ⟨_,rfl⟩ (f.portEquiv _ ⟨(e,t),rfl⟩) rfl

end Iso

end RootedMap
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_UniformDecorations_UniformDecorations
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

abbrev Bits (w : ℕ) := Fin (2^w)
abbrev Tag := (θ : MapType) × Fin θ.degree.val
abbrev Address (w : ℕ) := (θ : MapType) × (Fin θ.degree.val → Bits w)
abbrev Tables (K : Type*) (w : ℕ) := (θ : MapType) → (Fin θ.degree.val → Bits w) → K

/-- A table can include a zero off the allowed range at each tensor port. -/
structure Spec (K : Type*) (s h : ℕ) where
  vertexOK : MapType → Bits h → Prop
  edgeOK : (Bits h × Tag) → (Bits h × Tag) → Prop
  tensor : (θ : MapType) → Bits h → (Fin θ.degree.val → Bits s) → K

/-- Type and port information occupies a fixed number of bits at each end. -/
@[irreducible] def tagWidth := Nat.clog 2 (Fintype.card Tag)

/-- Port slots in the type of a concrete vertex, in order. -/
structure View {V E : Type*} (G : PortGraph V E) where
  typeAt : V → MapType
  slot : (v : V) → G.Port v ≃ Fin (typeAt v).degree.val
  direction_slot : ∀ v (p : G.Port v), (typeAt v).direction (slot v p) = p.val.2

namespace View

variable {V E : Type*} {G : PortGraph V E} (M : View G)

def tag (e : E) (b : Bool) : Tag :=
  ⟨M.typeAt (G.vertex e b), M.slot _ ⟨(e,b),rfl⟩⟩

def endpoint {h : ℕ} (d : V → Bits h) (e : E) (b : Bool) : Bits h × Tag :=
  (d (G.vertex e b), M.tag e b)

def localize {K : Type*} {w : ℕ} (U : Tables K w) (v : V)
    (x : G.Port v → Bits w) : K :=
  U (M.typeAt v) (fun i => x ((M.slot v).symm i))

end View

namespace Spec

variable {K : Type*} {s h : ℕ} (S : Spec K s h)

variable {V E : Type*} {G : PortGraph V E} (M : View G)

/-- Tests on the original decorated graph. -/
def Valid (d : V → Bits h) : Prop :=
  (∀ v, S.vertexOK (M.typeAt v) (d v)) ∧
    ∀ e, S.edgeOK (M.endpoint d e false) (M.endpoint d e true)

variable [CommSemiring K] [Fintype V] [Fintype E]

/-- The sum over vertex decorations and original tensor indices. -/
def decoratedContraction (d : V → Bits h) : K :=
  G.contraction (A := fun _ => Bits s) (fun v x => S.tensor (M.typeAt v) (d v) (fun i => x ((M.slot v).symm i)))

end Spec

section Maps

variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {K : Type*} [CommSemiring K] {w : ℕ}

/-- Read the ordered ports and root flag of a rooted map. -/
def view (M : RootedMap V E) : View M.graph where
  typeAt := M.typeAt
  slot := M.num
  direction_slot v p := congrArg (fun q : M.graph.Port v => q.val.2) ((M.num v).symm_apply_apply p)

/-- Contraction with one table shared by all vertices of a type. -/
def eval (M : RootedMap V E) (U : Tables K w) : K :=
  M.graph.contraction (A := fun _ => Bits w) ((view M).localize U)

theorem mapType_ext {θ τ : MapType}
    (hd : θ.degree.val = τ.degree.val) (hr : θ.root = τ.root)
    (hf : ∀ (i : Fin θ.degree.val) (j : Fin τ.degree.val), i.val = j.val →
      θ.direction i = τ.direction j) : θ = τ := by
  rcases θ with ⟨d,r,f⟩
  rcases τ with ⟨d',r',g⟩
  obtain rfl : d = d' := Fin.ext hd
  obtain rfl : r = r' := hr
  congr
  exact funext fun i => hf i i rfl

variable {M : RootedMap V E} {H : RootedMap W D}

theorem slot_transport (f : M.Iso H) (v : V)
    (i : Fin (M.typeAt v).degree.val) (j : Fin (H.typeAt (f.vertex v)).degree.val)
    (he : i.val = j.val) :
    f.portEquiv v ((M.num v).symm i) = (H.num _).symm j := by
  change Fin (Fintype.card (M.graph.Port v)) at i
  change Fin (Fintype.card (H.graph.Port (f.vertex v))) at j
  apply (H.num _).injective
  apply Fin.ext
  rw [Equiv.apply_symm_apply, ← f.map_num, Equiv.apply_symm_apply]
  exact he

/-- Map isomorphisms preserve the type at every vertex. -/
theorem typeAt_iso (f : M.Iso H) (v : V) : M.typeAt v = H.typeAt (f.vertex v) := by
  apply mapType_ext
  · exact Fintype.card_congr (f.portEquiv v)
  · simp [RootedMap.typeAt, ← f.root]
  · intro i j he
    exact congrArg (fun p : H.graph.Port (f.vertex v) => p.val.2) (slot_transport f v i j he)

theorem address_ext {w : ℕ} {θ τ : MapType} (hθ : θ = τ)
    {x : Fin θ.degree.val → Bits w} {y : Fin τ.degree.val → Bits w}
    (h : ∀ i j, i.val = j.val → x i = y j) : (⟨θ,x⟩ : Address w) = ⟨τ,y⟩ := by
  subst τ
  exact congrArg (Sigma.mk θ) (funext fun i => h i i rfl)

omit [CommSemiring K] in
/-- A local entry is preserved under simultaneous relabeling of wires and vertices. -/
theorem localize_iso (f : M.Iso H) (U : Tables K w) (a : E → Bits w) (v : V) :
    (view M).localize U v (M.graph.atVertex a v) =
      (view H).localize U (f.vertex v) (H.graph.atVertex (a ∘ f.edge.symm) _) := by
  apply congrArg (fun j : Address w => U j.1 j.2) (address_ext (typeAt_iso f v) ?_)
  intro i j he
  change a ((M.num v).symm i).val.1 = a (f.edge.symm ((H.num _).symm j).val.1)
  rw [← slot_transport f v i j he]
  exact congrArg a (f.edge.symm_apply_apply _).symm

/-- The contraction descends to rooted, oriented, numbered map classes. -/
theorem eval_iso (f : M.Iso H) (U : Tables K w) : eval M U = eval H U := by
  unfold eval PortGraph.contraction
  apply Fintype.sum_equiv (f.edge.arrowCongr (Equiv.refl (Bits w)))
  intro a
  exact Fintype.prod_equiv f.vertex _ _ (localize_iso f U a)

/-- A numbered, oriented port has the same type and slot in either presentation. -/
theorem tag_iso (f : M.Iso H) (e : E) (b : Bool) :
    (view M).tag e b = (view H).tag (f.edge e) b := by
  have tag_ext {θ τ : MapType} (hθ : θ = τ) {i : Fin θ.degree.val} {j : Fin τ.degree.val}
      (hi : i.val = j.val) : (⟨θ,i⟩ : Tag) = ⟨τ,j⟩ := by
    subst τ
    exact congrArg (Sigma.mk θ) (Fin.ext hi)
  exact tag_ext ((typeAt_iso f _).trans (congrArg H.typeAt (f.incidence e b))) (f.number e b)

omit [CommSemiring K] in
/-- Transport preserves both local and edge tests, including their endpoint order. -/
theorem Spec.valid_iso {s h : ℕ} (S : Spec K s h) (f : M.Iso H) (d : V → Bits h)
    (d' : W → Bits h) (hd : ∀ v, d' (f.vertex v) = d v) :
    S.Valid (view M) d ↔ S.Valid (view H) d' := by
  have ends (e : E) (b : Bool) :
      (view M).endpoint d e b = (view H).endpoint d' (f.edge e) b :=
    Prod.ext ((hd _).symm.trans (congrArg d' (f.incidence e b))) (tag_iso f _ _)
  constructor
  · rintro ⟨hv,he⟩
    constructor
    · intro v
      obtain ⟨v,rfl⟩ := f.vertex.surjective v
      change S.vertexOK (H.typeAt _) _
      rw [hd, ← typeAt_iso f]
      exact hv v
    · intro e
      obtain ⟨e,rfl⟩ := f.edge.surjective e
      rw [← ends, ← ends]
      exact he e
  · rintro ⟨hv,he⟩
    refine ⟨fun v => ?_, fun e => ?_⟩
    · change S.vertexOK (M.typeAt v) (d v)
      rw [← hd, typeAt_iso f]
      exact hv _
    · rw [ends, ends]
      exact he _

/-- Relabeling the decorations also preserves the underlying tensor contraction. -/
theorem Spec.decoratedContraction_iso {s h : ℕ} (S : Spec K s h) (f : M.Iso H)
    (d : V → Bits h) (d' : W → Bits h) (hd : ∀ v, d' (f.vertex v) = d v) :
    S.decoratedContraction (view M) d = S.decoratedContraction (view H) d' := by
  unfold Spec.decoratedContraction PortGraph.contraction
  apply Fintype.sum_equiv (f.edge.arrowCongr (Equiv.refl (Bits s)))
  intro a
  apply Fintype.prod_equiv f.vertex
  intro v
  dsimp only
  rw [hd]
  exact localize_iso f (fun θ => S.tensor θ (d v)) a v

/-- Evaluate one representative of an isomorphism class. -/
def classEval {N : ℕ} (C : MapClass N) (U : Tables K w) : K :=
  Quotient.liftOn C (fun G : MapRep N => eval G.map U)
    (fun _ _ ⟨f⟩ => eval_iso f U)

@[simp] theorem classEval_mk {N : ℕ} (G : MapRep N) (U : Tables K w) :
    classEval (Quotient.mk (MapRep.isoSetoid N) G) U = eval G.map U := rfl

end Maps

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_DecoratedMaps_DecoratedMapClass
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decorations on isomorphism classes of rooted maps

A presentation can carry a decoration of its vertices, or a choice of one
list index per certified patch. Transport along numbered rooted isomorphisms
makes either kind of choice into a family over maps. Rigidity identifies
isomorphism classes of decorated presentations with actual choices on one
representative of each underlying class.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace DecoratedMaps

open PortGraph
open scoped Classical BigOperators

universe u v

/-- Decorations and their transport under a change of names of the map. -/
structure Family (N : ℕ) where
  Label : MapRep N → Type u
  move : {A B : MapRep N} → A.map.Iso B.map → Label A ≃ Label B
  move_refl : ∀ (A) (a : Label A), move (.refl A.map) a = a
  move_trans : ∀ {A B C : MapRep N} (f : A.map.Iso B.map) (g : B.map.Iso C.map) (a : Label A),
    move (f.trans g) a = move g (move f a)

namespace Family

variable {N : ℕ} (L : Family.{u} N)

/-- A fully decorated named map. -/
abbrev Rep := (A : MapRep N) × L.Label A

/-- A decoration on the chosen representative of a bare map class. -/
abbrev Choices := (c : MapClass N) × L.Label c.out

/-- A map isomorphism also has to carry the decoration to the other one. -/
def IsIso (a b : L.Rep) : Prop := ∃ f : a.1.map.Iso b.1.map, L.move f a.2 = b.2

protected theorem IsIso.refl (a : L.Rep) : L.IsIso a a :=
  ⟨.refl a.1.map, L.move_refl a.1 a.2⟩

protected theorem IsIso.symm {a b : L.Rep} : L.IsIso a b → L.IsIso b a := by
  rintro ⟨f, he⟩
  refine ⟨f.symm, ?_⟩
  rw [← he, ← L.move_trans, Subsingleton.elim (f.trans f.symm) (.refl _)]
  exact L.move_refl _ _

protected theorem IsIso.trans {a b c : L.Rep} : L.IsIso a b → L.IsIso b c → L.IsIso a c := by
  rintro ⟨f,hf⟩ ⟨g,hg⟩
  exact ⟨f.trans g, (L.move_trans f g _).trans ((congrArg _ hf).trans hg)⟩

def isoSetoid : Setoid L.Rep where
  r := L.IsIso
  iseqv := ⟨IsIso.refl L, IsIso.symm L, IsIso.trans L⟩

abbrev Class := Quotient L.isoSetoid

def classOf (a : L.Rep) : L.Class := Quotient.mk L.isoSetoid a

def forget : L.Class → MapClass N := Quotient.lift
  (fun a : L.Rep => Quotient.mk (MapRep.isoSetoid N) a.1)
  (fun _ _ ⟨f,_⟩ => Quotient.sound ⟨f⟩)

def ofChoices (x : L.Choices) : L.Class := L.classOf ⟨x.1.out,x.2⟩

theorem ofChoices_injective : Function.Injective L.ofChoices := by
  rintro ⟨c,a⟩ ⟨d,b⟩ he
  have hc : c = d := by
    have := congrArg L.forget he
    change Quotient.mk (MapRep.isoSetoid N) c.out = Quotient.mk _ d.out at this
    simpa only [Quotient.out_eq] using this
  subst d
  obtain ⟨f,hf⟩ := (Quotient.exact he : L.IsIso ⟨c.out,a⟩ ⟨c.out,b⟩)
  have ef : f = .refl _ := Subsingleton.elim _ _
  rw [ef, L.move_refl] at hf
  exact congrArg (Sigma.mk c) hf

theorem ofChoices_surjective : Function.Surjective L.ofChoices := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    let c := Quotient.mk (MapRep.isoSetoid N) x.1
    obtain ⟨f⟩ := (MapClass.eq_iff_iso c.out x.1).mp c.out_eq
    refine ⟨⟨c,L.move f.symm x.2⟩, Quotient.sound ⟨f,?_⟩⟩
    rw [← L.move_trans, Subsingleton.elim (f.symm.trans f) (.refl _)]
    exact L.move_refl _ _

/-- Rigidity leaves one separate summand for every possible decoration of the
chosen representative. Different list indices are distinct choices. -/
def choicesEquivClass : L.Choices ≃ L.Class :=
  Equiv.ofBijective L.ofChoices ⟨L.ofChoices_injective,L.ofChoices_surjective⟩

@[simp] theorem choicesEquivClass_apply (x : L.Choices) :
    L.choicesEquivClass x = L.classOf ⟨x.1.out,x.2⟩ := rfl

instance instFintypeClassOfLabel [∀ A, Fintype (L.Label A)] : Fintype L.Class :=
  Fintype.ofEquiv _ L.choicesEquivClass

variable {N' : ℕ} (T : Family.{v} N')

/-- Inverse constructions on named presentations descend as soon as they
respect isomorphisms and their two composites have the required
decoration-preserving isomorphisms. -/
def equivOfIsoForwardInverse (forward : L.Rep → T.Rep) (reverse : T.Rep → L.Rep)
    (hf : ∀ a b, L.IsIso a b → T.IsIso (forward a) (forward b))
    (hr : ∀ a b, T.IsIso a b → L.IsIso (reverse a) (reverse b))
    (left : ∀ a, L.IsIso (reverse (forward a)) a)
    (right : ∀ b, T.IsIso (forward (reverse b)) b) :
    L.Class ≃ T.Class where
  toFun := Quotient.map forward hf
  invFun := Quotient.map reverse hr
  left_inv x := Quotient.inductionOn x (fun a => Quotient.sound (left a))
  right_inv y := Quotient.inductionOn y (fun b => Quotient.sound (right b))

end Family

open UniformDecorations

variable {K : Type*} {s h : ℕ}

/-- The concrete family of vertex decorations that pass the local tests.
The vertex numbering is transported along the map isomorphism. -/
def validFamily (S : Spec K s h) (N : ℕ) : Family N where
  Label A := {d : Fin A.vertexCount.val → Bits h // S.Valid (view A.map) d}
  move {A B} f :=
    { toFun d := ⟨d.val ∘ f.vertex.symm, (S.valid_iso f d.val _ (by simp)).mp d.property⟩
      invFun d := ⟨d.val ∘ f.vertex, (S.valid_iso f _ d.val (fun _ => rfl)).mpr d.property⟩
      left_inv := fun d => Subtype.ext (by funext v; simp)
      right_inv := fun d => Subtype.ext (by funext v; simp) }
  move_refl _ _ := rfl
  move_trans _ _ _ := rfl

instance instFintypeLabelValidFamily (S : Spec K s h) (N : ℕ) (A : MapRep N) :
    Fintype ((validFamily S N).Label A) :=
  inferInstanceAs (Fintype {d : Fin A.vertexCount.val → Bits h // S.Valid (view A.map) d})

variable [CommSemiring K] (S : Spec K s h)

/-- The scalar attached to a decorated isomorphism class. -/
def weight {N : ℕ} : (validFamily S N).Class → K :=
  Quotient.lift (fun x : (validFamily S N).Rep =>
    S.decoratedContraction (view x.1.map) x.2.val) (by
      rintro a b ⟨f,hf⟩
      apply S.decoratedContraction_iso f
      intro v
      have := congrFun (congrArg Subtype.val hf) (f.vertex v)
      change (a.2.val ∘ f.vertex.symm) (f.vertex v) = b.2.val (f.vertex v) at this
      simpa using this.symm)

end DecoratedMaps

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPin_GridPinGeometry
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_missing _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.portStep_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rooted rectangular grid with numbered ports

Horizontal edges point to the right, and vertical edges point down. At a
crossing the ports appear in left, top, right, bottom order. Each end of
a line has a single port.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace GridPin

open PortGraph

abbrev Vertex (m n : ℕ) := (Fin m × Bool) ⊕ ((Fin n × Bool) ⊕ (Fin m × Fin n))
abbrev Edge (m n : ℕ) := (Fin m × Fin (n+1)) ⊕ (Fin n × Fin (m+1))

variable {m n : ℕ}

abbrev rowEnd (i : Fin m) (b : Bool) : Vertex m n := Sum.inl (i,b)
abbrev colEnd (j : Fin n) (b : Bool) : Vertex m n := Sum.inr (Sum.inl (j,b))
abbrev cell (i : Fin m) (j : Fin n) : Vertex m n := Sum.inr (Sum.inr (i,j))
abbrev hor (i : Fin m) (k : Fin (n+1)) : Edge m n := Sum.inl (i,k)
abbrev ver (j : Fin n) (k : Fin (m+1)) : Edge m n := Sum.inr (j,k)

def graph (m n : ℕ) : PortGraph (Vertex m n) (Edge m n) where
  tail := Sum.elim (fun (i,k) => Fin.cases (rowEnd i false) (cell i) k)
    (fun (j,k) => Fin.cases (colEnd j false) (fun i => cell i j) k)
  head := Sum.elim (fun (i,k) => Fin.lastCases (rowEnd i true) (cell i) k)
    (fun (j,k) => Fin.lastCases (colEnd j true) (fun i => cell i j) k)

abbrev arity : Vertex m n → ℕ
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr _) => 4

def dart : (v : Vertex m n) → Fin (arity v) → Edge m n × Bool
  | .inl (i,false), _ => (hor i 0,false)
  | .inl (i,true), _ => (hor i (Fin.last n),true)
  | .inr (.inl (j,false)), _ => (ver j 0,false)
  | .inr (.inl (j,true)), _ => (ver j (Fin.last m),true)
  | .inr (.inr (i,j)), r => ![(hor i j.castSucc,true), (ver j i.castSucc,true),
                                (hor i j.succ,false), (ver j i.succ,false)] r

theorem dart_incident (v : Vertex m n) (r : Fin (arity v)) :
    (graph m n).vertex (dart v r).1 (dart v r).2 = v := by
  rcases v with ⟨i, _|_⟩ | (⟨j, _|_⟩ | ⟨i,j⟩)
  all_goals first | rfl | (change Fin 4 at r; fin_cases r <;> simp [dart, PortGraph.vertex, graph]) |
    simp [dart, PortGraph.vertex, graph]

theorem dart_injective (v : Vertex m n) : Function.Injective (dart v) := by
  rcases v with ⟨i,b⟩ | (⟨j,b⟩ | ⟨i,j⟩)
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ => Subsingleton.elim _ _
  · change Function.Injective (fun r : Fin 4 => dart (cell i j) r)
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [dart]

theorem dart_surjective (p : Edge m n × Bool) :
    ∃ r, dart ((graph m n).vertex p.1 p.2) r = p := by
  rcases p with ⟨⟨i,k⟩ | ⟨j,k⟩, _|_⟩
  · induction k using Fin.cases with
    | zero => exact ⟨(0 : Fin 1),rfl⟩
    | succ k => exact ⟨(2 : Fin 4),rfl⟩
  · change ∃ r, dart (Fin.lastCases (rowEnd i true) (cell i) k) r = _
    induction k using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact ⟨(0 : Fin 1), rfl⟩
    | cast k => rw [Fin.lastCases_castSucc]; exact ⟨(0 : Fin 4),rfl⟩
  · induction k using Fin.cases with
    | zero => exact ⟨(0 : Fin 1),rfl⟩
    | succ k => exact ⟨(3 : Fin 4),rfl⟩
  · change ∃ r, dart (Fin.lastCases (colEnd j true) (fun i => cell i j) k) r = _
    induction k using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact ⟨(0 : Fin 1), rfl⟩
    | cast k => rw [Fin.lastCases_castSucc]; exact ⟨(1 : Fin 4),rfl⟩

/-- The four crossing ports are explicitly numbered. Unary vertices have number zero. -/
noncomputable def ports (v : Vertex m n) : Fin (arity v) ≃ (graph m n).Port v :=
  Equiv.ofBijective (fun r => ⟨dart v r, dart_incident v r⟩)
    ⟨fun _ _ h => dart_injective v (congrArg Subtype.val h), by
      rintro ⟨p,rfl⟩
      obtain ⟨r,hr⟩ := dart_surjective p
      exact ⟨r, Subtype.ext hr⟩⟩

theorem port_card (v : Vertex m n) : Fintype.card ((graph m n).Port v) = arity v := by
  simpa using Fintype.card_congr (ports v).symm

noncomputable def numbering (m n : ℕ) : (graph m n).Numbering :=
  fun v => (ports v).symm.trans (finCongr (port_card v).symm)

theorem degree_bound (v : Vertex m n) : Fintype.card ((graph m n).Port v) ≤ 4 := by
  rw [port_card]
  rcases v with _ | (_ | _) <;> simp [arity]

@[simp] theorem hor_tail_zero (i : Fin m) :
    (graph m n).tail (hor i 0) = rowEnd i false := rfl
@[simp] theorem hor_tail_succ (i : Fin m) (j : Fin n) :
    (graph m n).tail (hor i j.succ) = cell i j := rfl
@[simp] theorem hor_head_last (i : Fin m) :
    (graph m n).head (hor i (Fin.last n)) = rowEnd i true := by
  simp [graph, hor, Fin.lastCases_last]
@[simp] theorem hor_head_cast (i : Fin m) (j : Fin n) :
    (graph m n).head (hor i j.castSucc) = cell i j := by
  simp [graph, hor, Fin.lastCases_castSucc]
@[simp] theorem ver_tail_zero (j : Fin n) :
    (graph m n).tail (ver j 0) = colEnd j false := rfl
@[simp] theorem ver_tail_succ (j : Fin n) (i : Fin m) :
    (graph m n).tail (ver j i.succ) = cell i j := rfl
@[simp] theorem ver_head_last (j : Fin n) :
    (graph m n).head (ver j (Fin.last m)) = colEnd j true := by
  simp [graph, ver, Fin.lastCases_last]
@[simp] theorem ver_head_cast (j : Fin n) (i : Fin m) :
    (graph m n).head (ver j i.castSucc) = cell i j := by
  simp [graph, ver, Fin.lastCases_castSucc]

theorem forward (e : Edge m n) :
    (graph m n).Adj ((graph m n).tail e) ((graph m n).head e) :=
  ⟨e, false, rfl, rfl⟩

theorem backward (e : Edge m n) :
    (graph m n).Adj ((graph m n).head e) ((graph m n).tail e) :=
  ⟨e, true, rfl, rfl⟩

/-- Every grid vertex is reachable from the first crossing when both classes are nonempty. -/
theorem connected (m n : ℕ) : (graph (m+1) (n+1)).ConnectedFrom (cell 0 0) := by
  let G := graph (m+1) (n+1)
  have vert (j : Fin (n+1)) (i : Fin m) : G.Adj (cell i.castSucc j) (cell i.succ j) := by
    have h := forward (ver j i.castSucc.succ)
    rw [ver_tail_succ, Fin.succ_castSucc, ver_head_cast] at h
    exact h
  have horiz (i : Fin (m+1)) (j : Fin n) : G.Adj (cell i j.castSucc) (cell i j.succ) := by
    have h := forward (hor i j.castSucc.succ)
    rw [hor_tail_succ, Fin.succ_castSucc, hor_head_cast] at h
    exact h
  have cross (i : Fin (m+1)) (j : Fin (n+1)) : Relation.ReflTransGen G.Adj (cell 0 0) (cell i j) := by
    have col0 (i : Fin (m+1)) : Relation.ReflTransGen G.Adj (cell 0 0) (cell i 0) :=
      Fin.inductionOn i .refl fun t ih => ih.tail (vert 0 t)
    exact Fin.inductionOn j (col0 i) fun t ih => ih.tail (horiz i t)
  rintro (⟨i,_|_⟩ | (⟨j,_|_⟩ | ⟨i,j⟩))
  · apply (cross i 0).tail
    have h := backward (hor i (0 : Fin (n+1)).castSucc)
    rw [hor_head_cast, Fin.castSucc_zero, hor_tail_zero] at h
    exact h
  · apply (cross i (Fin.last n)).tail
    have h := forward (hor i (Fin.last n).succ)
    rw [hor_tail_succ, Fin.succ_last, hor_head_last] at h
    exact h
  · apply (cross 0 j).tail
    have h := backward (ver j (0 : Fin (m+1)).castSucc)
    rw [ver_head_cast, Fin.castSucc_zero, ver_tail_zero] at h
    exact h
  · apply (cross (Fin.last m) j).tail
    have h := forward (ver j (Fin.last m).succ)
    rw [ver_tail_succ, Fin.succ_last, ver_head_last] at h
    exact h
  · exact cross i j

end GridPin

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPin_GridPinFaces
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel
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

def rooted (m n : ℕ) : RootedMap (Vertex (m+1) (n+1)) (Edge (m+1) (n+1)) :=
  ⟨graph _ _, cell 0 0, numbering _ _, degree_bound, connected _ _⟩

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetGrid_IndependentSetGrid
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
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

/-- One occupation bit for each of the two vertex classes. -/
abbrev Bits (m n : ℕ) := (Fin m → Bool) × (Fin n → Bool)

/-- Horizontal and vertical segment labels. Each line has one more segment than crossings. -/
abbrev Wires (m n : ℕ) :=
  (Fin m → Fin (n + 1) → Bool) × (Fin n → Fin (m + 1) → Bool)

/-- The selected vertices contain no edge. -/
def Independent (E : Fin m → Fin n → Prop) (b : Bits m n) : Prop :=
  ∀ i j, E i j → b.1 i = true → b.2 j ≠ true

/-- The local table in left, top, right, bottom order. -/
def crossing (edge : Prop) (l t r b : Bool) : R :=
  if l = r ∧ t = b ∧ (edge → l = true → t ≠ true) then 1 else 0

/-- Contraction with arbitrary unary tables at both ends of every line. -/
def contraction (E : Fin m → Fin n → Prop)
    (left right : Fin m → Bool → R) (top bottom : Fin n → Bool → R) : R :=
  ∑ w : Wires m n,
    ((∏ i, left i (w.1 i 0) * right i (w.1 i (Fin.last n))) *
      ∏ j, top j (w.2 j 0) * bottom j (w.2 j (Fin.last m))) *
    ∏ p : Fin m × Fin n, crossing (E p.1 p.2)
      (w.1 p.1 p.2.castSucc) (w.2 p.2 p.1.castSucc) (w.1 p.1 p.2.succ) (w.2 p.2 p.1.succ)

/-- The independent-set generating sum with a unary weight at each vertex. -/
def generatingSum (E : Fin m → Fin n → Prop)
    (row : Fin m → Bool → R) (col : Fin n → Bool → R) : R :=
  ∑ b : Bits m n, if Independent E b then
    (∏ i, row i (b.1 i)) * ∏ j, col j (b.2 j) else 0

/-- The homogeneous bipartite independent-set polynomial has two variable weights
per graph vertex. -/
def polynomial (E : Fin m → Fin n → Prop) : MvPolynomial ((Fin m ⊕ Fin n) × Bool) R :=
  generatingSum E (fun i b => MvPolynomial.X (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b))

end IndependentSetGrid

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPin_GridPinTables
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local entries of the independent-set grid -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace GridPin

open scoped BigOperators

variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- The horizontal and vertical wire labels, reindexed by oriented edges. -/
def assignments : IndependentSetGrid.Wires m n ≃ (Edge m n → Bool) where
  toFun w := Sum.elim (Function.uncurry w.1) (Function.uncurry w.2)
  invFun a := (fun i k => a (hor i k), fun j k => a (ver j k))
  left_inv _ := rfl
  right_inv a := funext fun e => by rcases e with ⟨i,k⟩ | ⟨j,k⟩ <;> rfl

/-- Variable tables at the entrances, all-one exits, and crossover
tables testing graph edges at the intersections. -/
def entry (E : Fin m → Fin n → Prop) (left : Fin m → Bool → R) (top : Fin n → Bool → R) :
    (v : Vertex m n) → (Fin (arity v) → Bool) → R
  | .inl (i,false), x => left i (x 0)
  | .inl (_,true), _ => 1
  | .inr (.inl (j,false)), x => top j (x 0)
  | .inr (.inl (_,true)), _ => 1
  | .inr (.inr (i,j)), x => IndependentSetGrid.crossing (E i j) (x 0) (x 1) (x 2) (x 3)

def table (E : Fin m → Fin n → Prop) (left : Fin m → Bool → R) (top : Fin n → Bool → R)
    (v : Vertex m n) (a : (graph m n).Port v → Bool) : R :=
  entry E left top v (fun r => a (ports v r))

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPin_GridPinCost
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One-bit variable tables and the polynomial cost of initial pinning -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace GridPin

open UniformDecorations PortGraph PlanarPatch

variable {m n : ℕ} {K : Type*} [Field K]

abbrev Vars (m n : ℕ) := (Fin m ⊕ Fin n) × Bool

/-- Read a one-bit word as an occupation bit. Only the two entrance tables
depend on the independent-set variables. -/
def bitTable (E : Fin m → Fin n → Prop) (v : Vertex m n)
    (x : (graph m n).Port v → Bits 1) : MvPolynomial (Vars m n) K :=
  table E (fun i b => MvPolynomial.X (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b)) v (fun p => finTwoEquiv (x p))

/-- One absolute constant bounds both the input width and the logarithm of
the number of gates needed to construct every entry. -/
def pinConstant : ℕ := Nat.clog 2 (Fintype.card MapType) + 8*tagWidth + 20

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPin_GridPinUniformCover
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recognizing a numbered rooted map from local names

The vertex type checks the root mark and the number of incident ports. A wire
checks that its named endpoints and both port numbers describe a target wire.
These tests recover the unique rooted map isomorphism, including at loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace GridPin

open PortGraph
variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

theorem portNumber_at (M : RootedMap V E) (v : V) (p : M.graph.Port v) :
    M.portNumber p.val.1 p.val.2 = (M.num v p).val := by
  rcases p with ⟨⟨e,b⟩,rfl⟩
  rfl

/-- Maps of vertex and edge names that match the local checks give a covering. -/
def coveringOfLocal (f : V → W) (g : E → D)
    (typeAt : ∀ v, M.typeAt v = H.typeAt (f v))
    (inc : ∀ e b, f (M.graph.vertex e b) = H.graph.vertex (g e) b)
    (num : ∀ e b, M.portNumber e b = H.portNumber (g e) b) :
    Covering M.graph H.graph where
  vertexName := f
  edgeName := g
  incidence := inc
  lift d b v hv := by
    let L (p : M.graph.Port v) : H.graph.Port (f v) :=
      ⟨(g p.val.1,p.val.2), (inc _ _).symm.trans (congrArg f p.property)⟩
    have hL (p : M.graph.Port v) : (M.num v p).val = (H.num (f v) (L p)).val :=
      (portNumber_at M v p).symm.trans ((num _ _).trans (portNumber_at H _ (L p)))
    have inj : Function.Injective L := fun p q h =>
      (M.num v).injective (Fin.ext ((hL p).trans ((congrArg (fun z => (H.num _ z).val) h).trans (hL q).symm)))
    have card : Fintype.card (M.graph.Port v) = Fintype.card (H.graph.Port (f v)) :=
      congrArg (fun θ : MapType => θ.degree.val) (typeAt v)
    have surj := ((Fintype.bijective_iff_injective_and_card L).mpr ⟨inj,card⟩).surjective
    obtain ⟨p,hp⟩ := surj ⟨(d,b),hv.symm⟩
    have hb : p.val.2 = b := congrArg (fun z : H.graph.Port (f v) => z.val.2) hp
    have he : g p.val.1 = d := congrArg (fun z : H.graph.Port (f v) => z.val.1) hp
    subst b
    refine ⟨p.val.1, ⟨p.property, he⟩, ?_⟩
    rintro e ⟨hv',he'⟩
    let q : M.graph.Port v := ⟨(e,p.val.2),hv'⟩
    have hq : L q = L p := Subtype.ext (Prod.ext (he'.trans he.symm) rfl)
    exact congrArg (fun z : M.graph.Port v => z.val.1) (inj hq)

/-- A successful local naming gives a map isomorphism with the given names. -/
def isoOfLocal (f : V → W) (g : E → D)
    (types : ∀ v, M.typeAt v = H.typeAt (f v))
    (inc : ∀ e b, f (M.graph.vertex e b) = H.graph.vertex (g e) b)
    (num : ∀ e b, M.portNumber e b = H.portNumber (g e) b) :
    M.Iso H := by
  let C := coveringOfLocal f g types inc num
  have root (v : V) : v = M.root ↔ f v = H.root := by
    have h := congrArg MapType.root (types v)
    simpa [RootedMap.typeAt] using h
  exact RootedMap.Iso.ofCovering C ((root _).mp rfl)
    ⟨M.root,(root _).mp rfl,fun v hv => (root v).mpr hv⟩ num

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_GridPin_GridPinUniform
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.instFintypeLabelValidFamily
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pinning a finite map inside the universal spherical-map polynomial

A vertex guesses its name in a prescribed rooted map and checks its own type.
Each wire compares both endpoint names and both port numbers with a target wire.
The only surviving map class is the prescribed isomorphism class, with a unique
decoration. Its weight is exactly the contraction of the given named tables.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace GridPin

open UniformDecorations PortGraph

variable {V E W D K : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {s : ℕ}

/-- A target vertex name fits in the ceiling logarithm of the number of vertices. -/
def name (W : Type*) [Fintype W] : W ↪ Bits (Nat.clog 2 (Fintype.card W)) :=
  (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

def readName (H : RootedMap W D) (d : Bits (Nat.clog 2 (Fintype.card W))) : W :=
  letI : Nonempty W := ⟨H.root⟩
  Function.invFun (name W) d

@[simp] theorem readName_name (H : RootedMap W D) (v : W) :
    readName H (name W v) = v := by
  let : Nonempty W := ⟨H.root⟩
  exact Function.leftInverse_invFun (name W).injective v

variable (H : RootedMap W D)
  (T : (v : W) → (H.graph.Port v → Bits s) → K)

/-- The local name tests and the table indexed by the decoded vertex. -/
def pinSpec [Zero K] : Spec K s (Nat.clog 2 (Fintype.card W)) where
  vertexOK θ d := name W (readName H d) = d ∧ θ = H.typeAt (readName H d)
  edgeOK a b := ∃ e : D,
    readName H a.1 = H.graph.vertex e false ∧ a.2.2.val = H.portNumber e false ∧
    readName H b.1 = H.graph.vertex e true ∧ b.2.2.val = H.portNumber e true
  tensor θ d x :=
    let v := readName H d
    if h : (H.typeAt v).degree.val = θ.degree.val then
      T v (fun p => x ((H.num v p).cast h))
    else 0

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetCubic_IndependentSetSignedPath
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The signed length-three paths in the cubic independent-set reduction

Summing the two internal occupation bits on a path forces equal endpoint
occupations. The negative sign for vacant endpoints occurs an even number
of times in each vertex chain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic
open scoped BigOperators Classical

abbrev Copies {V : Type*} (d : V → ℕ) := (v : V) × Fin (2 * d v + 1)
abbrev Links {V : Type*} (d : V → ℕ) := (v : V) × Fin (2 * d v)

variable {V R : Type*} {d : V → ℕ}

def prev (j : Links d) : Copies d := ⟨j.1, j.2.castSucc⟩
def nextCopy (j : Links d) : Copies d := ⟨j.1, j.2.succ⟩

def pathCompatible (a l r b : Bool) : Prop :=
  (a = true → l ≠ true) ∧ (l = true → r ≠ true) ∧ (r = true → b ≠ true)

variable [CommRing R]

def signWeight (b : Bool) : R := if b then -1 else 1

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetCubic_IndependentSetCubicPorts
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ports for the cubic independent-set reduction

Enumerating the incident ends at each vertex assigns every end to a different
copy in that vertex's chain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetCubic

open scoped Classical BigOperators

variable {V E : Type*} {d : V → ℕ}

def flagVertex (l r : E → V) : E ⊕ E → V := Sum.elim l r

variable [Fintype E]

def incidenceDegree (l r : E → V) (v : V) : ℕ :=
  Fintype.card {p : E ⊕ E // flagVertex l r p = v}

/-- Number the ends at each vertex, then embed their numbers into its copy chain. -/
def port (l r : E → V) : E ⊕ E ↪ Copies (incidenceDegree l r) :=
  (Equiv.sigmaFiberEquiv (flagVertex l r)).symm.toEmbedding.trans <|
    Function.Embedding.sigmaMap (Function.Embedding.refl V) fun v =>
      (Fintype.equivFin {p : E ⊕ E // flagVertex l r p = v}).toEmbedding.trans
        (Fin.castLEEmb (show incidenceDegree l r v ≤ 2 * incidenceDegree l r v + 1 by omega))

@[simp] theorem port_fst (l r : E → V) (p : E ⊕ E) :
    (port l r p).1 = flagVertex l r p := rfl

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetCubic_IndependentSetCubicShape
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

abbrev Vertex := Copies (incidenceDegree l r) ⊕ (Links (incidenceDegree l r) ⊕ Links (incidenceDegree l r))
abbrev Edge := E ⊕ (Links (incidenceDegree l r) ⊕ (Links (incidenceDegree l r) ⊕ Links (incidenceDegree l r)))

/-- Keep the original edges at distinct ports and insert three edges on each link. -/
def left : Edge l r → Vertex l r :=
  Sum.elim (fun e => .inl (port l r (.inl e))) <|
    Sum.elim (fun j => .inl (prev j)) (Sum.elim (fun j => .inr (.inl j)) (fun j => .inr (.inr j)))

def right : Edge l r → Vertex l r :=
  Sum.elim (fun e => .inl (port l r (.inr e))) <|
    Sum.elim (fun j => .inr (.inl j)) (Sum.elim (fun j => .inr (.inr j)) (fun j => .inl (nextCopy j)))

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetGraph_IndependentSetPolynomial
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent-set polynomials and their projections

The two endpoint maps give one orientation of every edge. The occupation
condition depends only on the unordered pair of endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetGraph

open scoped Classical BigOperators
variable {V E σ τ R : Type*} [CommSemiring R]

def independent (left right : E → V) (b : V → Bool) : Prop :=
  ∀ e, b (left e) = true → b (right e) ≠ true

def weightedSum [Fintype V] (left right : E → V) (w : V → Bool → R) : R :=
  ∑ b : V → Bool, if independent left right b then ∏ v, w v (b v) else 0

def polynomial (R : Type*) [CommSemiring R] [Fintype V] (left right : E → V) :
    MvPolynomial (V × Bool) R :=
  weightedSum left right (fun v b => MvPolynomial.X (v,b))

abbrev ProjectionAtom (R σ : Type*) := σ ⊕ R

def atomPolynomial (a : ProjectionAtom R σ) : MvPolynomial σ R :=
  a.elim MvPolynomial.X MvPolynomial.C

def project (p : σ → ProjectionAtom R τ) (f : MvPolynomial σ R) : MvPolynomial τ R :=
  MvPolynomial.aeval (fun i => atomPolynomial (p i)) f

@[simp] theorem project_X (p : σ → ProjectionAtom R τ) (i : σ) :
    project p (MvPolynomial.X i) = atomPolynomial (p i) := by simp [project]

@[simp] theorem project_C (p : σ → ProjectionAtom R τ) (c : R) :
    project p (MvPolynomial.C c) = MvPolynomial.C c := by simp [project]

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetCubic_IndependentSetCubic
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The cubic projection for homogeneous independent-set polynomials

The first copy retains the variable pair of the original vertex, the other
copies have unit weight, and each of the two internal vertices of a link
receives the signed pair `(1,-1)`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic

open scoped Classical BigOperators
open IndependentSetGraph (independent weightedSum)
variable {V E R : Type*} [Fintype V] [Fintype E] [CommRing R] (l r : E → V)

/-- The original unary table appears on the zeroth copy in each chain. -/
def weights (w : V → Bool → R) : Vertex l r → Bool → R
  | .inl ⟨v, i⟩, b => if i = 0 then w v b else 1
  | .inr _, b => signWeight b

/-- The substitution of variable pairs and constants is an integral p-projection. -/
def projection : Vertex l r × Bool → IndependentSetGraph.ProjectionAtom R (V × Bool)
  | (.inl ⟨v, i⟩, b) => if i = 0 then .inl (v,b) else .inr 1
  | (.inr _, b) => .inr (signWeight b)

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetGraph_TourMarkerCancellation
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Forcing an occupied option at each position by signed markers -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

variable {O T E R : Type*} [Fintype O] [Fintype T] [CommRing R]

abbrev markedLeft (left : E → O) : E ⊕ O → O ⊕ T :=
  Sum.elim (Sum.inl ∘ left) Sum.inl

abbrev markedRight (right : E → O) (pos : O → T) : E ⊕ O → O ⊕ T :=
  Sum.elim (Sum.inl ∘ right) (Sum.inr ∘ pos)

def markedWeight (w : O → R) : O ⊕ T → Bool → R :=
  Sum.elim (fun o b => if b then w o else 1) (fun _ b => if b then -1 else 1)

/-- Occupied options carry the prescribed projection atoms, and a selected
marker has weight minus one. -/
def markedProjection {σ : Type*} (w : O → ProjectionAtom R σ) :
    (O ⊕ T) × Bool → ProjectionAtom R σ
  | (.inl o, true) => w o
  | (.inr _, true) => .inr (-1)
  | (_, false) => .inr 1


end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetGraph_ChoiceTable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-size local choices for a weighted verifier

A compatible selector takes one option in each block. Its product contains
the public input variables and the signed scalar readout of the verifier.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph
open scoped BigOperators Classical
open Filter

structure ChoiceTable (R σ : Type*) where
  Block : Type
  Option : Block → Type
  [blockFintype : Fintype Block]
  [optionFintype : ∀ i, Fintype (Option i)]
  conflict : Sigma Option → Sigma Option → Prop
  w : Sigma Option → ProjectionAtom R σ

attribute [instance] ChoiceTable.blockFintype ChoiceTable.optionFintype

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetGraph_IndependentSetIncidence
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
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

/-- Bipartite incidence after subdividing every edge once. -/
def incidence (l r : Fin n → Fin m) (i : Fin m) (e : Fin n) : Prop := l e = i ∨ r e = i


variable {V E : Type*} [Fintype V] [Fintype E]

def endpoint (l : E → V) (j : Fin (Fintype.card E)) : Fin (Fintype.card V) :=
  Fintype.equivFin V (l ((Fintype.equivFin E).symm j))

/-- Incidence graph numbered on finite ordinals. -/
def numberedIncidence (l r : E → V) := incidence (endpoint l) (endpoint r)

/-- The old vertex bit is complemented. The subdividing vertices have weights (1,-1). -/
def numberedProjection :
    ((Fin (Fintype.card V) ⊕ Fin (Fintype.card E)) × Bool) → ProjectionAtom R (V × Bool)
  | (.inl i, b) => .inl ((Fintype.equivFin V).symm i, !b)
  | (.inr _, b) => .inr (if b then -1 else 1)

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetPadding
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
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

namespace IndependentSetGraph

/-- Successive variable-or-constant substitutions form one projection over the same semiring. -/
theorem project_comp {R σ τ υ : Type*} [CommSemiring R]
    (p : σ → ProjectionAtom R τ) (q : τ → ProjectionAtom R υ) (f : MvPolynomial σ R) :
    project q (project p f) = project (fun x => (p x).elim q Sum.inr) f := by
  unfold project
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  ext x
  cases h : p x <;> simp [atomPolynomial, h]

end IndependentSetGraph

namespace IndependentSetGrid

open IndependentSetGraph
open scoped Classical BigOperators

variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- Place all old rows first and add isolated rows at the end. -/
def padded (E : Fin m → Fin n → Prop) (t : ℕ) : Fin (m+t) → Fin n → Prop :=
  Fin.append E (fun _ _ => False)

/-- Force each isolated padding vertex to be unoccupied. -/
def paddingProjection (m n t : ℕ) : ((Fin (m+t) ⊕ Fin n) × Bool) →
    ProjectionAtom R ((Fin m ⊕ Fin n) × Bool)
  | (.inl i, b) => Fin.append (fun j => Sum.inl (.inl j, b))
      (fun _ => Sum.inr (if b then 0 else 1)) i
  | (.inr j, b) => Sum.inl (.inr j, b)

end IndependentSetGrid
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetGraph_IndependentSetSubcubicProjection
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projection from a prescribed-size bipartite subcubic graph

First split the vertices, then subdivide each edge, and finally pad with isolated
row vertices. All three reductions specialize individual variables to variables
or constants.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph
open scoped Classical

/-- A bipartite graph on precisely `N` vertices and a projection from its
homogeneous independent-set polynomial to `f`. -/
structure GridProjection (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) (N : ℕ) where
  m : ℕ
  k : ℕ
  size_eq : m + k = N
  edge : Fin m → Fin k → Prop
  row_degree : ∀ i, Fintype.card {j // edge i j} ≤ 3
  col_degree : ∀ j, Fintype.card {i // edge i j} ≤ 3
  pin : ((Fin m ⊕ Fin k) × Bool) → ProjectionAtom R σ
  identity : project pin (IndependentSetGrid.polynomial edge) = f

/-- Compose the graph projection with a further variable-or-constant projection. -/
def GridProjection.project {R σ τ : Type*} [CommRing R] {f : MvPolynomial σ R} {N : ℕ}
    (G : GridProjection R σ f N) (q : σ → ProjectionAtom R τ) :
    GridProjection R τ (IndependentSetGraph.project q f) N where
  m := G.m
  k := G.k
  size_eq := G.size_eq
  edge := G.edge
  row_degree := G.row_degree
  col_degree := G.col_degree
  pin i := (G.pin i).elim q Sum.inr
  identity := by rw [← project_comp, G.identity]

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetGraph_TourOptions
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The option rows of the Hamiltonian tour graph

A row records a position, a tail, and a distinct head. At position zero only
tail zero is allowed. Lexicographically orienting conflicting triples
gives each forbidden pair a single edge.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev TourOption (m : ℕ) :=
  {v : Fin m × Fin m × Fin m // v.2.1 ≠ v.2.2 ∧ ((v.1 : ℕ) = 0 → (v.2.1 : ℕ) = 0)}

namespace TourOption

variable {m : ℕ}
abbrev pos (a : TourOption m) := a.val.1
abbrev src (a : TourOption m) := a.val.2.1
abbrev dst (a : TourOption m) := a.val.2.2

@[ext] theorem ext {a b : TourOption m} (hp : pos a = pos b) (hs : src a = src b)
    (hd : dst a = dst b) : a = b := Subtype.ext (Prod.ext hp (Prod.ext hs hd))

def conflict (a b : TourOption m) : Prop :=
  a ≠ b ∧ (pos a = pos b ∨ src a = src b ∨
    (finRotate m (pos a) = pos b ∧ dst a ≠ src b) ∨
    (finRotate m (pos b) = pos a ∧ dst b ≠ src a))

/-- The lexicographic index of a position, tail, and head. -/
def code (a : TourOption m) : Fin (m * (m * m)) :=
  finProdFinEquiv (pos a, finProdFinEquiv (src a, dst a))

abbrev Edge (m : ℕ) := {e : TourOption m × TourOption m //
  code e.1 < code e.2 ∧ conflict e.1 e.2}

abbrev left (e : Edge m) := e.val.1
abbrev right (e : Edge m) := e.val.2

end TourOption

variable {m : ℕ} [NeZero m]

/-- Rooted tours list their successive vertices, beginning at zero. -/
abbrev RootedTour (m : ℕ) [NeZero m] := {π : Equiv.Perm (Fin m) // π 0 = 0}

omit [NeZero m] in
theorem next_ne (hm : 2 ≤ m) (t : Fin m) : finRotate m t ≠ t :=
  Equiv.Perm.mem_support.mp ((support_finRotate_of_le hm).symm ▸ Finset.mem_univ t)

open TourOption

/-- The arc at a position in a rooted enumeration. -/
def tourArc (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) : TourOption m :=
  ⟨(t, π.val t, π.val (finRotate m t)), π.val.injective.ne (Ne.symm (next_ne hm t)),
    fun ht => by have ht' : t = 0 := Fin.ext ht; simp [ht', π.property]⟩

def tourBits (π : RootedTour m) (a : TourOption m) : Bool :=
  decide (src a = π.val (pos a) ∧ dst a = π.val (finRotate m (pos a)))

def coveringOptions (x : TourOption m → Bool) : Prop :=
  ∀ t, ∃ a, pos a = t ∧ x a = true

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetGraph_RootedHamiltonian
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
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

abbrev HamiltonianPerm (m : ℕ) := {p : Equiv.Perm (Fin m) // p.IsCycleOn Set.univ}

/-- The directed Hamiltonian-cycle polynomial in its successor-permutation convention. -/
def hamiltonianCyclePolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  ∑ p : HamiltonianPerm m, ∏ a : Fin m, MvPolynomial.X (a, p.val a)

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetGraph_IndependentSetTours
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The option-and-marker graph projects onto Hamiltonian cycle

This is the initial graph of the binary-witness construction. Its two
weights distinguish absence and presence. The signed marker cancellation
takes place integrally, before any field specialization.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev TourVertex (m : ℕ) := TourOption m ⊕ Fin m
abbrev TourEdge (m : ℕ) := TourOption.Edge m ⊕ TourOption m

def tourLeft (m : ℕ) : TourEdge m → TourVertex m := markedLeft TourOption.left

def tourRight (m : ℕ) : TourEdge m → TourVertex m := markedRight TourOption.right TourOption.pos

/-- Occupied options keep their edge variable. All other substitutions are
constants, with a minus sign on an occupied marker. -/
def tourProjection (R : Type*) [CommRing R] (m : ℕ) :
    TourVertex m × Bool → ProjectionAtom R (Fin m × Fin m) :=
  markedProjection (fun a => .inl (a.src, a.dst))

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_IndependentSetHardness
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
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

structure SubcubicGrid (N : ℕ) where
  m : ℕ
  k : ℕ
  order : m + k = N
  edge : Fin m → Fin k → Prop
  row_degree : ∀ i, Fintype.card {j // edge i j} ≤ 3
  col_degree : ∀ j, Fintype.card {i // edge i j} ≤ 3

/-- In each sufficiently large order the degree component of the graph polynomial
has the stated border-size lower bound. -/
def HardSubcubicGrids (F : Type*) [Field F] (δ : ℝ) : Prop :=
  ∃ G : (N : ℕ) → SubcubicGrid N, ∀ᶠ N : ℕ in atTop,
    DegreeBorderSizeAtLeast N ((2:ℝ)^((N:ℝ)^δ)) (IndependentSetGrid.polynomial (R := F) (G N).edge)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarCertSize_PlanarLabelFields
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap.instFinite
attribute [-simp] _root_.OAI.BinPackingGames.Foundations.Complexity.Runtime.haltedOutputLength _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.hor_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_cast _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_head_last _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_succ _root_.OAI.LinearAlgebra.SpectralBooks.GridPin.ver_tail_zero _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.canonicalParent_root _root_.OAI.LinearAlgebra.SpectralBooks.PlanarPatch.otherEnd_reversePort _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.picture_vertex _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.Rotation.vertexCycle_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numbered darts in vertex face certificates

The local face entry for a dart gives the vertex name and one-based port number
of the reported minimum, followed by its forward distance. Vacant port slots
carry three zeros.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarCertSize

variable {V E : Type*} (G : PortGraph V E) (num : G.FourPortNumbering) (name : V → ℕ)

/-- A vertex name and one-based port number identify a dart. -/
def dartCode (p : E × Bool) : ℕ × ℕ :=
  (name (G.vertex p.1 p.2), (num _ ⟨p, rfl⟩).val + 1)

variable (report : E × Bool → (E × Bool) × ℕ)

/-- Read the report for the dart at a numbered slot; pad unused slots by zeros. -/
noncomputable def slotFace (v : V) (i : Fin 4) : ℕ × ℕ × ℕ :=
  match Function.partialInv (num v) i with
  | none => (0, 0, 0)
  | some p =>
    let (m, d) := report p.val
    let c := dartCode G num name m
    (c.1, c.2, d)

@[simp] theorem slotFace_port {v : V} (p : G.Port v) :
    slotFace G num name report v (num v p) =
      ((dartCode G num name (report p.val).1).1,
       (dartCode G num name (report p.val).1).2, (report p.val).2) := by
  simp only [slotFace, Function.partialInv_left (num v).injective p]

@[simp] theorem slotFace_none (v : V) (i : Fin 4) (h : ¬∃ p, num v p = i) :
    slotFace G num name report v i = (0, 0, 0) := by
  simp [slotFace, Function.partialInv, h]

end PlanarCertSize

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchLocality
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
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchPrune
attribute [-instance] _root_.OAI.HyperbolicObstruction.CoreGeometry.instDecidableEqVertex _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldDecidableEq _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowDecidableEq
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

/-- A rooted ordered tensor tree with a free output wire of dimension `q`.
Each named stub exposes an input index of dimension `d v`. -/
inductive OrderedTensorTree (K : Type*) {V : Type*} (d : V → ℕ) : ℕ → Type _
  | scalar {q} (v : Fin q → K) : OrderedTensorTree K d q
  | stub {q} (v : V) (M : LinTable K q (d v)) : OrderedTensorTree K d q
  | unary {q i} (M : LinTable K q i) (left : OrderedTensorTree K d i) : OrderedTensorTree K d q
  | branch {q i j} (B : TriTable K q i j) (left : OrderedTensorTree K d i)
      (right : OrderedTensorTree K d j) : OrderedTensorTree K d q

def boundaryValue (x : ∀ v, Fin (d v)) (v : V) (i : Fin (d v)) : K :=
  if i = x v then 1 else 0

namespace OrderedTensorTree

def labels : {q : ℕ} → OrderedTensorTree K d q → List V
  | _, .scalar _ => []
  | _, .stub v _ => [v]
  | _, .unary _ t => t.labels
  | _, .branch _ t u => t.labels ++ u.labels

end OrderedTensorTree

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchTreeTables
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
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

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlanarPatch_PlanarPatchTree
attribute [-instance] _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeFan _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSix _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeSquare _root_.OAI.HyperbolicObstruction.ConeSkeleton.instFintypeTop _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instFieldFintype _root_.OAI.HyperbolicObstruction.IncidenceTemplate.instRowFintype _root_.OAI.LinearAlgebra.SpectralBooks.DecoratedMaps.Family.instFintypeClassOfLabel _root_.OAI.LinearAlgebra.SpectralBooks.PortGraph.MapClass.instFintype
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

/-- A corner table with its incident state and at most one physical boundary leg. -/
inductive CornerTable (K : Type*) {V : Type*} (d : V → ℕ) (A : Type*)
  | scalar (table : A → K)
  | stub (v : V) (table : A → Fin (d v) → K)

namespace CornerTable

def label {A : Type*} (U : CornerTable K d A) : Option V :=
  match U with
  | .scalar _ => none
  | .stub v _ => some v

/-- A boundary side contributes its polygon edge check and the table of its
left endpoint. -/
def sideTree {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) :
    OrderedTensorTree K d (Fintype.card (A × B)) :=
  match U with
  | .scalar f => .scalar (fun k ↦ let p := statePair A B k; e p.1 p.2 * f p.1)
  | .stub v f => .stub v (fun k c ↦ let p := statePair A B k; e p.1 p.2 * f p.1 c)

@[simp] theorem sideTree_labels {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) :
    (U.sideTree e).labels = U.label.toList := by cases U <;> rfl

end CornerTable

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ683EF.SpectralBooks_PlaneGridContradiction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The circuit contradiction on independent-set grids

The Tree lower bound is on degree-component border circuit size. The network
upper bound is on exact circuits for the same grid polynomial. We use the
actual straight-line program and Zariski-closure definitions to pass between
them, and iterate a single-step table compression to obtain the upper bound.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Filter MvPolynomial

noncomputable section

/-- The remaining local input to the planar upper bound. The cost function
bounds the scalar network contraction after pinning local entries. A step
computes the next collection of tables, whose entries can be reused. -/
structure GridTableCompression (a : ℕ) where
  cost : ℕ → ℕ → ℝ
  pinConstant : ℝ
  gateConstant : ℝ
  widthConstant : ℝ
  pin_nonneg : 0 ≤ pinConstant
  gate_nonneg : 0 ≤ gateConstant
  width_nonneg : 0 ≤ widthConstant
  finalCost : ∀ w : ℕ, 0 < w → cost 1 w ≤ (2:ℝ)^(gateConstant * (w + Real.log 2))
  step : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
    (w':ℝ) ≤ 10*w + widthConstant * Real.log (2*n) ∧
    cost n w ≤ (2:ℝ)^(gateConstant * (w + Real.log (2*n))) + cost (max 1 (n/a)) w'

end

end SpectralBooks
end LinearAlgebra
end OAI
end


