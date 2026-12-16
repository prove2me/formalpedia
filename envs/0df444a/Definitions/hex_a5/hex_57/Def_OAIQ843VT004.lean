-- Prove2me | Definitions.hex_a5.hex_57.Def_OAIQ843VT004
-- name    : OAIQ843VT004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T23:50:07.825202+00:00
-- url     : https://prove2.me/theorems/a5574d6a-2c9a-5b37-838b-5fbd91d6a19c
-- title:
--   Definitions bundle OAIQ843VT004 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.truncated_height_inequality`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 874 declarations of OpenAI's Lean: 479 definitions, 72 inductive types or structures, 22 instances and 301 theorems. The definitions and types are `AlgebraicGeometry.Sees`, `OAI.NumberTheory.ABC.Cost.StackBound.carrier`, `OAI.NumberTheory.ABC.Polar.Cube.Q`, `OAI.NumberTheory.ABC.Polar.Cube.extend`, `OAI.NumberTheory.ABC.Polar.Cube.val`, `OAI.NumberTheory.ABC.Polar.annihilator`, `OAI.NumberTheory.ABC.Transport.Expansion.Large`, `OAI.NumberTheory.ABC.Transport.Expansion.overhead`, `OAI.NumberTheory.ABC.Transport.Hermite.Bound`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Claim`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Dual`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Hyp`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Near`, `OAI.NumberTheory.Transcendence.Geo.SmoothID.Peaks`, `OAI.NumberTheory.Transcendence.Geo.SmoothID.cl`, `OAI.NumberTheory.Transcendence.Geo.SmoothID.pieces`, `OAI.NumberTheory.Transcendence.Groups.rDeriv`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.act`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.name`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.single`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Check`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Label`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Ordered`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.distance`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.label`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.orbit`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.root`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.step`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.Balanced`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.Skew`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.checks`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.slots`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelChecker.root`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Above`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Allowed`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Almost`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.code` and 511 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Cost_StackBoundProof`, `ABC_Polar_LinearFold`, `ABC_Polar_LinearLaplacian`, `ABC_Polar_LinearSquare`, `ABC_Transport_ExpansionScheduleProof`, `ABC_Transport_HermiteHeight`, `Transcendence_Arith_Geometry_Transference`, `Transcendence_Basic`, `Transcendence_Deep_Frob_Localized`, `Transcendence_Geo_Proj_ProjectiveClopen`, `Transcendence_Geo_SmoothCharts`, `Transcendence_Groups_Affine_Incidence`, `Transcendence_Schanuel_TensorHeight_Powers`, `Transcendence_Shared_Compound`, `Transcendence_Tensor_Diagonal_DSLGrid`, `Transcendence_Tensor_Diagonal_DSLRealize`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_Jobs`, `Transcendence_Tensor_Diagonal_PatchCut`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchInitial`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_PatchPolygon`, `Transcendence_Tensor_Diagonal_PatchStraighten`, `Transcendence_Tensor_Diagonal_PatchUncross`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SocketCharge`, `Transcendence_Tensor_Diagonal_SoupFast`, `Transcendence_Tensor_Dual_Separation`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_Grid`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Table`, `Transcendence_Tensor_Robust_TablePush`, `Transcendence_Tensor_Tropical_Crossing`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Separation`, `Transcendence_Tensor_Tropical_Simulation`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_Realize`, `Vojta_Comparison_Archimedean`, `Vojta_Comparison_LineBundle`, `Vojta_Comparison_Numerical`, `Vojta_Comparison_Variety`, `Vojta_Geometry_AlgebraicPoint_TruncatedBoundOfClosedPoints`, `Vojta_Geometry_Arc_ArcTests`, `Vojta_Geometry_Arc_DeterminantBound`, `Vojta_Geometry_Arc_Effectivity`, `Vojta_Geometry_Arc_EffectivityTheorem`, `Vojta_Geometry_Arc_FiltrationCriterion`, `Vojta_Geometry_Arc_Flow`, `Vojta_Geometry_Arc_HeightFiltration`, `Vojta_Geometry_Arc_HigherCoefficients`, `Vojta_Geometry_Arc_HorizontalDerivations`, `Vojta_Geometry_Arc_LogCanonicalTensors`, `Vojta_Geometry_Arc_TensorEvaluation`, `Vojta_Geometry_Arc_UniversalJet`, `Vojta_Geometry_ArithmeticJacobian_AdelicUpperBound`, `Vojta_Geometry_ArithmeticJacobian_ConjugateSequences`, `Vojta_Geometry_ArithmeticJacobian_ConjugateTensor`, `Vojta_Geometry_ArithmeticJacobian_GaloisUltraproduct`, `Vojta_Geometry_ArithmeticJacobian_HeightCriterion`, `Vojta_Geometry_ArithmeticLimit_Basic`, `Vojta_Geometry_ArithmeticLimit_Density`, `Vojta_Geometry_ArithmeticLimit_Places`, `Vojta_Geometry_Birational_Morphism`, `Vojta_Geometry_Boundary_AuxiliaryCoordinates`, `Vojta_Geometry_Boundary_ChartBounds`, `Vojta_Geometry_Boundary_IntegralBound`, `Vojta_Geometry_Counting_Discriminant`, `Vojta_Geometry_DenseOpen_TangentBasis`, `Vojta_Geometry_DenseOpen_WittTransfer_BoundedProbes`, `Vojta_Geometry_DenseOpen_WittTransfer_CoefficientSpaces`, `Vojta_Geometry_DenseOpen_WittTransfer_DegreeFiltration`, `Vojta_Geometry_DenseOpen_WittTransfer_FiberBounds`, `Vojta_Geometry_DenseOpen_WittTransfer_FreeLifts`, `Vojta_Geometry_DenseOpen_WittTransfer_FrobeniusExtraction`, `Vojta_Geometry_DenseOpen_WittTransfer_FrobeniusProbes`, `Vojta_Geometry_DenseOpen_WittTransfer_GrowthBounds`, `Vojta_Geometry_DenseOpen_WittTransfer_GrowthRing`, `Vojta_Geometry_DenseOpen_WittTransfer_ImplicitEquations`, `Vojta_Geometry_DenseOpen_WittTransfer_Increments`, `Vojta_Geometry_DenseOpen_WittTransfer_IndependentReductions`, `Vojta_Geometry_DenseOpen_WittTransfer_JetPullback`, `Vojta_Geometry_DenseOpen_WittTransfer_LeadingForm`, `Vojta_Geometry_DenseOpen_WittTransfer_NegativeTwists`, `Vojta_Geometry_DenseOpen_WittTransfer_PolynomialBoxes`, `Vojta_Geometry_DenseOpen_WittTransfer_PolynomialExtension`, `Vojta_Geometry_DenseOpen_WittTransfer_QuantitativeShift`, `Vojta_Geometry_DenseOpen_WittTransfer_ScalarProbes`, `Vojta_Geometry_DenseOpen_WittTransfer_TaylorBound`, `Vojta_Geometry_DenseOpen_WittTransfer_TransferCriterion`, `Vojta_Geometry_Foliation_Algebraicity`, `Vojta_Geometry_Foliation_AlgebraicityCriterion`, `Vojta_Geometry_Foliation_SlopeTransfer`, `Vojta_Geometry_Foliation_Wronskian`, `Vojta_Geometry_Height_WeilHeight`, `Vojta_Geometry_InvariantTheory_LeviInvariant`, `Vojta_Geometry_InvariantTheory_Separation`, `Vojta_Geometry_InvariantTheory_StatePolytope`, `Vojta_Geometry_InvariantTheory_TensorCertificate`, `Vojta_Geometry_InvariantTheory_TensorCoordinates`, `Vojta_Geometry_InvariantTheory_TensorInvariants`, `Vojta_Geometry_Jacobian_AmbientBound`, `Vojta_Geometry_Jacobian_DigitScales`, `Vojta_Geometry_Jacobian_IntegerCriterion`, `Vojta_Geometry_Jacobian_IntegerProbes`, `Vojta_Geometry_Jacobian_ObstructionBound`, `Vojta_Geometry_Jacobian_WittRetraction`, `Vojta_Geometry_JetCounting_BoxComparison`, `Vojta_Geometry_JetCounting_CoefficientSpaces`, `Vojta_Geometry_JetCounting_Deviation`, `Vojta_Geometry_JetCounting_DimensionEstimate`, `Vojta_Geometry_JetCounting_ExponentialMoment`, `Vojta_Geometry_JetCounting_SimplexConcentration`, `Vojta_Geometry_JetCounting_TypicalMonomials`, `Vojta_Geometry_JetCounting_UniformConcentration`, `Vojta_Geometry_Lang_IntegralSections`, `Vojta_Geometry_Lang_SpreadingMorphisms`, `Vojta_Geometry_LineBundle_Volume`, `Vojta_Geometry_LogDifferential_Basic`, `Vojta_Geometry_LogDifferential_Elimination`, `Vojta_Geometry_LogDifferential_UnitCriterion`, `Vojta_Geometry_Logarithmic_Boundary`, `Vojta_Geometry_Logarithmic_BoundaryLine`, `Vojta_Geometry_Logarithmic_Coordinates`, `Vojta_Geometry_Logarithmic_CrossingsDescent`, `Vojta_Geometry_Logarithmic_ParameterProduct`, `Vojta_Geometry_Logarithmic_SimpleCrossings`, `Vojta_Geometry_Numerical_FiniteDifferences`, `Vojta_Geometry_Numerical_PseudoeffectiveCone`, `Vojta_Geometry_Numerical_ResidueTheorem`, `Vojta_Geometry_Scheme_Image`, `Vojta_Geometry_Scheme_Separated`, `Vojta_Geometry_Slope_AdelicMetric`, `Vojta_Geometry_Slope_Determinant`, `Vojta_Geometry_Slope_JacobianControl`, `Vojta_Geometry_Slope_MultilinearForms`, `Vojta_Geometry_Slope_QuotientSeminorm`, `Vojta_Geometry_Slope_TangentMetric`, `Vojta_Geometry_Slope_TangentSlopeBound`, `Vojta_Geometry_Slope_TangentSlopeCriterion`, `Vojta_Geometry_Slope_TangentTensorCriterion`, `Vojta_Geometry_Slope_TensorSlopeBound`, `Vojta_Geometry_Ultrafield_Basic`, `Vojta_Geometry_WittTransition_ChartModels`, `Vojta_Geometry_WittTransition_ElementaryMatrices`, `Vojta_Geometry_WittTransition_Filtration`, `Vojta_Geometry_WittTransition_ImplicitCriterion`, `Vojta_Geometry_WittTransition_SlotEnergy`, `Vojta_Geometry_WittTransition_UnipotentSubstitution`, `Vojta_Geometry_WittTransition_UniversalIdentity`, `Vojta_KrullDimension`, `Vojta_Noetherian`, `Vojta_Statements`.
--
--   **Imports.** It imports the published bundle `Def_VojtaTruncated`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ843VT008` and `OAIQ843VT009`; the statements `OAI_NumberTheory_Vojta_Geometry_Arc_HeightFiltration_cheapDeterminant`, `OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.cheapDeterminant_s843`, `OAI_NumberTheory_Vojta_Geometry_tensorBound` and `OAI.NumberTheory.Vojta.Geometry.tensorBound_s843`; the proofs of `OAI_NumberTheory_Transcendence_Arith_TransferLaws_assemblyStep`, `OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep_s843`, `OAI_NumberTheory_Vojta_Geometry_Arc_HeightFiltration_cheapDeterminant` and `OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.cheapDeterminant_s843`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.WithBotTop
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
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_61.hex_1f.Def_VojtaTruncated

section
-- module Solutions.OAIQ843VT.Compat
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Layout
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
-- module Solutions.OAIQ843VT.ABC_Cost_StackBoundProof
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack bounds

We use ERH's `val_le_of_pull_contract` for the network operations:
to bound tensor U in terms of tensor T, allow some summed-over variables z
also placed around the plane. Then produce U(y) = ∑ z, T(f(y, z)) * g(y, z)
with "local" map f (the tuple entries at each site read variables only there)
and g depending only on variables at one site. The price here uses the trivial
absolute value, so we are free to use any field-valued g.

The contraction proofs below follow a pattern: bound by wires via
`val_le_of_pull_contract`; show f local and g pure; then check the
identity by evaluating the sum, often constrained by wire indicators to
a single contributing index.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.StackBound

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K α D V δ R C E : Type}
  [Field K]

/-- W_i in the manuscript. -/
def carrier (mask : D → α) (out : E → δ) (e : Matrix E D K)
    (x : α × D × E × δ) : K :=
  if x.1 = mask x.2.1 ∧ x.2.2.2 = out x.2.2.1 then e x.2.2.1 x.2.1 else 0

end OAI.NumberTheory.ABC.Cost.StackBound
end
end

section
-- module Solutions.OAIQ843VT.ABC_Polar_LinearFold
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Folding from the square-free case

To achieve cap q, replace each variable by the sum of q−1 copies
and apply a retraction for the repeated matrix with cap two. Modulo
the squares of the copies, the sum itself has q-th power zero.
-/

namespace OAI.NumberTheory.ABC.Polar

/-- Largest ideal inside the kernel of an additive map. -/
def annihilator {R S : Type*} [CommSemiring R] [AddCommMonoid S]
    (L : R →+ S) : Ideal R where
  carrier := {x | ∀ y, L (x * y) = 0}
  zero_mem' y := by rw [zero_mul, map_zero]
  add_mem' := by
    intro x x' hx hx' y
    rw [add_mul, map_add, hx, hx', add_zero]
  smul_mem' := by
    intro r x hx y
    rw [smul_eq_mul, mul_comm r, mul_assoc, hx]

open MvPolynomial

end OAI.NumberTheory.ABC.Polar
end

section
-- module Solutions.OAIQ843VT.ABC_Polar_LinearLaplacian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Koszul positivity

We work in what amounts to the *dual* Koszul complex for the column
linear forms, with a scalar function on the cube as a 0-form and
its gradient given by applying `down` for each column.
For a closed 1-form in homogeneous degree small compared to the
number of rows, we prove that vanishing of its Laplacian implies
that it is zero. We only need degree one of the complex, and carry
out the Laplacian calculation just on closed 1-forms.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube
open Fintype

variable {I J : Type*} [Fintype I] [DecidableEq I]

variable (A : I → J → ℤ)

variable [Fintype J]

/-- Quadratic form corresponding to the commutator matrix at `s`. -/
noncomputable def Q (s : Finset I) (v : J → ℝ) : ℝ :=
  ∑ i, (if i ∈ s then (-1 : ℤ) else 1) • (∑ j, (A i j : ℝ) * v j) ^ 2

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ843VT.ABC_Polar_LinearSquare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retraction in the square-free case

Convert a solution of the cube recurrence into a linear retraction
with variable caps two.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

open MvPolynomial

noncomputable section

variable {I J K : Type*} [Fintype I] [CommRing K]

/-- Extend `w` from square-free indices by zero. -/
def val (w : Finset I → MvPolynomial J K) (m : I →₀ ℕ) : MvPolynomial J K :=
  if ∀ i, m i ≤ 1 then w m.support else 0

def extend (w : Finset I → MvPolynomial J K) :
    MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K (val w)

end

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ843VT.ABC_Transport_ExpansionScheduleProof
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Funding the path

At each scale `X`, with initial and final scales `L` and `Y`, set

```
σ = exp (-X / (16*s)) + exp (-L / (16*s)) * sqrt (X/Y).
```

This follows the manuscript's two terms. The first term prevents the
number of Hermite nodes from growing too quickly to keep the offsets
manageable. The second term keeps `X / σ`, which governs the height
charge, at most of order `Y sqrt (X/Y)` for fixed `L`, even if `Y` is enormous.
Both terms are summable on the geometric grid with exponentially small
(in `L`) sum, so also the leakage is exponentially small.

To absorb coarse factors, below `overhead s L` is exponential in `L`
but much smaller than the inverse initial strip error `1 / strip s L`.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Expansion

open Real (exp log sqrt)

def overhead (s L : ℝ) : ℝ := exp (L / (128*s))

structure Large (s R L : ℝ) : Prop where
  s_min : 10^6 ≤ s
  bound : s ≤ R
  initial : R^8 ≤ L

end OAI.NumberTheory.ABC.Transport.Expansion
end
end

section
-- module Solutions.OAIQ843VT.ABC_Transport_HermiteHeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height of Hermite transport

Each linear factor of a basis polynomial costs at most `2 + m + |t|` as a
multiplier on the absolute coefficients after any of the translations
needed for the samples. We just pay the product over the fewer than
`m * ν` factors; passing to row sums costs at most one more such exponential.
The resulting bound works simultaneously on arbitrarily many blocks
(with `|t|` replaced by an upper bound). In contrast to the direct
node-change matrix there are no denominators to account for.
-/

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

variable {m ν : ℕ}

def Bound (x : ℝ) (p : ℝ[X]) (B : ℝ) : Prop :=
  ∀ k : ℕ, |(taylor x p).coeff k| ≤ B

end OAI.NumberTheory.ABC.Transport.Hermite
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_Geometry_Transference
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
-- module Solutions.OAIQ843VT.Transcendence_Basic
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
-- module Solutions.OAIQ843VT.Transcendence_Deep_Frob_Localized
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Squares that are pushouts up to localization

The localized pushout criterion says one can detect a square of this form
by a simple lifting property against local ring maps. Conversely one has
unique lifting for any such test.
-/

section
noncomputable section

namespace RingHom

open Algebra.TensorProduct
open scoped TensorProduct

universe u v

variable {R : Type*} {A : Type u} {B : Type v} {C : Type*}
variable [CommRing R] [CommRing A] [CommRing B] [CommRing C]

section Alg

variable [Algebra R A] [Algebra R B]

/-- The ring map out of the tensor product. -/
def tensorDesc (i : A →+* C) (j : B →+* C)
    (h : i.comp (algebraMap R A) = j.comp (algebraMap R B)) :
    A ⊗[R] B →+* C :=
  letI := (i.comp (algebraMap R A)).toAlgebra
  let a : A →ₐ[R] C := ⟨i, fun _ => rfl⟩
  let b : B →ₐ[R] C := ⟨j, DFunLike.congr_fun h.symm⟩
  (lift a b (fun _ _ => mul_comm ..)).toRingHom
variable {i : A →+* C} {j : B →+* C}
variable (h : i.comp (algebraMap R A) = j.comp (algebraMap R B))

@[simp]
lemma tensorDesc_tmul (x : A) (y : B) :
    tensorDesc i j h (x ⊗ₜ y) = i x * j y := rfl

end Alg

/-- A square in which the map from the tensor product is a localization. -/
structure LocalizedPushout (f : R →+* A) (g : R →+* B) (i : A →+* C) (j : B →+* C) : Prop where
  comm : i.comp f = j.comp g
  localization :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := (tensorDesc (R := R) i j comm).toAlgebra
    ∃ M : Submonoid (A ⊗[R] B), IsLocalization M C

end RingHom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_ProjectiveClopen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projectivity on clopen pieces

Both projectivity and quasi-projectivity can be glued in the source across
a finite clopen cover (over an arbitrary base).

Extend the projective embeddings on the pieces to global maps. Add markers
so that we remember the pieces. Taking the product of the resulting maps
gives an immersion into a scheme projective over the base. In the projective
case the image of each piece in the target is closed, hence so is the whole.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}}

open OAI.NumberTheory.Transcendence

/-!
## Partial witnesses

A map over S into a projective S-scheme witnesses a set of pieces, if
each piece is the preimage of an open in the target and is immersed.
-/

def Sees (g : X ⟶ Y) (V : X.Opens) : Prop :=
  (∃ W, g ⁻¹ᵁ W = V) ∧ IsImmersion (V.ι ≫ g)

/-! ## Finite clopen gluing -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_SmoothCharts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace

namespace OAI.NumberTheory.Transcendence.Geo.SmoothID

open Scheme Scheme.Hom IdealSheafData

universe u
variable {X S : Scheme.{u}} {ι : Type u} {k : Type u} [Field k]

section

noncomputable abbrev cl (y : X) : X.IdealSheafData :=
  vanishingIdeal (Closeds.closure {y})

abbrev Peaks (I : X.IdealSheafData) := {y : X // Maximal (· ∈ I.support) y}
noncomputable abbrev pieces (I : X.IdealSheafData) (y : Peaks I) := cl y.val

end

end OAI.NumberTheory.Transcendence.Geo.SmoothID
end

section
-- module Solutions.OAIQ843VT.Transcendence_Groups_Affine_Incidence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Irreducibility of incidence varieties

If a dominant map of irreducible complex affine varieties, out of a
normal source, induces no integral extension in the coordinate ring,
its self-incidence (fiber square) is irreducible after shrinking to a
suitable open set of the domain (`Regular.exists_irreducible_fiberSquare`).
The function field extension is regular, so two independent copies of
the generic point can be amalgamated over the base with no relations.
The locus of this pair contains every component of the incidence
dominant under both projections.

There's also some related algebra for relative integral closures. We
will want to apply this criterion to products in algebraic groups. If
the criterion does not work, a rank-minimizing argument will generate
a nontrivial isogeny. See in particular `bij_envelope`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set TensorProduct Function

section Tensor

variable {K F E : Type*} [Field K] [Field F] [Algebra K F] [Field E] [Algebra K E]

def rDeriv (D : Derivation K F F) : Derivation K (F ⊗[K] E) (F ⊗[K] E) where
  toLinearMap := D.toLinearMap.rTensor E
  map_one_eq_zero' := by simp [Algebra.TensorProduct.one_def]
  leibniz' := by
    intro x y
    induction x with
    | zero => simp
    | add _ _ hx hy => rw [add_mul,map_add,hx,hy,add_smul,map_add,smul_add]; abel
    | tmul a b =>
      induction y with
      | zero => simp
      | add _ _ hx hy => rw [mul_add,map_add,hx,hy,map_add,smul_add,add_smul]; abel
      | tmul c d =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, D.leibniz, add_tmul, mul_comm]

end Tensor

end OAI.NumberTheory.Transcendence.Groups
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Flat_Profile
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
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_TensorHeight_Powers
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
-- module Solutions.OAIQ843VT.Transcendence_Shared_Compound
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_DSLRealize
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_DSLGrid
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_DiskEuler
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_DiskPanel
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_DiskRouting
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_Jobs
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PatchNetwork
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PatchDecoder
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

variable {w s : ℕ}

def Fits (w : ℕ) (x : Signal) : Prop := x.1 < 2^w ∧ x.2 < 2^w

/-! ## Cut compression -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PatchCut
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PatchPolygon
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PatchInitial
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PatchUncross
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PatchStraighten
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PatchFinish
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_SoupFast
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_SocketCharge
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PhaseA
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PhaseBProfile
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PhaseBRows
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_SeparatorProgress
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_SeparatorDecision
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_SeparatorRound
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_SeparatorMeso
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Dual_Separation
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Robust_AmplifierSpec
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Robust_Labels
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Robust_Grid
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Robust_Table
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Robust_TablePush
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Tropical_Separation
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Tropical_Object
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Tropical_Simulation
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Tropical_Laws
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Tropical_Crossing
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_WireGeometry_Crossing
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
-- module Solutions.OAIQ843VT.Transcendence_Tensor_WireGeometry_Realize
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
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_BoundaryLine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Line of a boundary -/

section
noncomputable section

open AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry

open Scheme.IdealSheafData

variable {X : Scheme.{0}}

/-- Ideal of the (reduced) closure of the set. -/
def boundaryIdeal (D : Set X) : X.IdealSheafData :=
  vanishingIdeal ⟨closure D, isClosed_closure⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Boundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line of a boundary

`Cuts I L s` means the regular section `s` of `L` cuts out `I`.
For effective Cartier `I`, this characterizes the pair up to isomorphism.
We realize our chosen section and line, and compare under basic operations.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

variable {I J : X.IdealSheafData}

variable {D : Set X} {E : Set Y}

lemma le_boundaryIdeal_iff : I ≤ boundaryIdeal D ↔ D ⊆ I.support := by
  rw [boundaryIdeal, ← le_support_iff_le_vanishingIdeal]
  exact I.support.isClosed.closure_subset_iff

lemma coe_support_boundaryIdeal (D : Set X) :
    ((boundaryIdeal D).support : Set X) = closure D :=
  rfl

lemma mem_support_boundaryIdeal (hD : IsClosed D) {x : X} :
    x ∈ (boundaryIdeal D).support ↔ x ∈ D := by
  change x ∈ ((boundaryIdeal D).support : Set X) ↔ _
  rw [coe_support_boundaryIdeal, hD.closure_eq]

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Statements
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Truncated Vojta inequalities and strong Bombieri–Lang

The point field, counting function and Weil heights below fix the normalizations
in the bounded-degree height inequalities.
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

namespace OAI.NumberTheory.Vojta

variable {X Y : Scheme.{0}} {k : Type} [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Line bundles -/

/-! ### Divisors and canonical line -/

/-! ### Heights and counts -/

/-! ### The exceptional locus -/

/-! ### Threshold -/

/-! ### Theorems B and C -/

attribute [local instance] FieldOfDefinition.num

/-! ### Setup

Further results to go with A, B, C; see `Setup` at the end.
-/

structure LineFacts (X : Scheme.{0}) : Prop where
  coords (L : X.Modules) (h : IsLine L) : Nonempty (StalkCoordinates L)
  frame (L : X.Modules) (h : IsLine L) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (s : Γ(L, U)), ∀ y hy, Generates L s y hy
  iso (L M : X.Modules) (e : L ≅ M) (h : IsLine L) : IsLine M
  pull {Y : Scheme.{0}} (f : Y ⟶ X) (L : X.Modules) (h : IsLine L) :
    IsLine (pb f L)
  tensor_line (L M : X.Modules) (h : IsLine L) (h' : IsLine M) :
    IsLine (tensor L M)
  powers (L : X.Modules) (h : IsLine L) (n : ℕ) :
    IsLine (tensorPow L n)
  divisor (D : X.IdealSheafData) (h : IsEffectiveCartier D) :
    ∃ L, ∀ M, LineOf D M ↔ Nonempty (L ≅ M)
  ideal (I : X.IdealSheafData) :
    (∀ x, x ∉ I.support ↔ idealAt I x = ⊤) ∧
      ∀ y, idealAt I (I.subschemeι y) = RingHom.ker (I.subschemeι.stalkMap y).hom

structure FibreFacts {L : X.Modules} (b : StalkCoordinates L)
    {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) : Prop where
  coordinates :
    letI := (Scheme.stalkClosedPointTo x).hom.toAlgebra
    ∃ f : R ⊗[O (supp x)] stalk L (supp x) ≃ₗ[R] R,
      ∀ r a, f (r ⊗ₜ a) = r * Scheme.stalkClosedPointTo x (b _ a)
  unit {U : X.Opens} (s : Γ(L, U)) (h : supp x ∈ U) :
    Generates L s (supp x) h → IsUnit (value b s x h)
  natural {T : Type} [CommRing T] [IsLocalRing T] (i : R →+* T) [IsLocalHom i]
      {U : X.Opens} (s : Γ(L, U)) (h : supp x ∈ U) :
    ∃ h', value b s (spMap i ≫ x) h' = i (value b s x h)

end OAI.NumberTheory.Vojta
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_LineBundle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passage to the Mathlib-only formulation: representation of lines -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

variable {X Y : Scheme.{0}}
variable {M N : X.Modules}

/-! ### Stalk coordinates -/

section
open TopCat.Presheaf

lemma germ_smul (N : X.Modules) (U : X.Opens) (x : X) (hx : x ∈ U)
    (r : Γ(X, U)) (s : Γ(N, U)) :
    N.presheaf.germ U x hx (r • s) =
      X.presheaf.germ U x hx r • N.presheaf.germ U x hx s :=
  (presheaf N).germ_smul _ _ _ _ _

def stalkAdd (e : M ≅ N) (x : X) : OAI.NumberTheory.Vojta.stalk M x ≃+ OAI.NumberTheory.Vojta.stalk N x :=
  ((Scheme.Modules.toPresheaf X ⋙ stalkFunctor _ x).mapIso e).addCommGroupIsoToAddEquiv

theorem stalkAdd_germ (e : M ≅ N) {U : X.Opens} (x : X) (hx : x ∈ U) (s : Γ(M, U)) :
    stalkAdd e x (M.presheaf.germ U x hx s) =
      N.presheaf.germ U x hx (e.hom.app U s) :=
  stalkFunctor_map_germ_apply _ _ _ e.hom.mapPresheaf _

def stalkEquiv (e : M ≅ N) (x : X) :
    OAI.NumberTheory.Vojta.stalk M x ≃ₗ[O x] OAI.NumberTheory.Vojta.stalk N x where
  __ := stalkAdd e x
  map_smul' a v := by
    change stalkAdd e x (a • v) = a • stalkAdd e x v
    obtain ⟨U, hx, r, rfl⟩ := X.presheaf.exists_germ_eq a
    obtain ⟨V, h, hx', s, rfl⟩ := M.presheaf.exists_le_germ_eq v hx
    rw [← germ_res_apply _ (homOfLE h) x hx' r, ← germ_smul, stalkAdd_germ,
      Scheme.Modules.Hom.app_smul, germ_smul, stalkAdd_germ]

theorem stalkEquiv_germ (e : M ≅ N) {U : X.Opens} (x : X) (hx : x ∈ U) (s : Γ(M, U)) :
    stalkEquiv e x (OAI.NumberTheory.Vojta.germ M s x hx) = OAI.NumberTheory.Vojta.germ N (e.hom.app U s) x hx :=
  stalkAdd_germ e x hx s

end

open scoped Classical

lemma generates_iff (b : StalkCoordinates M) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    Generates M s x hx ↔ IsUnit (b x (germ M s x hx)) := by
  rw [Generates, ← Submodule.map_eq_top_iff (e := b x), Submodule.map_span, Set.image_singleton]
  exact Ideal.span_singleton_eq_top

/-! ### Line of a divisor -/

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Counting_Discriminant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

/-- Logarithmic root discriminant d(F). -/
def logDiscr (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_Separated
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A few basic facts for uniqueness of extensions. -/

section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]

lemma sep_of_sep (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from f]
  infer_instance

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_WeilHeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weil heights

We use an intrinsic local description of absolute logarithmic Weil
heights. On integral proper varieties over number fields we prove that
this description is valid, i.e. iff the height differs by bounded error
from the model/archimedean formula of [CV, §2.1]; that such heights/model
data always exist; and the Weil height machine properties, including
agreement with projective coordinates up to bounded error. The definition
does not require properties of a height machine as hypotheses.

Fix stalkwise bases as in the representation of line bundles
`Transcendence.Geo.Proj.Line`. A local metric in minus logarithmic
notation is specified by giving the "price" of the distinguished
(stalkwise basis) vector of the line of any F-point at any place.
We ask that the minus log norm of any local *frame* be adelically
bounded where that frame stays valid. To formulate the latter condition
cleanly, test on ultrafilters: "stays valid" means the frame is defined
and nonvanishing at the center obtained from properness.

Our height functions themselves are on scheme points (used only on closed
points when proper over a number field); this is portable across different
fields of definition and geometric points over the same closed point.
Statements involving such functions with O(1) error apply equally after
arbitrary bounded changes (even depending on the geometric point).
-/

section

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

/-- A log-scale adelic bound, i.e. finitely supported on places of ℚ. -/
abbrev PlaceBound := Option Nat.Primes →₀ ℝ

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_Image
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheme-theoretic images
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem irreducibleSpace_of_isDominant [IrreducibleSpace X] [IsDominant f] :
    IrreducibleSpace Y := by
  rw [irreducibleSpace_def, Set.top_eq_univ, ← f.denseRange.closure_eq, ← Set.image_univ]
  exact (((irreducibleSpace_def X).mp inferInstance).image _ f.continuous.continuousOn).closure

theorem isIntegral_of_schemeDominant [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    [IsIntegral X] : IsIntegral Y := by
  have := IsSchemeTheoreticallyDominant.isReduced f
  have := irreducibleSpace_of_isDominant f
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Noetherian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Noetherian schemes of finite type -/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta

lemma isNoetherian_of_finiteType {X Y : Scheme} (p : X ⟶ Y)
    [IsLocallyNoetherian Y] [CompactSpace Y] [LocallyOfFiniteType p] [QuasiCompact p] :
    AlgebraicGeometry.IsNoetherian X :=
  { LocallyOfFiniteType.isLocallyNoetherian p,
    QuasiCompact.compactSpace_of_compactSpace p with }

end OAI.NumberTheory.Vojta
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Ultrafield_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ultraproduct of varying fields

The arithmetic stages use limits of sequences of points. This file only packages
their fields (and the fields of models/conjugates) into ultraproducts. Equality
is literal eventual equality; this is not a metric ultraproduct.
The ultraproduct machinery is available more generally for commutative rings.

For a constant field one could equally use mathlib's `Filter.Germ`; the explicit
bridge is `Ultrafield.germEquiv` below.
-/

noncomputable section
open Filter
namespace OAI.NumberTheory.Vojta.Geometry
variable {ι : Type*} (u : Ultrafilter ι) (F : ι → Type*) [∀ i, CommRing (F i)]

def ultraCon : RingCon (∀ i, F i) where
  r x y := ∀ᶠ i in u, x i = y i
  iseqv := {
    refl := fun _ => .of_forall fun _ => rfl
    symm := fun h => h.mono fun _ => Eq.symm
    trans := fun h k => (h.and k).mono fun _ e => e.1.trans e.2
  }
  mul' h k := (h.and k).mono fun _ e => congrArg₂ (· * ·) e.1 e.2
  add' h k := (h.and k).mono fun _ e => congrArg₂ (· + ·) e.1 e.2

lemma ultraCon_isField (F : ι → Type*) [∀ i, Field (F i)] :
    IsField (ultraCon u F).Quotient := by
  refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, ?_⟩
  · have h : ∀ᶠ i in u, (0 : F i) = 1 :=
      ((ultraCon u F).eq (a := 0) (b := 1)).mp h
    obtain ⟨_, hi⟩ := h.exists
    exact zero_ne_one hi
  · intro a
    obtain ⟨x, rfl⟩ := (ultraCon u F).mk'_surjective a
    intro h
    have hx : ∀ᶠ i in u, x i ≠ 0 :=
      Ultrafilter.frequently_iff_eventually.mp <| not_eventually.mp
        (fun e => h (((ultraCon u F).eq (a := x) (b := 0)).mpr e))
    refine ⟨(ultraCon u F).mk' x⁻¹, ?_⟩
    rw [← map_mul]
    exact ((ultraCon u F).eq (a := _) (b := 1)).mpr
      (hx.mono fun _ e => mul_inv_cancel₀ e)

section

/-- Ultraproduct ring (field if the factors are fields); interface in the namespace below. -/
def Ultrafield : Type _ := (ultraCon u F).Quotient

namespace Ultrafield

@[no_expose] instance instCommRing : CommRing (Ultrafield u F) :=
  inferInstanceAs (CommRing (ultraCon u F).Quotient)

variable {u F}

/-- Canonical quotient map. -/
def mk : (∀ i, F i) →+* Ultrafield u F := (ultraCon u F).mk'

lemma mk_surjective : Function.Surjective (mk (u := u) (F := F)) :=
  (ultraCon u F).mk'_surjective

lemma mk_eq_mk {x y : ∀ i, F i} :
    mk (u := u) x = mk y ↔ ∀ᶠ i in u, x i = y i := (ultraCon u F).eq

/-- A choice of representative. -/
def rep (x : Ultrafield u F) : ∀ i, F i :=
  (mk_surjective x).choose

@[simp] lemma mk_rep (x : Ultrafield u F) : mk (rep x) = x :=
  (mk_surjective x).choose_spec

lemma mk_ne_mk {x y : ∀ i, F i} :
    mk (u := u) x ≠ mk y ↔ ∀ᶠ i in u, x i ≠ y i := by
  rw [Ne, mk_eq_mk, not_eventually, Ultrafilter.frequently_iff_eventually]

lemma mk_eq_zero {x : ∀ i, F i} :
    mk (u := u) x = 0 ↔ ∀ᶠ i in u, x i = 0 := by
  rw [← map_zero mk, mk_eq_mk]
  rfl

lemma mk_ne_zero {x : ∀ i, F i} :
    mk (u := u) x ≠ 0 ↔ ∀ᶠ i in u, x i ≠ 0 := by
  rw [← map_zero mk, mk_ne_mk]
  rfl

lemma eventually_rep_mk (u : Ultrafilter ι) (x : ∀ i, F i) :
    ∀ᶠ i in u, rep (mk (u := u) x) i = x i :=
  mk_eq_mk.mp (mk_rep _)

instance instCharZero [∀ i, CharZero (F i)] : CharZero (Ultrafield u F) where
  cast_injective m n h := by
    have H : mk (u := u) (m : ∀ i, F i) = mk n := by rw [map_natCast, map_natCast, h]
    simp only [mk_eq_mk, Pi.natCast_apply, Nat.cast_inj] at H
    exact H.exists.choose_spec

/-- Descend an invariant homomorphism from the product. -/
def lift {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y) :
    Ultrafield u F →+* R :=
  (ultraCon u F).lift f (fun _ _ => h _ _)

@[simp] lemma lift_mk {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y)
    (x : ∀ i, F i) :
    lift f h (mk x) = f x := by rfl

variable {G : ι → Type*} [∀ i, CommRing (G i)]

/-- Apply ring homomorphisms pointwise. -/
def map (f : ∀ i, F i →+* G i) : Ultrafield u F →+* Ultrafield u G :=
  lift (mk.comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom F i)))
    (fun _ _ h => mk_eq_mk.mpr (h.mono fun i e => congrArg (f i) e))

@[simp] lemma map_mk (f : ∀ i, F i →+* G i) (x : ∀ i, F i) :
    map f (mk (u := u) x) = mk (fun i => f i (x i)) := by rfl

variable {κ : Type*} {v : Ultrafilter κ}

/-- Map to an ultraproduct on a refined index. -/
def reindex (σ : κ → ι) (h : Tendsto σ v u) :
    Ultrafield u F →+* Ultrafield v (fun j => F (σ j)) :=
  lift (mk.comp (RingHom.pi fun j => Pi.evalRingHom F (σ j)))
    (fun _ _ e => mk_eq_mk.mpr (h.eventually e))

@[simp] lemma reindex_mk (σ : κ → ι) (h : Tendsto σ v u) (x : ∀ i, F i) :
    reindex σ h (mk x) = mk (fun j => x (σ j)) := by rfl

section Germ

variable (u) (K : Type*) [CommRing K]

/-- Identify with the mathlib ultrapower when the ring does not vary. -/
def germEquiv : Ultrafield u (fun _ => K) ≃+* Germ (u : Filter ι) K := by
  refine RingEquiv.ofBijective
    (lift (Germ.coeRingHom _) (fun _ _ h => Germ.coe_eq.mpr h)) ⟨?_, ?_⟩
  · intro x y e
    obtain ⟨_, rfl⟩ := mk_surjective x
    obtain ⟨_, rfl⟩ := mk_surjective y
    exact mk_eq_mk.mpr (Germ.coe_eq.mp e)
  · intro x
    refine Germ.inductionOn x fun f => ⟨mk f, ?_⟩
    rfl

@[simp] lemma germEquiv_mk (x : ι → K) :
    germEquiv u K (mk x) = (x : Germ (u : Filter ι) K) := by rfl

@[simp] lemma germEquiv_symm_coe (x : ι → K) :
    (germEquiv u K).symm x = mk x :=
  (germEquiv u K).symm_apply_eq.mpr (germEquiv_mk u K x).symm

end Germ

section Field
variable {F : ι → Type*} [∀ i, Field (F i)]

lemma isField (u : Ultrafilter ι) (F : ι → Type*) [∀ i, Field (F i)] :
    IsField (Ultrafield u F) := ultraCon_isField u F

instance instField : Field (Ultrafield u F) := (isField u F).toField

@[simp] lemma mk_inv (x : ∀ i, F i) :
    mk (u := u) x⁻¹ = (mk x)⁻¹ := by
  by_cases h : mk (u := u) x = 0
  · rw [h, inv_zero]
    simpa only [mk_eq_zero, Pi.inv_apply, inv_eq_zero] using h
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← map_one mk]
    exact mk_eq_mk.mpr ((mk_ne_zero.mp h).mono fun _ => inv_mul_cancel₀)

@[simp] lemma mk_div (x y : ∀ i, F i) :
    mk (u := u) (x / y) = mk x / mk y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, mk_inv]

end Field

end Ultrafield

end

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_Archimedean
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hermitian metrics in stalk coordinates -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

variable {k : Type}
  [Field k]
  {X : Scheme.{0}}
  {π : X ⟶ sp k}
  {M : X.Modules}

local instance instTopologicalSpaceRingHomComplex_solutions (R : Type) [CommRing R] : TopologicalSpace (R →+* ℂ) :=
  .induced (fun p => (p : R → ℂ)) inferInstance

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_Volume
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Volume criterion for bigness

To further pin down the hypothesis "big" in Theorem A (even on
non-projective proper varieties), here is the bridge with maximal
growth of the dimension of global sections. We work on any proper
integral variety in characteristic zero.

We formulate the numerical condition without real limits: `h⁰(mL)` is
frequently bounded below by a positive constant times `m^dim`. We
also prove that then this lower bound holds eventually (changing
constant). See `big_iff_volume`, `volume_of_big`.

Proof sketch. For big L, lower-bound using a transcendence basis and
expressing it by ratios of sections. For non-big L (say L effective),
there is a rational function f transcendental over all ratios.
Spanning global sections of mL times `1,f,...,f^m` inside the function
field thus gives a space of dimension `(m+1) h⁰(mL)`. But this space
still grows at most like `m^dim`, by a box estimate using properness to
control denominators.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Volume

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence
open Module

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]

/-- Dimension as a natural number (finite on varieties). -/
@[expose] def dim (X : Scheme.{0}) : ℕ :=
  ((topologicalKrullDim X).unbotD 0).toNat

end OAI.NumberTheory.Vojta.Geometry.Volume
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Coordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The usual local normal-crossings condition

To compare our representations of the headline statements with the problem's
geometric language. We express the usual étale chart definition directly with
mathlib affine space, étale morphisms and coordinate functions.
-/

section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- A system of étale coordinates identifying the set with the preimage
of the union of selected coordinate hyperplanes. -/
structure CrossingChart (f : X ⟶ S) (D : Set X) {ι : Type}
    (a : X ⟶ 𝔸(ι; S)) (J : Set ι) : Prop where
  finite : _root_.Finite ι
  etale : Etale a
  «over» : a ≫ 𝔸(ι; S) ↘ S = f
  mem_iff : ∀ x, x ∈ D ↔ ∃ i ∈ J, a x ∉ 𝔸(ι; S).basicOpen (AffineSpace.coord S i)

/-- Étale locally, a union of coordinate hyperplanes. -/
def EtaleLocallyCrossing (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧ x ∈ Set.range p ∧
    ∃ (ι : Type) (a : Y ⟶ 𝔸(ι; S)) (J : Set ι), CrossingChart (p ≫ f) (p ⁻¹' D) a J

/-- Zariski locally, a union of coordinate hyperplanes. -/
def ZariskiLocallyCrossing (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∃ (ι : Type) (a : U.toScheme ⟶ 𝔸(ι; S)) (J : Set ι),
      CrossingChart (U.ι ≫ f) (U.ι ⁻¹' D) a J

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_ParameterProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product-of-parameters definition of (simple) normal crossings

E.g. for comparison with [CV] §1.
-/

section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

open IsLocalRing

/-- In a Noetherian local ring R, I is generated by a product of distinct
members of a regular system of parameters. Here `z` is the full system:
generates the maximal ideal and length dim R. -/
def ParameterEquation {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∃ (ι : Type) (_ : _root_.Finite ι) (z : ι → R),
    Function.Injective z ∧
    maximalIdeal R = Ideal.span (Set.range z) ∧
    ringKrullDim R = (Nat.card ι : WithBot ℕ∞) ∧
    ∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧ I = Ideal.span {∏ j, z (i j)}

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_SimpleCrossings
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic operations with SNC boundaries -/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData

variable {f : X ⟶ S} {D : Set X}

lemma eq_iUnion {ι : Type} {I : ι → X.IdealSheafData}
    (h : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support) :
    D = ⋃ i, ((I i).support : Set X) :=
  Set.ext fun x => (h x).trans Set.mem_iUnion.symm

lemma mem_support_comap (I : X.IdealSheafData) (p : Y ⟶ X) (y : Y) :
    y ∈ (I.comap p).support ↔ p y ∈ I.support := by
  rw [support_comap]
  rfl

open CategoryTheory.Limits

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_CrossingsDescent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent of geometric normal crossings

X of finite type. Given NC over an algebraic field extension K in characteristic zero,
obtain crossing charts simultaneously étale over X_K and over affine space. Encode each
(small) chart as a single finitely presented scheme over the product. Descend to a finite
subextension via approximation. Composing with the projections gives a chart
over the original field: étaleness descends along the field extension then
composes with étaleness of finite subextensions, and the boundary identification
can be checked upstairs by surjectivity.
-/

noncomputable section


namespace OAI.NumberTheory.Vojta.Geometry

open AlgebraicGeometry CategoryTheory Limits

namespace NCDescent

variable {S T : Scheme.{0}}
variable {B Y : Scheme.{0}}

abbrev fpqc : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact

/-- Over a base S, suppose given T and B, and Y over T × B.
Data for descent to some intermediate base S', étale over S.
Namely, a model Z over S' × B. -/
structure Data (b : B ⟶ S) (s : T ⟶ S) (y : Y ⟶ T) (g : Y ⟶ B) where
  S' : Scheme.{0}
  i : S' ⟶ S
  [etale : Etale i]
  r : T ⟶ S'
  flat : fpqc r
  eq : r ≫ i = s
  Z : Scheme.{0}
  a : Y ⟶ Z
  z : Z ⟶ S'
  sq : IsPullback a y z r
  f : Z ⟶ B
  comm : f ≫ b = z ≫ i
  model : a ≫ f = g

end NCDescent

open NCDescent

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_Variety
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Variety facts and log canonical line -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

variable {X : Scheme.{0}}
variable {M N : X.Modules}

variable {k : Type} [Field k] {π : X ⟶ sp k}

/-! ### Positivity -/

/-! ### Uniqueness of the canonical bundle -/

def pre {P : X.Modules} {n : ℕ} (f : M ⟶ N) (b : Alt N P n) : Alt M P n where
  app U :=
    let g : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
      { (f.app U).hom with map_smul' := f.app_smul }
    (b.app U).compLinearMap g
  natural {U V} i v := by
    refine (b.natural i (fun j => f.app U (v j))).trans ?_
    exact congrArg (b.app V) (funext fun j =>
      ConcreteCategory.congr_hom (f.mapPresheaf.naturality i.op).symm (v j))

def Factors {P Q : X.Modules} {n : ℕ}
    (a : Alt M P n) (b : Alt M Q n) (f : P ⟶ Q) :=
  ∀ U v, f.app U (a.app U v) = b.app U v

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Birational_Morphism
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Birational morphisms
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y : Scheme.{u}}

/-- The morphism identifies dense opens of the source and target. -/
def Birat (f : X ⟶ Y) : Prop :=
  ∃ (U : Scheme.{u}) (i : U ⟶ X),
    IsOpenImmersion i ∧ IsDominant i ∧ IsOpenImmersion (i ≫ f) ∧ IsDominant (i ≫ f)

/-- The largest open subset of the target over which `f` is an isomorphism. -/
def isoLocus (f : X ⟶ Y) : Y.Opens :=
  ⨆ (U : Y.Opens) (_ : IsIso (f ∣_ U)), U

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_KrullDimension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Positive Krull dimension of irreducible spaces -/

open TopologicalSpace Topology

namespace OAI.NumberTheory.Vojta

attribute [local instance] specializationOrder in
lemma nontrivial_iff_topologicalKrullDim_pos (X : Type*) [TopologicalSpace X] [QuasiSober X]
    [T0Space X] [IrreducibleSpace X] :
    Nontrivial X ↔ 0 < topologicalKrullDim X := by
  let : OrderTop (IrreducibleCloseds X) :=
    { top := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
      le_top := fun _ => Set.subset_univ _ }
  rw [topologicalKrullDim, Order.krullDim_pos_iff_of_orderTop]
  exact (irreducibleSetEquivPoints (α := X)).symm.toEquiv.nontrivial_congr

end OAI.NumberTheory.Vojta
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_PseudoeffectiveCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical pseudo-effective cone

Used in Theorem B. The definitions here are intended especially for integral projective varieties
over **algebraically closed fields**. In particular no residue degrees in the degree sums.
We can also use NOne more generally on projective schemes over such fields.
-/

section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

namespace Numerical

/-- Integral closed curve. -/
structure Test (X : Scheme.{0}) where
  C : Scheme.{0}
  integral : IsIntegral C
  dim : topologicalKrullDim C = 1
  i : C ⟶ X
  closed : IsClosedImmersion i

end Numerical

/-- Canonical topology from all real linear forms. This is one definition of
the standard topology on finite dimensional real vector spaces; it does not
require picking coordinates or a dimension bound. -/
abbrev numericalTopology (E : Type*) [AddCommGroup E] [Module ℝ E] : TopologicalSpace E :=
  TopologicalSpace.induced (fun x : E => fun f : E →ₗ[ℝ] ℝ => f x) inferInstance

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_FiniteDifferences
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite differences

Elementary device for using (eventual) Hilbert functions without
setting up multivariate Hilbert polynomials.
-/

section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open Filter

/-- Eventual constant value of the d-fold (backward) finite difference.
See also `fwdDiff` in mathlib. -/
def Leading : ℕ → (ℤ → ℤ) → ℤ → Prop
  | 0, f, c => ∀ᶠ n in atTop, f n = c
  | d+1, f, c => Leading d (fun n => f n - f (n-1)) c

/-- Binomial upper bound. -/
def box (d : ℕ) (n : ℤ) : ℤ := (n+d).toNat.choose d

@[simp] lemma box_zero (n : ℤ) : box 0 n = 1 := by simp [box]

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_ResidueTheorem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Residue theorem by finite-rank trace

For rings R over a field k with fraction field F and all nonzero elements
generating ideals of finite codimension, we construct residue functionals.
Model multiplication by f on Q = F/R by
a Toeplitz operator T(f) (first lift linearly to F, multiply,
then project). This respects multiplication up to finite-rank errors as
denominators generate ideals of finite codimension.

Define Res(a db) to be the trace of T(b) T(a) - T(a) T(b). Leibniz
follows because altering an entry of a commutator by a finite-rank
operator does not change the commutator trace. If b is in R and nonzero, T(b)
is surjective with right inverse T(1/b), and Res(db/b) thus computes
the index (dimension of the kernel = dim R/(b)).

For a family of such rings with finite principal parts property, suppose
the natural map h : F → ⨁ Q is Fredholm (as on a proper curve). Then h
intertwines multiplication with ⨁ T up to finite-rank error. Thus
commutator traces vanish globally since the multiplication operators
commute exactly (`charge_zero`). This proves vanishing of the sum of
residues.

This is a variant of Tate's proof of the residue theorem; we work
purely algebraically and avoid traces of more general finite-potent
operators.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.NumericalDimension

variable {k M N P : Type} [Field k]
variable [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]

def FiniteRank (f : M →ₗ[k] N) : Prop := FiniteDimensional k (LinearMap.range f)

namespace FiniteRank

variable {f g : M →ₗ[k] N}

theorem zero : FiniteRank (0 : M →ₗ[k] N) := by rw [FiniteRank, LinearMap.range_zero]; infer_instance

theorem of_range_le {W : Submodule k N} [FiniteDimensional k W] (h : LinearMap.range f ≤ W) :
    FiniteRank f :=
  Submodule.finiteDimensional_of_le h

end FiniteRank

/-- Arbitrary linear extension of the finite-rank trace. -/
theorem trace_exists :
    ∃ τ : (M →ₗ[k] M) →ₗ[k] k, ∀ (v : M) (f : M →ₗ[k] k), τ (f.smulRight v) = f v := by
  classical
  let I := Module.Free.ChooseBasisIndex k M
  let b : Module.Basis I k M := Module.Free.chooseBasis k M
  obtain ⟨l, hl⟩ := (Finsupp.lcoeFun : (I →₀ k) →ₗ[k] _).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  let diag : (M →ₗ[k] M) →ₗ[k] (I → k) := LinearMap.pi fun i => b.coord i ∘ₗ LinearMap.applyₗ (b i)
  let sum := Finsupp.linearCombination k (fun _ : I => (1 : k))
  let τ := sum ∘ₗ l ∘ₗ diag
  suffices ∀ f : M →ₗ[k] k, τ ∘ₗ f.smulRightₗ = f from
    ⟨τ, fun v f => DFunLike.congr_fun (this f) v⟩
  intro f
  refine b.ext fun i => ?_
  change sum (l (diag (f.smulRight (b i)))) = f (b i)
  have e : diag (f.smulRight (b i)) = Finsupp.lcoeFun (R := k) (Finsupp.single i (f (b i))) := by
    funext j
    change b.coord j (f (b j) • b i) = Finsupp.single i (f (b i)) j
    by_cases hij : i = j <;> simp [hij]
  rw [e, ← LinearMap.comp_apply l, hl]
  simp [sum]

def tr : (M →ₗ[k] M) →ₗ[k] k := trace_exists.choose

theorem tr_rank_one (f : M →ₗ[k] k) (v : M) : tr (f.smulRight v) = f v :=
  trace_exists.choose_spec v f

/-- Compute on an operator factored through a finite-dimensional space. -/
theorem tr_via {I : Type} [Fintype I] (b : Module.Basis I k P) (f : P →ₗ[k] M) (g : M →ₗ[k] P) :
    tr (f ∘ₗ g) = ∑ i, b.coord i (g (f (b i))) := by
  have : f ∘ₗ g = ∑ i, (b.coord i ∘ₗ g).smulRight (f (b i)) := by
    ext x
    rw [LinearMap.sum_apply]
    simpa only [LinearMap.comp_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply,
      map_sum, map_smul] using congrArg f (b.sum_repr (g x)).symm
  rw [this, map_sum]
  simp only [tr_rank_one, LinearMap.comp_apply]

theorem tr_cyclic {f : M →ₗ[k] N} (hf : FiniteRank f) (g : N →ₗ[k] M) :
    tr (f ∘ₗ g) = tr (g ∘ₗ f) := by
  unfold FiniteRank at hf
  let b := Module.finBasis k (LinearMap.range f)
  exact (tr_via b (LinearMap.range f).subtype (f.rangeRestrict ∘ₗ g)).trans
    (tr_via b (g ∘ₗ (LinearMap.range f).subtype) f.rangeRestrict).symm

def charge (A B : M →ₗ[k] M) : k := tr (B ∘ₗ A) - tr (A ∘ₗ B)

theorem charge_congr {A A' B B' : M →ₗ[k] M} (ha : FiniteRank (A - A')) (hb : FiniteRank (B - B')) :
    charge A B = charge A' B' := by
  have a := tr_cyclic ha B
  have b := tr_cyclic hb A'
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, map_sub] at a b
  unfold charge
  rw [sub_eq_sub_iff_sub_eq_sub] at a b
  exact Eq.trans (by simpa using congrArg Neg.neg a) b

def chargeLin (B : M →ₗ[k] M) : (M →ₗ[k] M) →ₗ[k] k where
  toFun A := charge A B
  map_add' A C := by simp only [charge, LinearMap.comp_add, LinearMap.add_comp, map_add]; abel
  map_smul' r A := by simp [charge, LinearMap.smul_comp, LinearMap.comp_smul, mul_sub]

variable {F : Type} [Field F] [Algebra k F]

theorem residue_exists (T : F →ₗ[k] M →ₗ[k] M) (one : T 1 = LinearMap.id)
    (mul : ∀ a b, FiniteRank (T (a*b) - T a ∘ₗ T b)) :
    ∃ r : Ω[F⁄k] →ₗ[k] k, ∀ a b, r (a • KaehlerDifferential.D k F b) = charge (T a) (T b) := by
  let : Module F (F →ₗ[k] k) := {
    smul := fun a w => w ∘ₗ LinearMap.mulRight k a
    one_smul := by intro w; ext b; change w (b*1) = _; rw [mul_one]
    mul_smul := by intro a c w; ext b; change w (b*(a*c)) = w (b*a*c); rw [mul_assoc]
    smul_zero := by intros; rfl
    smul_add := by intros; rfl
    add_smul := by intro a c w; ext b; change w (b*(a+c)) = w (b*a) + w (b*c); rw [mul_add, map_add]
    zero_smul := by intro w; ext b; change w (b*0) = 0; rw [mul_zero, map_zero]
  }
  let : IsScalarTower k F (F →ₗ[k] k) := by
    constructor
    intro c a w
    ext b
    change w (b * (c • a)) = c • w (b * a)
    rw [mul_smul_comm, map_smul]
  let d : Derivation k F (F →ₗ[k] k) := {
    toFun := fun b => chargeLin (T b) ∘ₗ T
    map_add' := by
      intro b c; ext a
      change charge (T a) (T _) = charge (T a) (T _) + charge (T a) (T _)
      simp only [map_add, charge, LinearMap.add_comp, LinearMap.comp_add]
      abel
    map_smul' := by
      intro c b; ext a
      change charge (T a) (T _) = c • charge (T a) (T b)
      simp [charge, LinearMap.smul_comp, LinearMap.comp_smul, mul_sub]
    map_one_eq_zero' := by
      ext a
      change charge (T a) (T 1) = 0
      simp [one, charge]
    leibniz' := by
      intro b c; ext a
      change charge (T a) (T (b*c)) = charge (T (a*b)) (T c) + charge (T (a*c)) (T b)
      have refl A : FiniteRank (A-A : M →ₗ[k] M) := by rw [sub_self]; exact FiniteRank.zero
      rw [charge_congr (refl _) (mul b c), charge_congr (mul a b) (refl _),
        mul_comm a c, charge_congr (mul c a) (refl _)]
      simp only [charge, LinearMap.comp_assoc]; abel
  }
  refine ⟨LinearMap.applyₗ 1 ∘ₗ (d.liftKaehlerDifferential.restrictScalars k), fun a b => ?_⟩
  change (d.liftKaehlerDifferential (a • KaehlerDifferential.D k F b)) 1 = _
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
  change charge (T (1 * a)) (T b) = _
  rw [one_mul]

/-- The data and properties we use of each local ring on an integral projective curve. -/
structure Local (k F : Type) [Field k] [Field F] [Algebra k F] where
  R : Type
  [commRing : CommRing R]
  [algebra : Algebra k R]
  j : R →ₐ[k] F
  inj : Function.Injective j
  den (x : F) : ∃ s : R, s ≠ 0 ∧ j s * x ∈ Set.range j
  fin (s : R) (h : s ≠ 0) : FiniteDimensional k (R ⧸ Ideal.span {s})

attribute [instance] Local.commRing Local.algebra

namespace Local

variable (L : Local k F)

abbrev Q := F ⧸ LinearMap.range L.j.toLinearMap

def q : F →ₗ[k] L.Q := Submodule.mkQ _

theorem q_zero (x : F) : L.q x = 0 ↔ x ∈ Set.range L.j := (Submodule.Quotient.mk_eq_zero _)

def lift : L.Q →ₗ[k] F :=
  (L.q.exists_rightInverse_of_surjective (by simp [q])).choose

theorem lift_spec (x) : L.q (L.lift x) = x :=
  DFunLike.congr_fun ((L.q.exists_rightInverse_of_surjective (by simp [q])).choose_spec) x

/-- Operators on principal parts: choose an arbitrary linear lift,
multiply and then project. -/
def T : F →ₗ[k] L.Q →ₗ[k] L.Q where
  toFun f := L.q ∘ₗ LinearMap.mulLeft k f ∘ₗ L.lift
  map_add' := by intro f g; ext; simp [add_mul]
  map_smul' := by intro c f; ext; simp

theorem T_apply (f : F) (x) : L.T f x = L.q (f * L.lift x) := rfl

theorem T_one : L.T 1 = LinearMap.id := by
  apply LinearMap.ext; intro x
  rw [T_apply, one_mul, lift_spec, LinearMap.id_apply]

theorem T_q (s : L.R) (x : F) :
    L.T (L.j s) (L.q x) = L.q (L.j s * x) := by
  obtain ⟨y, hy⟩ := (L.q_zero (L.lift (L.q x) - x)).mp (by rw [map_sub, lift_spec, sub_self])
  rw [T_apply, ← sub_eq_zero, ← map_sub, ← mul_sub, ← hy, ← map_mul]
  exact (L.q_zero _).mpr ⟨_, rfl⟩

theorem T_mul (s : L.R) (x : F) :
    L.T (L.j s) ∘ₗ L.T x = L.T (L.j s * x) := by
  apply LinearMap.ext; intro y
  rw [LinearMap.comp_apply, T_apply L x, T_q, T_apply, mul_assoc]

theorem ker_T (s : L.R) (h : s ≠ 0) :
    Nonempty ((L.R ⧸ Ideal.span {s}) ≃ₗ[k] LinearMap.ker (L.T (L.j s))) := by
  have ne : L.j s ≠ 0 := (map_ne_zero_iff _ L.inj).mpr h
  let K := LinearMap.ker (L.T (L.j s))
  let f : L.R →ₗ[k] K := LinearMap.codRestrict _
    (L.q ∘ₗ LinearMap.mulLeft k (L.j s)⁻¹ ∘ₗ L.j.toLinearMap) (by
      intro x
      change L.T (L.j s) (L.q ((L.j s)⁻¹ * L.j x)) = 0
      rw [T_q, mul_inv_cancel_left₀ ne]
      exact (L.q_zero _).mpr ⟨_, rfl⟩)
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨y, e⟩ := (L.q_zero (L.j s * L.lift x)).mp (by
      rw [← T_q, lift_spec]; exact x.property)
    refine ⟨y, Subtype.ext ?_⟩
    change L.q ((L.j s)⁻¹ * L.j y) = _
    rw [e, inv_mul_cancel_left₀ ne, lift_spec]
  let I := (Ideal.span {s}).restrictScalars k
  have e : I = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change x ∈ Ideal.span {s} ↔ L.q ((L.j s)⁻¹ * L.j x) = 0
    rw [Ideal.mem_span_singleton, q_zero]
    constructor
    · rintro ⟨y, rfl⟩
      rw [map_mul, inv_mul_cancel_left₀ ne]
      exact ⟨_, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, L.inj (by rw [map_mul, hy, mul_inv_cancel_left₀ ne])⟩
  change Nonempty ((L.R ⧸ I) ≃ₗ[k] _)
  rw [e]
  exact ⟨f.quotKerEquivOfSurjective surj⟩

theorem finite_ker (s : L.R) (h : s ≠ 0) :
    FiniteDimensional k (LinearMap.ker (L.T (L.j s))) := by
  have := L.fin s h
  exact Module.Finite.equiv (L.ker_T s h).some

theorem defect (a b : F) :
    FiniteRank (L.T (a*b) - L.T a ∘ₗ L.T b) := by
  obtain ⟨s, h, t, e⟩ := L.den a
  have := L.finite_ker s h
  apply FiniteRank.of_range_le (W := LinearMap.ker (L.T (L.j s)))
  rw [LinearMap.range_le_ker_iff, LinearMap.comp_sub, T_mul, ← LinearMap.comp_assoc,
    T_mul, ← mul_assoc, ← e, T_mul, sub_self]

def res : Ω[F⁄k] →ₗ[k] k := (residue_exists L.T L.T_one L.defect).choose

end Local

section Family

open Filter
open scoped Classical

variable {I : Type} (L : I → Local k F)
variable (cof : ∀ a : F, ∀ᶠ i in cofinite, a ∈ Set.range (L i).j)

def Parts := Π₀ i, (L i).Q
  deriving AddCommGroup, Module k

def pp (cof : ∀ a : F, ∀ᶠ i in cofinite, a ∈ Set.range (L i).j) : F →ₗ[k] Parts L where
  toFun a := ⟨fun i => (L i).q a, by
    have h : {i | (L i).q a ≠ 0}.Finite :=
      (cof a).mono fun i hi => ((L i).q_zero _).mpr hi
    exact Trunc.mk ⟨h.toFinset.val, fun i =>
      ((em ((L i).q a = 0)).imp id fun hi => h.mem_toFinset.mpr hi).symm⟩⟩
  map_add' a b := DFinsupp.ext fun i => map_add (L i).q a b
  map_smul' c a := DFinsupp.ext fun i => map_smul (L i).q c a

def proj (i : I) : Parts L →ₗ[k] (L i).Q := DFinsupp.lapply i
def inPart (i : I) : (L i).Q →ₗ[k] Parts L := DFinsupp.lsingle (R := k) (M := fun i => (L i).Q) i

def allT (a : F) : Parts L →ₗ[k] Parts L :=
  DFinsupp.mapRange.linearMap fun i => (L i).T a

end Family

end OAI.NumberTheory.Vojta.Geometry.NumericalDimension
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_Numerical
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical equivalence and pseudoeffectivity -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

variable {X : Scheme.{0}}
variable {M N : X.Modules}

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable (π : X ⟶ sp k)
  [IsIntegral X]

/-- Reindex numerical tests. -/
def toTest (c : Curve X) : Geometry.Numerical.Test X :=
  { c with }

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_AlgebraicPoint_TruncatedBoundOfClosedPoints
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Theorem A from the closed-point form -/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

namespace WeilProof

@[expose] def Near {ι : Type*} (f g : ι → ℝ) : Prop := ∃ C : ℝ, ∀ i, |f i - g i| ≤ C

end WeilProof

open WeilProof

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_HorizontalDerivations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal derivations on rational functions

Integrality at ordinary points, logarithmic integrality at infinity,
and specialization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc
open Polynomial
open scoped RatFunc

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

local notation "ι" => algebraMap K[X] K⟮X⟯

/-- Specializes at zero. -/
@[expose]
def SpecZero (z : K⟮X⟯) (a : K) : Prop :=
  ∃ p q : K[X], q.eval 0 = 1 ∧ p.eval 0 = a ∧ z * ι q = ι p

/-- Coefficientwise extension of a derivation to rational functions. -/
structure Horizontal (d : Derivation k K K) (D : Derivation k K⟮X⟯ K⟮X⟯) : Prop where
  const (a : K) : D (algebraMap K K⟮X⟯ a) = algebraMap K K⟮X⟯ (d a)
  var : D RatFunc.X = 0

end OAI.NumberTheory.Vojta.Geometry.Arc
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_LogCanonicalTensors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Module

namespace OAI.NumberTheory.Vojta.Geometry.Arc

/-- Purely function-field input for the arc step. `x` are homogeneous
coordinates on a projective model, with the `B` subfamily cutting out
boundary. `v : α` indexes valuations equipped with local pivots and frames;
we measure sections there. The `good` ones are where we want a concluding
section bound (e.g. codimension-one points). `h` represents a big line bundle
by local coordinates of a rational section. -/
structure Data (k F ι α : Type) [Field k] [Field F] [Algebra k F] where
  x : ι → F
  one : ι
  x_one : x one = 1
  gen : IntermediateField.adjoin k (Set.range x) = ⊤
  B : Set ι
  good : α → Prop
  O : α → ValuationSubring F
  base_mem (v) (a : k) : algebraMap k F a ∈ O v
  cover (R : ValuationSubring F) (hR : ∀ a : k, algebraMap k F a ∈ R) :
    ∃ v, O v = R
  p : α → ι
  xp_ne (v) : x (p v) ≠ 0
  xp_pivot (v i) : x i / x (p v) ∈ O v
  q : α → ι
  q_mem (v) : q v ∈ B
  xq_ne (v) : x (q v) ≠ 0
  xq_pivot (v i) (hi : i ∈ B) : x i / x (q v) ∈ O v
  r : ℕ
  e : α → Basis (Fin r) F (Derivation k F F)
  y : α → Fin r → F
  y_ne (v i) : y v i ≠ 0
  y_mem (v i) : y v i ∈ O v
  y_inv_mem (v i) (h : x (p v) / x (q v) ∈ O v) : (y v i)⁻¹ ∈ O v
  dlog_y (v i j) : e v i (y v j) / y v j = if i = j then 1 else 0
  good_mem (v) (hv : good v) (i) (z : F) (hz : z ∈ O v) : e v i z ∈ O v
  good_boundary (v) (hv : good v) (i) :
    e v i (x (q v) / x (p v)) / (x (q v) / x (p v)) ∈ O v
  h : α → F
  h_ne (v) : h v ≠ 0
  big {s : Set F} (hs : s.Finite) : ∃ (n : ℕ) (c : F), 0 < n ∧ c ≠ 0 ∧
    ∀ v, h v ^ n * c ∈ O v ∧ ∀ z ∈ s, h v ^ n * c * z ∈ O v
  d : ℕ
  t : MultilinearMap F (fun _ : Fin d => Derivation k F F) F
  t_ne : t ≠ 0
  N : ℕ
  t_cost (v) (i : Fin d → Fin r) :
    (h v ^ N)⁻¹ * t (fun j => e v (i j)) ∈ O v

/-- Arc slope bound (purely algebraic). Input as above. Conclusion is
Q-effectivity (after powering, a nonzero section) for
`a * K_log - H` whenever `N * a > d`. -/
def Claim : Prop :=
  ∀ {k F ι α : Type} [Field k] [Field F] [Algebra k F] [CharZero k] [Finite ι]
    (S : Data k F ι α) (a : ℕ) (_ : S.d < S.N * a)
    (b : Basis (Fin S.r) F (Derivation k F F)),
    ∃ (m : ℕ) (c : F), 0 < m ∧ c ≠ 0 ∧
      ∀ v, S.good v → (b.det (S.e v) ^ a / S.h v) ^ m * c ∈ S.O v

end OAI.NumberTheory.Vojta.Geometry.Arc
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_TensorEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor evaluation in extension fields

Independence from the frame used.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

variable {E : Type*} [Field E] [Algebra k E] (φ : F →ₐ[k] E)

def eval (d : Fin S.d → Derivation k E E) (v : α) : E :=
  ∑ i : Fin S.d → Fin S.r, (∏ j, d j (φ (S.y v (i j))) / φ (S.y v (i j))) *
    φ (S.t (fun j => S.e v (i j)))

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_HigherCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The high coefficient barrier

A truncated trajectory with no high coefficients gives an honest
polynomial trajectory, by low-degree defining equations. Thus it is
constant or hits the boundary, by `primitive_constant`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

section Clear
open MvPolynomial
open scoped Polynomial RatFunc

-- Clearing denominators, in a form also compatible with truncated evaluation.
def Clear (f : MvPolynomial ι k) (m : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (P : ι → K[X]) (o : ι) (d : ℕ),
  (∀ i, (P i).natDegree ≤ d) →
  ∃ g : K[X], g.natDegree ≤ m * d ∧
    ∀ (A : Type) [CommRing A] [Algebra k A] (q : K[X] →ₐ[k] A) (s : A) (y : ι → A),
    q (P o) = s → (∀ i, q (P i) = s * y i) → q g = s ^ m * aeval y f

end Clear

open PowerSeries
open scoped Polynomial

/-- Barrier with parameter D. If the coordinate series have only low terms up
to truncation, they either are constant or have a common boundary root. -/
@[expose]
def Barrier (D : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] (H : F →ₐ[k] K⟦X⟧)
    (_ : ∀ z, constantCoeff (H z) = algebraMap F K z)
    (s : K⟦X⟧) (_ : constantCoeff s = 1) (N : ℕ),
    (∀ i j, j ≤ N → N < D * j → coeff j (s * H (S.x i)) = 0) →
    (∀ i j, 0 < j → j ≤ N → coeff j (s * H (S.x i)) = 0) ∨
    ∃ a : K, ∀ i ∈ S.B,
      ∑ j ∈ Finset.range (N+1), coeff j (s * H (S.x i)) * a ^ j = 0

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_FiltrationCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arc tests and cheap filtrations: statement

Algebraic heart of the ordinary-arc argument replacing the cotangent positivity
input [L §5]. Internal lemma, in terms of arc coordinates and local substitutions.
-/

section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration

open MvPolynomial

noncomputable section

variable {F : Type} [Field F] {V : Type}

abbrev Poly (N r : ℕ) (F : Type) [Field F] := MvPolynomial (Fin N × Fin r) F

def wt {N r : ℕ} (a : Fin N × Fin r) : ℕ := a.1.val + 1

/-- Basic height budget, effective and cofinal. -/
structure Budget (O : V → ValuationSubring F) (h : V → F) : Prop where
  ne (v) : h v ≠ 0
  integral (v) : h v ∈ O v
  big (x : F) : ∃ (e : ℕ) (c : F), c ≠ 0 ∧
    ∀ v, h v ^ e * c ∈ O v ∧ h v ^ e * c * x ∈ O v

/-- Arc test of length `N` and rank `r`.
Arc variables are indexed by `(ℓ,i)` with weight ℓ+1; `coords` are series to order
`N` included (entries past that unused). `D` controls shortness: high order means
order n with D n > N. The expansion from global to local variables `images` must
be homogeneous with linear part (on each level) triangular with constant diagonal
data (`diag` does not depend on level). Locally one can choose a boundary coordinate
with nonzero constant term, integral after division by this term. -/
structure Test (O : V → ValuationSubring F) (h : V → F) (N r D : ℕ)
    (diag : V → Fin r → F) where
  images : V → Fin N × Fin r → Poly N r F
  images_hom (v a) : IsWeightedHomogeneous wt (images v a) (wt a)
  images_tri (v ℓ i j) (hji : j < i) : (images v (ℓ, i)).coeff (Finsupp.single (ℓ, j) 1) = 0
  images_diag (v ℓ i) : (images v (ℓ, i)).coeff (Finsupp.single (ℓ, i) 1) = diag v i
  ι : Type
  boundary : Set ι
  coords : ι → ℕ → Poly N r F
  coords_hom (i n) (hn : n ≤ N) : IsWeightedHomogeneous wt (coords i n) n
  generates (A : Subalgebra F (Poly N r F))
    (gen : ∀ i n, n ≤ N → coords i n ∈ A) (a) : X a ∈ A
  coords_cost (i n) (hn : n ≤ N) (v d) :
    h v * (aeval (images v) (coords i n)).coeff d ∈ O v
  coords_local (v) : ∃ i ∈ boundary, ∃ b : F, b ≠ 0 ∧ coords i 0 = C b ∧
    ∀ n ≤ N, ∀ d, (aeval (images v) (coords i n)).coeff d / b ∈ O v
  /-- Any nonzero specialization with high coefficients all zero has a
  simultaneous zero of the boundary coordinates (including basepoint zeros). -/
  arc (E : Type) [Field E] [IsAlgClosed E] [Algebra F E] (x : Fin N × Fin r → E)
      (hx : x ≠ 0) (high : ∀ i n, n ≤ N → N < D * n → aeval x (coords i n) = 0) :
    ∃ t : E, ∀ i ∈ boundary, ∑ n ∈ Finset.range (N+1), aeval x (coords i n) * t ^ n = 0

/-- Tests of every length force non-negativity of determinant up to arbitrarily
small height cost (`1/k`, in denominator-cleared form). -/
def FiltrationDeterminantBound : Prop :=
  ∀ {F V : Type} [Field F] (O : V → ValuationSubring F) (h : V → F), Budget O h →
  ∀ (r D : ℕ) (diag : V → Fin r → F),
  (∀ N : ℕ, 0 < N → Nonempty (Test O h N r D diag)) →
  ∀ k : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ c : F, c ≠ 0 ∧
    ∀ v, (h v * (∏ i, diag v i)^k)^m * c ∈ O v

end
end OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_Flow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal flows with free inputs

Given a family of vector fields and input series, form the unique
trajectory determined by the ODE `Flow.deriv`. We prove multiplicativity
without hypotheses of involutivity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Flow
open PowerSeries

variable {k F R I : Type} [Field k] [Field F] [Algebra k F]
  [CommRing R] [Algebra F R] [Fintype I]
  (D : I → Derivation k F F) (u : I → R⟦X⟧)

-- The (n+1)-st coefficient is determined by the n-th coefficient
-- of the RHS of the ODE.
def coeffs : ℕ → F → R
  | 0, z => algebraMap F R z
  | n + 1, z =>
      (∑ i, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff p.1 (u i) * (if p.2 ≤ n then coeffs p.2 (D i z) else 0)) *
        algebraMap F R ((n : F) + 1)⁻¹
termination_by n _ => n

def f (z : F) : R⟦X⟧ := mk (fun n => coeffs D u n z)

lemma f_zero (z : F) : coeff 0 (f D u z) = algebraMap F R z := by
  rw [f, coeff_mk, coeffs]

variable [CharZero F]

lemma coeff_shift (F : Type) [Field F] [CharZero F] [Algebra F R]
    (n : ℕ) (x : R⟦X⟧) :
    coeff (n + 1) x = coeff n (d⁄dX R x) * algebraMap F R ((n : F) + 1)⁻¹ := by
  have hn : (n : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h := congrArg (algebraMap F R) (mul_inv_cancel₀ hn)
  rw [map_mul, map_add, map_one, map_natCast] at h
  rw [coeff_derivative, mul_assoc, h, mul_one]

end OAI.NumberTheory.Vojta.Geometry.Arc.Flow
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_UniversalJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Universal distribution jets and substitution images

We use the convention that level is zero-indexed (weight = level + 1),
and slots on each level are given first by the scale (index 0), then
by the distribution. `traj` gives coordinate trajectories.

In an adapted local basis, `image` gives the substitution in local
jet variables. We prove weighted homogeneity and triangularity on
linear parts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Jet
open HeightFiltration PowerSeries
open MvPolynomial (IsWeightedHomogeneous aeval)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero F] {r : ℕ}

section
variable (F : Type) [Field F] (N : ℕ)

def slot (i : Fin (r + 1)) : (Poly N (r + 1) F)⟦X⟧ :=
  mk fun n => if h : n < N then MvPolynomial.X (⟨n, h⟩, i) else 0

def input (i : Fin r) := slot F N i.succ

def scale (r : ℕ) : (Poly N (r + 1) F)⟦X⟧ := 1 + X * slot F N 0

end

end OAI.NumberTheory.Vojta.Geometry.Arc.Jet
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_ArcTests
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building arc tests

Any distribution with adapted local frames gives arc tests of every
length and hence pseudo-effectivity of the determinant.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

open HeightFiltration Jet PowerSeries
open MvPolynomial (aeval)

variable {r : ℕ} [CharZero F]

/-- Integral relative to the local log frame. -/
@[expose]
def Regular (v : α) (d : Derivation k F F) : Prop :=
  ∀ i, (S.e v).repr d i ∈ S.O v

abbrev V := {v // S.good v}
abbrev O' (v : S.V) := S.O v.val

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_HeightFiltration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height filtration for ordinary arcs

Ordinary arcs and a harmonic-series determinant bound provide an elementary
replacement of the cotangent positivity input in [L]. Here we prove the key
filtration estimate (`vector`) for one arc test.

## Ordinary boundedness

Each fixed polynomial (after multiplication by a nonzero scalar) becomes integral
in local variables after allowing some power of `h`, uniform at all valuations.
This follows from the generators condition.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
open MvPolynomial

variable {F V : Type} [Field F]
variable {O : V → ValuationSubring F} {h : V → F}
variable {N r D : ℕ} {diag : V → Fin r → F}
namespace Test
variable (T : Test O h N r D diag)

/-- The local model: polynomials integral after substitution. -/
def lattice (v : V) : Subring (Poly N r F) :=
  Subring.comap (aeval (T.images v)).toRingHom
    (MvPolynomial.map (O v).subtype).range

lemma c_mem {v : V} {x : F} (hx : x ∈ O v) : C x ∈ T.lattice v := by
  change aeval (T.images v) (C x) ∈ Set.range (MvPolynomial.map (O v).subtype)
  exact ⟨C ⟨x, hx⟩, by rw [map_C, aeval_C]; rfl⟩

def Bounded (p : Poly N r F) : Prop :=
  ∃ (e : ℕ) (c : F), c ≠ 0 ∧ ∀ v,
    h v ^ e * c ∈ O v ∧ C (h v ^ e * c) * p ∈ T.lattice v

lemma uniformlyBounded (s : Finset (Poly N r F)) (hs : ∀ p ∈ s, T.Bounded p) :
    ∃ (e : ℕ) (c : F), c ≠ 0 ∧ ∀ v,
      h v ^ e * c ∈ O v ∧ ∀ p ∈ s, C (h v ^ e * c) * p ∈ T.lattice v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, one_ne_zero, fun v => ⟨by simp, by simp⟩⟩
  | @insert p s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨a, c, nc, hc⟩ := hs.1
    obtain ⟨b, d, nd, hd⟩ := ih hs.2
    refine ⟨a+b, c*d, mul_ne_zero nc nd, fun v => ?_⟩
    rw [pow_add, mul_mul_mul_comm, map_mul, Finset.forall_mem_insert]
    refine ⟨mul_mem (hc v).1 (hd v).1, ?_, ?_⟩
    · rw [mul_comm (C _), mul_assoc]
      exact mul_mem (T.c_mem (hd v).1) (hc v).2
    · intro q hq
      rw [mul_assoc]
      exact mul_mem (T.c_mem (hc v).1) ((hd v).2 q hq)

variable (B : Budget O h)

include B in
lemma bounded_c (x : F) : T.Bounded (C x) := by
  obtain ⟨e, c, hc, hx⟩ := B.big x
  refine ⟨e, c, hc, fun v => ⟨(hx v).1, ?_⟩⟩
  rw [← map_mul]
  exact T.c_mem (hx v).2

def boundedAlgebra (B : Budget O h) : Subalgebra F (Poly N r F) where
  carrier := {p | T.Bounded p}
  one_mem' := by change T.Bounded _; simpa only [map_one] using T.bounded_c B 1
  zero_mem' := by change T.Bounded _; simpa only [map_zero] using T.bounded_c B 0
  algebraMap_mem' x := T.bounded_c B x
  add_mem' {x y} hx hy := by
    classical
    obtain ⟨e, c, hc, H⟩ := T.uniformlyBounded {x, y} (by simpa using And.intro hx hy)
    refine ⟨e, c, hc, fun v => ⟨(H v).1, ?_⟩⟩
    rw [mul_add]
    exact add_mem ((H v).2 _ (by simp)) ((H v).2 _ (by simp))
  mul_mem' := by
    rintro x y ⟨a, c, hc, hx⟩ ⟨b, d, hd, hy⟩
    refine ⟨a+b, c*d, mul_ne_zero hc hd, fun v => ?_⟩
    rw [pow_add, mul_mul_mul_comm, map_mul, mul_mul_mul_comm (C _)]
    exact ⟨mul_mem (hx v).1 (hy v).1, mul_mem (hx v).2 (hy v).2⟩

/-!
## Cutting the arc cone

On each graded component we must find just **one** positive-weight function, not
identically zero, of low cost per unit weight. High arc coefficients qualify. If
they all vanish on the component, take a common geometric root of the boundary
coordinates. Positive powers of the reciprocal of the root are integral everywhere.
Project and clear denominators, then use the root recurrence to see we get elements of
unbounded weights at bounded cost.

"Integral" here means for the local structures obtained by our substitutions (or their
images in the quotient); the informal claim about the powers is made precise directly by
the projection argument and doesn't need a notion of extended local structure on field
extensions or normalizations. Importantly, the root argument works for a root which is a
basepoint (all coordinates vanish), too.
-/

attribute [local instance] MvPolynomial.weightedGradedAlgebra

local notation "R" => Poly N r F
local notation "H" => weightedHomogeneousSubmodule F (wt (N := N) (r := r))

/-!
## Height filtration for ordinary arcs

The graded Noetherian step. Given any proper subspace of weight `n`, find a new
vector with a representative, modulo the subspace, integral in local variables
at cost `O(n/N) + O_N(1)` powers of `h`. Indeed, the same holds for a subspace
containing the weight-`n` part of a specified homogeneous ideal I — with proof by
descending induction on I. When I is prime cut using the cheap p from the previous
section; multiplication by p can be iterated at low cost per weight.
-/

local notation "G" => D+1

def Enough (I : Ideal R) (n b : ℕ) : Prop :=
  ∀ U : Submodule F R, (∀ x ∈ H n, x ∈ I → x ∈ U) → ¬ H n ≤ U →
    ∃ p ∈ H n, p ∉ U ∧
      ∃ e, N*e ≤ (G)*n + b ∧
        ∀ v, ∃ q ∈ H n, q-p ∈ U ∧ C (h v ^ e) * q ∈ T.lattice v

end Test
end OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_DeterminantBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
open MvPolynomial

variable {F V : Type} [Field F]
variable {O : V → ValuationSubring F} {h : V → F}
variable {N r D : ℕ} {diag : V → Fin r → F}
namespace Test
variable (T : Test O h N r D diag)

/-! ## Multilinear completion -/

/-! ## Triangular determinant under substitution -/

local notation "A" => Fin N × Fin r
local notation "Exp" => (A) →₀ ℕ
local notation "R" => Poly N r F

-- Use a second weight; variable images can only move strictly upwards (away
-- from the diagonal).
def pot : Exp →+ ℕ := Finsupp.weight fun a : A => r + a.2.val

structure Tri (p : R) (d : Exp) (x : F) : Prop where
  lead : p.coeff d = x
  up (i : Exp) (h : p.coeff i ≠ 0) : i = d ∨ pot d < pot i

variable (v : V)

abbrev Mons (N r n : ℕ) := {d : Fin N × Fin r →₀ ℕ // Finsupp.weight wt d = n}
variable {n : ℕ}
local notation "M" => Mons N r n

noncomputable instance instFintypeMons : Fintype M :=
  (Finsupp.finite_of_nat_weight_eq wt (fun _ => Nat.succ_ne_zero _) n).fintype

-- Row conventions.
def mat (n : ℕ) : Matrix (Mons N r n) (Mons N r n) F :=
  Matrix.of fun i j => (aeval (T.images v) (monomial i.1 (1 : F))).coeff j.1

def coeffsMat (x : M → R) : Matrix M M F := Matrix.of fun i j => (x i).coeff j.1

/-! ## Exponent count -/

/-- Sum of exponents in weight-n monomials, for any variable of given weight. -/
def count (N r n k : ℕ) : ℕ :=
  Nat.card { z : ℕ × (Fin N × Fin r →₀ ℕ) //
      (z.1 + 1) * k + Finsupp.weight wt z.2 = n }

def gain (N r n : ℕ) : ℕ := ∑ i : Fin N, count N r n (i.val+1)

end Test
open Test

end OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_Effectivity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effectivity calculus

We work multiplicatively on costs indexed by the good valuations.
`Eff` means effectiveness up to powering; `Pseudo` means the same
after allotting arbitrarily small positive height budget.
Here we also apply the cheap determinant theorem.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

open HeightFiltration

abbrev Cost := S.V → F

def height : S.Cost := fun v => S.h v.val

def Eff (f : S.Cost) : Prop :=
  ∃ (n : ℕ) (c : F), 0 < n ∧ c ≠ 0 ∧ ∀ v, f v ^ n * c ∈ S.O' v

def Pseudo (f : S.Cost) : Prop :=
  ∀ k : ℕ, S.Eff (S.height * f ^ k)

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_TensorInvariants
attribute [-instance] _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An invariant-theory input to the slope arguments

We will prove that a nonzero multilinear form over a field of characteristic
zero gives rise to a `Certificate`. Informally: after choosing full flags on
the factor spaces (`basis`), one can contract tensor copies of the multilinear
form to obtain a nonzero scalar with an equivariance law under changes of the
bases preserving these flags. We expose the resulting inequalities under any
nonarchimedean absolute value and any valuation ring.

`TensorPrinciple` is the goal used by the slope arguments. The additional
`triangulate` goal is a basic linear-algebra convenience to apply a certificate
under valuations.
-/

section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Module

variable {K : Type} [Field K]

/-- When `e` is a basis and `b` is a tuple, `Upper e b` says the change of
basis matrix is upper triangular: `b j` belongs to the span of `e k` with `k ≤ j`. -/
def Upper {n : ℕ} {E : Type} [AddCommGroup E] [Module K E] (e : Basis (Fin n) K E)
    (b : Fin n → E) : Prop :=
  ∀ j k, j < k → e.repr (b j) k = 0

structure Certificate {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    (n : ι → ℕ) (t : MultilinearMap K E K) where
  basis (i : ι) : Basis (Fin (n i)) K (E i)
  w (i : ι) : Fin (n i) → ℕ
  m : ℕ
  m_pos : 0 < m
  w_mono (i : ι) : Monotone (w i)
  w_sum (i : ι) : ∑ j, w i j = m
  q : K
  q_ne : q ≠ 0
  mem (O : ValuationSubring K)
    (b : ∀ i, Basis (Fin (n i)) K (E i))
    (_ : ∀ i, Upper (basis i) (b i))
    (c : K)
    (_ : ∀ j : ∀ i, Fin (n i), c * t (fun i => b i (j i)) ∈ O) :
    c^m * q * ∏ i, ∏ j, ((basis i).repr (b i j) j)^w i j ∈ O
  le (v : AbsoluteValue K ℝ) (_ : IsNonarchimedean v)
    (b : ∀ i, Basis (Fin (n i)) K (E i))
    (_ : ∀ i, Upper (basis i) (b i))
    (d : ∀ i, Fin (n i) → ℝ)
    (c : ℝ)
    (_ : ∀ j : ∀ i, Fin (n i), v (t (fun i => b i (j i))) ≤ c * ∏ i, d i (j i)) :
    v q * ∏ i, ∏ j, v ((basis i).repr (b i j) j)^w i j ≤
      c^m * ∏ i, ∏ j, (d i j)^w i j

structure TensorPrinciple : Prop where
  exists_cert {K ι : Type} [Field K] [CharZero K] [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)]
    (n : ι → ℕ) (hdim : ∀ i, finrank K (E i) = n i)
    {t : MultilinearMap K E K} (ht : t ≠ 0) :
    Nonempty (Certificate n t)
  triangulate {K : Type} [Field K]
    {n : ℕ} {E : Type} [AddCommGroup E] [Module K E]
    (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O)

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Arc_EffectivityTheorem
attribute [-instance] _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concluding the arc argument

Combine positivity for prefixes with tensor weights.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

open InvariantTheory HeightFiltration

abbrev Frame := Basis (Fin S.r) F (Derivation k F F)

-- Adapt a generic full flag to local lattices.
structure Adapted (b : S.Frame) where
  c : S.V → S.Frame
  upper v : Upper b (c v)
  reg v i : S.Regular v.val (c v i)
  inv v i j : (c v).repr (S.e v.val i) j ∈ S.O' v

def det (b : S.Frame) : S.Cost := fun v => b.det (S.e v.val)

namespace Adapted

variable {S} {b : S.Frame} (C : S.Adapted b)

def diag (j : Fin S.r) : S.Cost := fun v => b.repr (C.c v j) j

end Adapted

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LogDifferential_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logarithmic differentials over a valued field

Definitions and statement of the isometry and residue lemmas. Used to
control loss in local Jacobian inequalities when passing between fields
in the proof of Theorem A.

All valuations here may have arbitrary rank and value group; we only need
that they are trivial on the ground field of characteristic zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

/-- Logarithmic differential, extended by zero at zero. -/
def dlog (x : K) : Ω[K⁄k] := x⁻¹ • KaehlerDifferential.D k K x

/-- Lattice of logarithmic differentials (no finite generation implied). -/
def logLattice (O : ValuationSubring K) : Submodule O Ω[K⁄k] :=
  Submodule.span O (Set.range (dlog k))

@[simp] lemma dlog_zero : dlog k (0 : K) = 0 := by simp [dlog]
@[simp] lemma dlog_one : dlog k (1 : K) = 0 := by simp [dlog]

lemma self_smul_dlog (x : K) : x • dlog k x = KaehlerDifferential.D k K x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [dlog, smul_smul, mul_inv_cancel₀ hx, one_smul]

lemma map_dlog (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    (x : K) :
    KaehlerDifferential.map k k K L (dlog k x) = dlog k (algebraMap K L x) := by
  unfold dlog
  rw [map_smul, KaehlerDifferential.map_D, ← map_inv₀, IsScalarTower.algebraMap_smul]

lemma span_dlog : Submodule.span K (Set.range (dlog k (K := K))) = ⊤ := by
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  rw [← self_smul_dlog]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/--
Two basic lemmas on the log lattice: isometry on passing to a subfield,
and valuative residues. The valuation is assumed trivial on the
characteristic-zero base field.
-/
structure DlogIsometry : Prop where
  /-- If an integral log differential comes from a subfield (up to
  extension of scalars), then it is an integral combination of dlogs of
  elements of the subfield. -/
  restrict (k E : Type) {K : Type} [Field k] [CharZero k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k O)
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span O (Set.range (fun x => dlog k (algebraMap E K x)))

  /-- For an additive map out of the value group into any residue extension,
  applying this map is consistent with all integral dlog relations. -/
  residue (k : Type) {K κ : Type} [Field k] [CharZero k] [Field K] [Field κ]
    [Algebra k K] (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (red : O →+* κ) [IsLocalHom red]
    (ord : K → κ)
    (hz : ∀ x, x ∈ O → x⁻¹ ∈ O → ord x = 0)
    (hm : ∀ x y : K, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y)
    {ι : Type} (s : Finset ι) (a : ι → O) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_HeightCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic Jacobian estimate in bounded degree

The milestone `BoundedDegreeJacobianBound` is stated in terms of function fields; this allows its
proof, using a valuation-wise limit (variant) and a tensor norm over conjugates
(as in [CV]), to be developed independently of the scheme layer.

* The values `J` are logarithmic Jacobians relative to one reference
  determinant.  At a place, choose any one among a fixed finite list of
  these logarithmic Jacobians. We bound the weighted sum of logarithms.
* For the chosen chart only, a penalty is charged if one of the coordinate
  functions is not a unit at a finite place. Regardless of how many
  coordinates are nonunits, the cost is one step `log p / e`, so the cost
  times the local weight is log norm divided by field degree.
* Evaluation on specializing `K` is expressed by `IsEval`, equivalently
  evaluation into the ultraproduct field together with choices of
  representatives. Thus any fixed finite list of nonzero elements of `K`
  eventually specializes to nonzero elements.
* The scale `H` tends to infinity. The fields are allowed to change,
  of bounded degree. The discriminant term has exactly the normalization
  of Theorem A of Main (and `logDiscr`).

This asymptotic Jacobian estimate will be used on a finite system of log
charts to give a proof of Theorem A.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module Filter OAI.NumberTheory.Transcendence.Arith

structure IsEval {ι K : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
    (u : Ultrafilter ι) (eval : K → ∀ i, F i) : Prop where
  zero : ∀ᶠ i in u, eval 0 i = 0
  one : ∀ᶠ i in u, eval 1 i = 1
  add (x y : K) : ∀ᶠ i in u, eval (x + y) i = eval x i + eval y i
  mul (x y : K) : ∀ᶠ i in u, eval (x * y) i = eval x i * eval y i

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_AdelicUpperBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upper bound for adelic height by discriminant plus truncated counting

Given equipped frame atlas, specializing along a generic sequence of
points, with the number field arithmetic Jacobian theorem (`BoundedDegreeJacobianBound`).
-/

section
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge


def maxCharge : Option Nat.Primes → ℝ
  | none => 0
  | some p => Real.log p.val

open Function

open TopologicalSpace

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_ConjugateSequences
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packing up the conjugate sequences

`Witness` specifies an enlargement E of the function field K,
inside an ultraproduct of number fields N, with marker `t`.
A finite group acts; on its invariant field, evaluation lands
in the ultraproduct of rational fields.
-/

section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Filter

/-- Given the values of some functions and all their conjugates, test
these and the differences. -/
def tests {G I K : Type} [Sub K] (x : G → I → K) :
    G × I ⊕ G × G × I → K
  | .inl (g, j) => x g j
  | .inr (g, h, j) => x g j - x h j

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_ConjugateTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor norm over conjugates

A basis of Ω on a copy of K gives a nonzero alternating form `s`
on derivations (extend them and take the determinant of values on
the basis). Tensor norm down to the invariant field by multiplying
conjugate forms, and symmetrize by summing over the group so the
result takes values in the invariant field.

The output `exists_tensor` gives a nonzero multilinear map compatible
with all bounds from log charts, allowing a different chart on each
conjugate copy for local estimates. It takes as input any data of
fields and group action; applications to arithmetic limits follow later.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module

variable {L E I : Type} [Field L] [CharZero L] [Field E] [CharZero E]
  [Algebra L E] [FiniteDimensional L E] [Fintype I] [DecidableEq I]

variable {K : Type} [Field K] [CharZero K]

variable {G : Type} [Group G] [Fintype G] [MulSemiringAction G E]

section Trace

variable (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))

/-- The algebra endomorphism from a group element. -/
@[expose] def conjugate (g : G) : E →ₐ[L] E where
  __ := MulSemiringAction.toRingHom G E g
  commutes' x := (fixed _).mpr ⟨x, rfl⟩ g

end Trace

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_GaloisUltraproduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois action on ultraproducts

For an indexed family N of bounded-degree normal number fields,
there's a finite group acting on the ultraproduct such that:

* every element acts by a sequence of conjugations;
* invariants come from the ultraproduct of ℚ;
* likewise for intermediate invariants (fixed field of those g
  acting trivially on a given ultraproduct of subfields).

Also record the bound on the degree of a normal closure
that we will use to obtain N in the first place.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Module

section Closure

open IntermediateField

variable (F : Type) [Field F] [NumberField F]

structure Closure where
  N : Type
  [field : Field N]
  [nf : NumberField N]
  [galois : IsGalois ℚ N]
  emb : F →+* N
  bound : finrank ℚ N ≤ finrank ℚ F ^ finrank ℚ F

attribute [instance] Closure.field Closure.nf Closure.galois

end Closure

variable {ι : Type} (u : Ultrafilter ι) (N : ι → Type)
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]
local notation "U" => Ultrafield u N

structure Symmetry where
  G : Type
  [group : Group G]
  [fin : Fintype G]
  [act : MulSemiringAction G U]
  rep : G → ∀ i, N i →+* N i
  smul_mk (g : G) (x) : g • (Ultrafield.mk x : U) = Ultrafield.mk (fun i => rep g i (x i))
  inv {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)] (e : ∀ i, F i →+* N i)
    (x : U) :
    (∀ g : G, (∀ a : Ultrafield u F, g • Ultrafield.map e a = Ultrafield.map e a) → g • x = x) →
    x ∈ Set.range (Ultrafield.map e)

attribute [instance] Symmetry.group Symmetry.fin Symmetry.act

noncomputable section

abbrev galPi := ∀ i, N i ≃ₐ[ℚ] N i
local notation "P" => galPi N

def pointwise (f : P) : U →+* U :=
  Ultrafield.map fun i => (f i).toAlgHom.toRingHom

def hom : P →* (U ≃+* U) :=
  letI : MulSemiringAction P U := {
    smul := fun f => pointwise u N f
    one_smul := by
      rintro x
      obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
      change pointwise _ _ 1 _ = _
      rw [pointwise, Ultrafield.map_mk]
      rfl
    mul_smul := by
      intro f g x
      obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
      change pointwise u N _ _ = pointwise u N f (pointwise u N g _)
      simp only [pointwise, Ultrafield.map_mk]
      rfl
    smul_zero := fun f => map_zero (pointwise u N f)
    smul_add := fun f => map_add (pointwise u N f)
    smul_one := fun f => map_one (pointwise u N f)
    smul_mul := fun f => map_mul (pointwise u N f)
  }
  MulSemiringAction.toRingAut P _

end

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_AdelicMetric
attribute [-instance] _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic slope formalism

Definitions for the foliation/slope argument toward A.
Here "adelic" is entirely nonarchimedean, real valued. In application
the field and its absolute values will come from a limit.
-/

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

/-- A field with an integral product formula, given by absolute values parameterized
by a measure space. All local absolute values are nonarchimedean. We assume countability
of the field or completeness of the sigma-algebra in the strong sense that *every*
set is measurable, as a convenient sufficient condition for measurability results.
-/
structure GloballyValuedField (K : Type) [Field K] (V : Type) [MeasurableSpace V] where
  μ : Measure V
  abs : V → AbsoluteValue K ℝ
  nonarch (v) : IsNonarchimedean (abs v)
  integrable (x : K) : Integrable (fun v => Real.log (abs v x)) μ
  prod_eq (x : K) : ∫ v, Real.log (abs v x) ∂μ = 0
  small : Countable K ∨ ∀ s : Set V, MeasurableSet s

variable {K : Type} [Field K]

/-- Ultrametric seminorm. -/
structure UltrametricSeminorm (v : AbsoluteValue K ℝ) (E : Type) [AddCommGroup E] [Module K E] where
  toFun : E → ℝ
  nonneg' (x) : 0 ≤ toFun x
  add_le' (x y) : toFun (x+y) ≤ max (toFun x) (toFun y)
  smul' (a : K) (x) : toFun (a • x) = v a * toFun x

namespace UltrametricSeminorm

variable {v : AbsoluteValue K ℝ} {E : Type} [AddCommGroup E] [Module K E]

instance instFunLikeReal : FunLike (UltrametricSeminorm v E) E ℝ where
  coe := toFun
  coe_injective := by rintro ⟨_⟩ ⟨_⟩ h; cases h; rfl

@[ext]
lemma ext (p q : UltrametricSeminorm v E) (h : ∀ x, p x = q x) : p = q := DFunLike.ext p q h

lemma nonneg (p : UltrametricSeminorm v E) (x) : 0 ≤ p x := p.nonneg' x

lemma add_le (p : UltrametricSeminorm v E) (x y) : p (x+y) ≤ max (p x) (p y) := p.add_le' ..

lemma smul (p : UltrametricSeminorm v E) (a : K) (x) : p (a • x) = v a * p x := p.smul' ..

@[simp]
lemma zero (p : UltrametricSeminorm v E) : p 0 = 0 := by simpa using p.smul 0 0

def comp {F : Type} [AddCommGroup F] [Module K F] (p : UltrametricSeminorm v E) (f : F →ₗ[K] E) : UltrametricSeminorm v F where
  toFun x := p (f x)
  nonneg' _ := p.nonneg _
  add_le' _ _ := by rw [map_add]; apply p.add_le
  smul' _ _ := by rw [map_smul]; apply p.smul

/-- Determinant seminorm, on a top wedge of vectors.
For a basis `x`, the infimum is over all wedge presentations.
The `0`-dimensional determinant of the empty tuple has norm `1`.
Only intended with finite-dimensional `E`, index set of cardinality `finrank K E`. -/
def det {ι : Type} [Fintype ι] (p : UltrametricSeminorm v E) (x : ι → E) : ℝ := by
  classical
  exact ⨅ b : Basis ι K E, v (b.det x) * ∏ i, p (b i)

/-- Nondegeneracy, i.e. being bounded below by positive multiples of linear forms. -/
def Nondegenerate (p : UltrametricSeminorm v E) : Prop :=
  ∀ f : E →ₗ[K] K, ∃ C : ℝ, ∀ x, v (f x) ≤ C * p x

end UltrametricSeminorm

variable {V : Type} [MeasurableSpace V]

/-- A family of local seminorms. -/
def AdelicMetric (G : GloballyValuedField K V) (E : Type) [AddCommGroup E] [Module K E] :=
  ∀ v : V, UltrametricSeminorm (G.abs v) E

namespace AdelicMetric

variable {G : GloballyValuedField K V} {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]

-- No FunLike; application works by unfolding.

/-- Adelic admissibility for metrics on finite-dimensional spaces.
Says the seminorm is measurable and bounded adelically with bounded inverse. -/
structure Good (m : AdelicMetric G E) : Prop where
  measurable (x : E) : AEMeasurable (fun v => m v x) G.μ
  bounded (x : E) : ∃ g : V → ℝ, Integrable g G.μ ∧ ∀ᵐ v ∂G.μ, m v x ≤ Real.exp (g v)
  lower (f : E →ₗ[K] K) : ∃ g : V → ℝ, Integrable g G.μ ∧
    ∀ᵐ v ∂G.μ, ∀ x, G.abs v (f x) ≤ Real.exp (g v) * m v x

def comp (m : AdelicMetric G E) (f : F →ₗ[K] E) : AdelicMetric G F := fun v => (m v).comp f

def sub (m : AdelicMetric G E) (S : Submodule K E) : AdelicMetric G S := m.comp S.subtype

variable [FiniteDimensional K E]

/-- Adelic degree: minus log volume-cost of a basis. -/
def deg (m : AdelicMetric G E) : ℝ :=
  - ∫ v, Real.log ((m v).det (finBasis K E)) ∂G.μ

/-- Upper bound for all subspace slopes. -/
def MaxLE (m : AdelicMetric G E) (r : ℝ) : Prop :=
  ∀ S : Submodule K E, (m.sub S).deg ≤ r * finrank K S

/-- Lower bound for all quotient slopes. -/
def MinGE (m : AdelicMetric G E) (r : ℝ) : Prop :=
  ∀ S : Submodule K E, r * ((finrank K E : ℝ) - finrank K S) ≤ m.deg - (m.sub S).deg

end AdelicMetric
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_JacobianControl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jacobian control on GloballyValuedFields

The arithmetic ultralimit will satisfy `GloballyValuedField.LogJac`. Roughly this says that
on finite-type purely transcendental subfields, the determinant heights of tuples of
differentials dlog y (with an independent chart at each place)
are bounded above by the corresponding reduced boundary counts.
In this GloballyValuedField normalization these counts are integrals of a step weight τ,
zero e.g. in the Archimedean region in the intended application.
-/

section
noncomputable section

open MeasureTheory Module

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {K V : Type} [Field K] [MeasurableSpace V]

/-- Primitive step data for counting costs. τ = 0 also signals no charge. -/
structure Steps (G : GloballyValuedField K V) (τ : V → ℝ) : Prop where
  meas : AEMeasurable τ G.μ
  nonneg : ∀ᵐ v ∂G.μ, 0 ≤ τ v
  discrete : ∀ᵐ v ∂G.μ, ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ τ v ≤ Real.log (G.abs v x)

def logJacAt (G : GloballyValuedField K V) (τ : V → ℝ)
    {k : Type} [Field k] [Algebra k K] {E : IntermediateField k K}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι E Ω[E⁄k])
    (y : ι → E) (v : V) : ℝ :=
  Real.log (G.abs v (b.det (fun i => dlog k (y i)) : K)) -
    if (∀ i, G.abs v (y i : K) = 1) then 0 else τ v

/-- Archimedean-free GloballyValuedField Jacobian inequality after dividing by a scale. -/
def LogJac (G : GloballyValuedField K V) (k : Type) [Field k] [Algebra k K] (τ : V → ℝ) : Prop :=
  ∀ (E : IntermediateField k K) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → E),
    AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ →
    ∀ (b : Basis ι E Ω[E⁄k]) (α : Type) [Fintype α] [Nonempty α]
    (y : α → ι → E),
    (∀ a i, y a i ≠ 0) →
    (∀ a, b.det (fun i => dlog k (y a i)) ≠ 0) →
    ∫ v, (⨆ a, G.logJacAt τ b (y a) v) ∂G.μ ≤ 0

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticLimit_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Limiting globally valued field of rational and algebraic sequences

For countably many algebraic sequences of height `O(h)` as `h → ∞`, we use the product formula
(at every stage) normalized by `h` as a limiting product formula on the field of sequences.
See the construction in the subsequent files of this directory.

To preserve the reduced boundary term, we also record a step size `τ` measuring the
log-price of one prime. On a subfield of rational sequences the resulting GloballyValuedField will satisfy
`LogJac` by the Jacobian estimate.
-/

section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {ι F K : Type} [Field F] [Field K]

namespace ArithmeticLimit

/-- Density domination along the ultrafilter. -/
def Controlled (u : Ultrafilter ι) {α : ι → Type} (ρ c : (Σ i, α i) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in u, ∀ x, |c ⟨i, x⟩| ≤ C * ρ ⟨i, x⟩

/-- Restricted GloballyValuedField on a subfield. -/
def restrict {V : Type} [MeasurableSpace V] (G : GloballyValuedField F V) (σ : K →+* F) :
    GloballyValuedField K V where
  μ := G.μ
  abs v := (G.abs v).comp σ.injective
  nonarch v x y := by
    change G.abs v (σ (x + y)) ≤ _
    rw [map_add]
    exact G.nonarch v _ _
  integrable x := G.integrable (σ x)
  prod_eq x := G.prod_eq (σ x)
  small := G.small.imp (fun (_hc : Countable F) ↦ σ.injective.countable) id

def RationalImage (u : Ultrafilter ι) {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N) (σ : K →+* F) : Prop :=
  ∀ x, ∃ y : ι → ℚ, Ultrafield.mk (fun i ↦ (y i : N i)) = φ (σ x)

end ArithmeticLimit

open ArithmeticLimit

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticLimit_Density
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic limit API: density and step prices
-/

section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

variable {ι : Type} {u : Ultrafilter ι}

/-- Multiplicity property (log of the absolute value is a multiple of the
local step where this is positive). -/
@[expose] def Ticks (d x : ℝ) : Prop :=
  0 < d → ∃ n : ℤ, Real.log x = n * d

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticLimit_Places
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ultralimit distributions on places
-/

section
noncomputable section

open Filter Set MeasureTheory Topology

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

variable {ι : Type} (u : Ultrafilter ι) (α : ι → Type)

/-- Probability mean of finitely supported weights. -/
structure Weights (X : Type) where
  val : X → ℝ
  fin : Function.HasFiniteSupport val
  nn : ∀ x, 0 ≤ val x
  total : ∑ᶠ x, val x = 1

/-- Space of ultralimits supporting the probability. -/
abbrev Spot := {v : Ultrafilter (Σ i, α i) // v.map Sigma.fst = u}

variable {u α}

lemma Weights.mul_fin {X : Type} (w : Weights X) (f : X → ℝ) :
    Function.HasFiniteSupport (fun x ↦ w.val x * f x) :=
  w.fin.subset (Function.support_mul_subset_left ..)

def Weights.mix {X : Type} (p q : Weights X) : Weights X where
  val x := (p.val x + q.val x) / 2
  fin := (p.fin.union q.fin).subset (by
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, Set.mem_union, ne_eq, not_not, not_or] at *
    simp [hx])
  nn x := div_nonneg (add_nonneg (p.nn x) (q.nn x)) (by norm_num)
  total := by
    simp only [div_eq_mul_inv, ← finsum_mul, finsum_add_distrib p.fin q.fin, p.total, q.total]
    norm_num

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_ChartBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Setup of bounds for charts

Work in a rational ultraproduct field with distinguished height scale.
A `Menu` is a family of charts of rational coordinates, including a
base chart such that all the other coordinates are rational functions
in it. Heights are moderate; logarithmic Jacobians nonzero.

We will bound Jacobians in three steps: full cost assuming integer
coordinates; full cost in general; truncated cost.

## Also in this file

Height as half the mean absolute log; on integers, also as
the total of negative logs. Realization of prescribed orders at
finite places. The full (non-truncated) cost.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter

/-! ## Arithmetic -/

/-! ## Realizing orders -/


/-! ## Costs -/

variable {A I : Type} [Fintype I]

/-! ## Scaling and bounds -/

open Asymptotics

structure Scale (S : Type) where
  u : Ultrafilter S
  H : S → ℝ
  tends : Tendsto H (u : Filter S) atTop

variable {S : Type}

namespace Scale

abbrev l (μ : Scale S) : Filter S := μ.u
/-- Rational ultraproduct. Type synonym to avoid a module diamond. -/
def K (μ : Scale S) := Germ μ.l ℚ

instance instFieldK (μ : Scale S) : Field μ.K := inferInstanceAs (Field (Germ μ.l ℚ))
instance instCharZeroK (μ : Scale S) : CharZero μ.K := inferInstanceAs (CharZero (Germ μ.l ℚ))


def q (μ : Scale S) : (S → ℚ) →+* μ.K := Germ.coeRingHom μ.l

variable {μ : Scale S}

lemma q_zpow (μ : Scale S) (x : S → ℚ) (n : ℤ) :
    μ.q (x ^ n) = μ.q x ^ n := by
  cases n with
  | ofNat n => exact map_pow μ.q x n
  | negSucc n => exact congrArg Inv.inv (map_pow μ.q x _)

lemma nonneg (μ : Scale S) : ∀ᶠ s in μ.l, 0 ≤ μ.H s :=
  μ.tends.eventually (eventually_ge_atTop 0)

end Scale


/-! ## Logarithmic Jacobians -/

variable {I A : Type} [Fintype I] [DecidableEq I]

section

variable {K : Type} [Field K] [Algebra ℚ K]

def ld (D : Derivation ℚ K K) (x : K) : K := D x / x

def jac (D : I → Derivation ℚ K K) (y : I → K) : K :=
  Matrix.det (Matrix.of fun i j => ld (D i) (y j))

lemma ne_zero_of_jac {D : I → Derivation ℚ K K} {y : I → K}
    (h : jac D y ≠ 0) (i : I) : y i ≠ 0 := by
  intro he
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero i (fun j => by simp [he, ld])

end


end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_AuxiliaryCoordinates
attribute [-instance] _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding a menu with auxiliary coordinates

Given finitely many moderate auxiliary target sequences r
(nonzero values), we automatically have
independent auxiliaries

    t = r · u

for small integer perturbations u. We can extend a coordinate
system by t without affecting dlog Jacobians. More generally:

* We can multiply each auxiliary coordinate by any (moderate,
  nonzero) element of the old ground field.
* We can then multiply each old coordinate by a power of a new one.

We will use this twice; each time we supply a finite menu of choices
of such coordinate modifications and need to analyze the costs,
without having to worry about algebraic independence.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith Filter Asymptotics

variable {S : Type} {μ : Scale S}

/-! ## Plenty of small perturbations -/

variable (μ) in
def noise (a : ℝ) (s : S) : ℕ := ⌊Real.exp a * μ.H s⌋₊ + 1

variable {I A J : Type} [Fintype I] [DecidableEq I]

/-! ## Jacobian invariance -/

section

variable {K : Type} [Field K] [Algebra ℚ K]

lemma ld_mul (D : Derivation ℚ K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ld D (x * y) = ld D x + ld D y := by
  unfold ld
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma ld_zpow (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) (n : ℤ) :
    ld D (x ^ n) = ld D x * n := by
  unfold ld
  rw [D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub₀ hx, zpow_one]
  field_simp

lemma jac_expand [Fintype J] [DecidableEq J]
    (D : I → Derivation ℚ K K) {E : J → Derivation ℚ K K}
    {y : I → K} {z : J → K} (hy : ∀ i, y i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hzero : ∀ j i, ld (E j) (y i) = 0)
    (hid : ∀ j k, ld (E j) (z k) = if j = k then 1 else 0)
    (key : I → J) (n : I → ℤ) :
    jac (Sum.elim D E)
        (Sum.elim (fun i => y i * z (key i) ^ n i) z) = jac D y := by
  let A := Matrix.of fun i k => ld (D i) (y k)
  let B := Matrix.of fun i j => ld (D i) (z j)
  let C := Matrix.of fun j i => if j = key i then (n i : K) else 0
  let z' (i) := y i * z (key i) ^ n i
  have hld (δ : Derivation ℚ K K) i :
      ld δ (z' i) = ld δ (y i) + ld δ (z (key i)) * n i := by
    rw [ld_mul _ (hy _) (zpow_ne_zero _ (hz _)), ld_zpow _ (hz _)]
  have he :
      (Matrix.of fun a b => ld (Sum.elim D E a) (Sum.elim z' z b)) =
        Matrix.fromBlocks (A + B * C) B C 1 := by
    ext (i|j) (k|k)
    · simp [hld, Matrix.mul_apply, A, B, C, mul_ite]
    · rfl
    · simp [hld, hzero, hid, C, ite_mul]
    · simp [hid, Matrix.one_apply]
  rw [jac, he, Matrix.det_fromBlocks_one₂₂, add_sub_cancel_right]
  rfl

end


end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Jacobian_IntegerCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open OAI.NumberTheory.Transcendence.Arith

/-- Determinant of the formal Jacobian matrix for the chart N/Z,
after clearing Z² per row. We require **common** denominator Z throughout. -/
def clearedJacobian {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (Z : MvPolynomial I R) (N : I → MvPolynomial I R) : MvPolynomial I R :=
  Matrix.det (Matrix.of fun i j =>
    Z * MvPolynomial.pderiv j (N i) - N i * MvPolynomial.pderiv j Z)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_IntegralBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The integral case

Given `IntegerJacobianBound`, prove the bound with full cost assuming the coordinates
are integers. This mainly involves moving between polynomial and field
representations. In particular, the polynomial Jacobians are equal to
the dlog Jacobians times the coordinate products times a common factor;
the common factor doesn't affect the argument, by product formula.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## Jacobian calculations -/

section

variable {K : Type} [Field K] [CharZero K]


def diffMatrix (D : I → Derivation ℚ K K) (y : I → K) : Matrix I I K :=
  Matrix.of fun i j => D i (y j)

end


/-! ## Presenting the charts by polynomials -/

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_TangentBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polarization and tangent basis

A nonzero polynomial tensor on copies of the dual of a vector space V
gives a nonzero multilinear form on the dual. Take iterated directional
derivatives at zero in selected slots to detect a nonzero coefficient.
In any basis, the same integrality bound as on the coefficients of
the polynomial is automatically preserved.
Then we specialize to polynomials on (copies of) the tangent space
and bases dual to log differentials.
-/

noncomputable section

open Module MvPolynomial

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.Polar

variable {F V I S : Type} [Field F] [AddCommGroup V] [Module F V]
variable (b e : Basis I F V)

local notation "P" => MvPolynomial (S × I) F

variable [DecidableEq S]

def onVars (s : S) : Dual F V →ₗ[F] S × I → P where
  toFun u si := if s = si.1 then C (u (b si.2)) else 0
  map_add' := by
    intros; funext i; by_cases h : s = i.1 <;> simp [h]
  map_smul' := by
    intros; funext i; by_cases h : s = i.1 <;> simp [h, Algebra.smul_def]

def deriv (s : S) : Dual F V →ₗ[F] Derivation F P P :=
  (mkDerivationEquiv F).toLinearMap ∘ₗ onVars b s

def derivL (s : S) : Dual F V →ₗ[F] P →ₗ[F] P where
  toFun u := deriv b s u
  map_add' u v := by rw [map_add]; rfl
  map_smul' r u := by rw [map_smul]; rfl

def tensor : {d : ℕ} → (Fin d → S) →
    P →ₗ[F] MultilinearMap F (fun _ : Fin d => Dual F V) F
  | 0, _ => (MultilinearMap.constLinearEquivOfIsEmpty F F _ F).toLinearMap ∘ₗ lcoeff F 0
  | _ + 1, s => (multilinearCurryLeftEquiv F _ F).symm.toLinearMap ∘ₗ
      (derivL b (s 0)).flip.compr₂ (tensor (Fin.tail s))

variable [Fintype I] [DecidableEq I]

/-- Rebase the polynomial from b to e. -/
@[expose] def rebase : P →ₐ[F] P :=
  aeval (fun si => ∑ j, C (e.repr (b si.2) j) * X (si.1, j))

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.Polar

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.Tangent

variable {k F I : Type} [Field k] [Field F] [Algebra k F] [Fintype I] [DecidableEq I]
variable (b e : Basis I F Ω[F⁄k])

/-- Tangent basis dual to given cotangent basis. -/
def dual : Basis I F (Derivation k F F) :=
  b.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation k F)

variable {e}

def logMonoid (A : Subring F) (D : Derivation k F F) : Submonoid F where
  carrier := {x | D x / x ∈ A}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change D _ / _ ∈ A
    by_cases ex : x = 0
    · simp [ex]
    by_cases ey : y = 0
    · simp [ey]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div,
      mul_div_mul_left _ _ ex, mul_comm x y, mul_div_mul_left _ _ ey]
    exact add_mem hy hx

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.Tangent
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_FrobeniusExtraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frobenius extraction interface

Common reduction data: `UltraDatum k`, `ExtensionDatum U G`. The conclusion
`GoodExtraction` says the extension datum can be used as follows: if an internal
nonzero polynomial of controlled degree has chart-wise coefficient cost bounds
at Frobenius scale, we can extract a standard nonzero polynomial from each of its
powers with chart-wise cost controlled up to fixed finitely generated module losses.

This is the elementary Frobenius tool we will use in place of
[L, §5, movable duality] for the step from characteristic p symbols on reductions
to characteristic zero tensors.

`ReductionPrinciple` is the target existence statement. Proofs in further files.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Filter MvPolynomial

/-- Coefficient field packed into an ultraproduct of growing characteristic. -/
structure UltraDatum (k : Type) [Field k] where
  I : Type
  u : Ultrafilter I
  p : I → ℕ
  prime : ∀ i, Fact (p i).Prime
  large : Tendsto p u atTop
  k' : I → Type
  [fld : ∀ i, Field (k' i)]
  [charP : ∀ i, CharP (k' i) (p i)]
  [closed : ∀ i, IsAlgClosed (k' i)]
  incl : k →+* Ultrafield u k'

attribute [instance] UltraDatum.prime UltraDatum.fld UltraDatum.charP UltraDatum.closed

variable {k : Type} [Field k]

/-- A compatible reduction of a function field. -/
structure ExtensionDatum (U : UltraDatum k) (G : Type) [Field G] [Algebra k G] where
  G' : U.I → Type
  [fld : ∀ i, Field (G' i)]
  [alg : ∀ i, Algebra (U.k' i) (G' i)]
  [charP : ∀ i, CharP (G' i) (U.p i)]
  [closed : ∀ i, IsAlgClosed (G' i)]
  incl : G →+* Ultrafield U.u G'
  commutes (x : k) : incl (algebraMap k G x) =
    Ultrafield.map (fun i => algebraMap (U.k' i) (G' i)) (U.incl x)

attribute [instance] ExtensionDatum.fld ExtensionDatum.alg
  ExtensionDatum.charP ExtensionDatum.closed

variable {U : UltraDatum k} {G : Type} [Field G] [Algebra k G]

namespace ExtensionDatum
variable (E : ExtensionDatum U G)

/-- Linear disjointness of the two subfields. -/
def Independent : Prop :=
  letI := (Ultrafield.map (u := U.u) (fun i => algebraMap (U.k' i) (E.G' i))).toAlgebra
  ∀ (ι : Type) (x : ι → G), LinearIndependent k x →
    LinearIndependent (Ultrafield U.u U.k') (E.incl ∘ x)

/-- Reduce one element at index i. Only preserves operations almost everywhere.
The operations are genuine ring operations on `E.incl`. -/
def red (i : U.I) (g : G) : E.G' i :=
  (E.incl g).rep i

/-- Box filtration on E.G' i with respect to finite generators s (including 1). -/
def box (s : Finset G) (i : U.I) : Submodule (U.k' i) (E.G' i) :=
  Submodule.span _ (insert 1 (E.red i '' s))

/-- Uniform growth of sets of coefficients at a scale T: at most O(T) total degree
in some fixed tuple in A. -/
def CostAll (A : Subalgebra k G) (T : U.I → ℕ) (S : ∀ i, Set (E.G' i)) : Prop :=
  ∃ s : Finset G, ↑s ⊆ (A : Set G) ∧
    ∃ C : ℕ, ∀ᶠ i in U.u, ∀ x ∈ S i, x ∈ E.box s i ^ (C * T i)

end ExtensionDatum

/-- Pull a polynomial back along a matrix of linear forms. -/
def linSub {σ τ R : Type} [Fintype τ] [CommRing R] (M : Matrix σ τ R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  aeval fun i => ∑ j, C (M i j) * X j

namespace ExtensionDatum

/-- Good Frobenius extraction property.

An internal polynomial (the sequence R) is given in reference coordinates, with
degree ≤ NP, virtually nonzero. With respect to each coordinate system (chart j)
its coefficients times h^P have uniform growth in A at scale P.
Then for each n we obtain a nonzero standard polynomial R' of degree ≤ nN,
with the coefficients in each chart times h^n belonging to a fixed A-module
of finite type. The loss module can depend on j; importantly it precedes n. -/
def GoodExtraction (E : ExtensionDatum U G) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (J : Type)
    (A : J → Subalgebra k G) (h : J → G)
    (M : J → Matrix σ σ G) (_hM : ∀ j, IsUnit (M j))
    (m N : ℕ) (R : ∀ i, MvPolynomial σ (E.G' i)),
    let P := fun i => U.p i ^ m
    (∀ᶠ i in U.u, R i ≠ 0 ∧ (R i).totalDegree ≤ N * P i) →
    (∀ j, E.CostAll (A j) P (fun i => Set.range (fun b =>
      E.red i (h j) ^ P i * coeff b (linSub ((M j).map (E.red i)) (R i))))) →
    ∃ s : J → Finset G, ∀ n : ℕ, ∃ R' : MvPolynomial σ G,
      R' ≠ 0 ∧ R'.totalDegree ≤ n * N ∧
      ∀ j b, h j ^ n * coeff b (linSub (M j) R') ∈ Submodule.span (A j) (s j : Set G)

end ExtensionDatum

/-- Target of the growth and extraction development. -/
def ReductionPrinciple : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
    ∃ U : UltraDatum k, ∀ (G : Type) [Field G] [Algebra k G] [Algebra.EssFiniteType k G],
      ∃ E : ExtensionDatum U G, E.Independent ∧ E.GoodExtraction

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_GrowthBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic lemmas for the growth API
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Filter MvPolynomial

namespace ExtensionDatum
variable {k : Type} [Field k] {U : UltraDatum k} {G : Type} [Field G] [Algebra k G]
  (E : ExtensionDatum U G)

@[simp] theorem mk_red (g : G) :
    Ultrafield.mk (fun i => E.red i g) = E.incl g :=
  Ultrafield.mk_rep _

theorem box_mono {s t : Finset G} (h : s ⊆ t) (i : U.I) :
    E.box s i ≤ E.box t i :=
  Submodule.span_mono (Set.insert_subset_insert (Set.image_mono h))

theorem one_le_box (s : Finset G) (i : U.I) :
    1 ≤ E.box s i :=
  Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))

theorem red_mem_box {s : Finset G} (i : U.I) {g : G} (hg : g ∈ s) :
    E.red i g ∈ E.box s i :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hg))

theorem box_pow_mono {s t : Finset G} (h : s ⊆ t) (i : U.I) {m n : ℕ} (hle : m ≤ n) :
    E.box s i ^ m ≤ E.box t i ^ n :=
  (pow_le_pow_left' (E.box_mono h i) _).trans (pow_le_pow_right' (E.one_le_box t i) hle)


end ExtensionDatum
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_PolynomialExtension
attribute [-simp] _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ExtensionDatum.mk_red
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extending Frobenius probes to polynomial rings

The main construction `Probes.poly` takes a separating family of forms on
coefficients in an ultraproduct and constructs one on polynomials, with degree
control after extraction. Polynomial variables act by q-th powers; we sort
monomials by residues modulo q.

All rings here will ultimately be domains, and q will be a power of the
characteristic (at each index) although that's not required yet.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth

open Filter MvPolynomial


/-- Convenient wrapper to use with sequences representing a given class. -/
def Rep {I : Type} {u : Ultrafilter I} {S : I → Type} [∀ i, CommRing (S i)]
    (x : Ultrafield u S) (xs : ∀ i, S i) : Prop := Ultrafield.mk xs = x

namespace Rep
variable {I : Type} {u : Ultrafilter I} {S : I → Type} [∀ i, CommRing (S i)]
  {x y : Ultrafield u S} {xs ys : ∀ i, S i}

theorem rep (x : Ultrafield u S) : Rep x x.rep := Ultrafield.mk_rep x

theorem mk (xs : ∀ i, S i) : Rep (Ultrafield.mk (u := u) xs) xs := rfl

theorem congr (h : Rep x xs) (he : ∀ᶠ i in u, xs i = ys i) : Rep x ys :=
  (Ultrafield.mk_eq_mk.mpr he).symm.trans h

theorem eq_iff (h : Rep x xs) (h' : Rep y ys) :
    x = y ↔ ∀ᶠ i in u, xs i = ys i := by
  rw [← Ultrafield.mk_eq_mk, h, h']

theorem ne_iff (h : Rep x xs) (h' : Rep y ys) :
    x ≠ y ↔ ∀ᶠ i in u, xs i ≠ ys i := by
  rw [← Ultrafield.mk_ne_mk, h, h']

theorem eq (h : Rep x xs) (h' : Rep x ys) : ∀ᶠ i in u, xs i = ys i :=
  (h.eq_iff h').mp rfl

theorem zero : Rep (0 : Ultrafield u S) (fun _ => 0) := map_zero Ultrafield.mk

theorem one : Rep (1 : Ultrafield u S) (fun _ => 1) := map_one Ultrafield.mk

theorem add (h : Rep x xs) (h' : Rep y ys) : Rep (x+y) (fun i => xs i + ys i) :=
  (map_add Ultrafield.mk xs ys).trans (congrArg₂ _ h h')

theorem mul (h : Rep x xs) (h' : Rep y ys) : Rep (x*y) (fun i => xs i * ys i) :=
  (map_mul Ultrafield.mk xs ys).trans (congrArg₂ _ h h')

theorem neg (h : Rep x xs) : Rep (-x) (fun i => -xs i) :=
  (map_neg Ultrafield.mk xs).trans (congrArg _ h)

theorem map {T : I → Type} [∀ i, CommRing (T i)] (h : Rep x xs)
    (f : ∀ i, S i →+* T i) : Rep (Ultrafield.map f x) (fun i => f i (xs i)) := by
  unfold Rep at *
  rw [← Ultrafield.map_mk, h]

end Rep

/-- A separating family of linear forms. -/
structure Probes {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) where
  maps : Set (S →+ R)
  linear : ∀ φ ∈ maps, ∀ a x, φ (e a * x) = a * φ x
  sep {x} : x ≠ 0 → ∃ φ ∈ maps, φ x ≠ 0

variable {I : Type} {u : Ultrafilter I} {S : I → Type} [∀ i, CommRing (S i)]
variable {σ : Type}

/-- Internal polynomials. -/
abbrev InternalPolynomial (σ : Type) (u : Ultrafilter I) (S : I → Type) [∀ i, CommRing (S i)] :=
  Ultrafield u (fun i => MvPolynomial σ (S i))

/-- Scaled degree bound. -/
def DegLe (q : I → ℕ) (x : InternalPolynomial σ u S) (n : ℕ) : Prop :=
  ∀ᶠ i in u, totalDegree (x.rep i) ≤ n * q i

variable {q : I → ℕ}

theorem Rep.degLe {x : InternalPolynomial σ u S} {xs : ∀ i, MvPolynomial σ (S i)}
    (h : Rep x xs) {n : ℕ} :
    DegLe q x n ↔ ∀ᶠ i in u, totalDegree (xs i) ≤ n * q i := by
  apply eventually_congr
  filter_upwards [h.eq (Rep.rep _)] with i hi
  rw [hi]

namespace DegLe
variable {x y : InternalPolynomial σ u S} {n m : ℕ}

theorem mono (hx : DegLe q x n) (h : n ≤ m) : DegLe q x m := by
  filter_upwards [hx] with i hi using hi.trans (Nat.mul_le_mul_right _ h)

theorem zero : DegLe q (0 : InternalPolynomial σ u S) n :=
  Rep.zero.degLe.mpr (.of_forall fun _ => by simp)

theorem one : DegLe q (1 : InternalPolynomial σ u S) n :=
  Rep.one.degLe.mpr (.of_forall fun _ => by simp)

theorem add (hx : DegLe q x n) (hy : DegLe q y n) : DegLe q (x+y) n := by
  apply ((Rep.rep x).add (Rep.rep y)).degLe.mpr
  filter_upwards [hx, hy] with i hi hj
  exact (totalDegree_add _ _).trans (max_le hi hj)

theorem neg (hx : DegLe q x n) : DegLe q (-x) n := by
  apply (Rep.rep x).neg.degLe.mpr
  filter_upwards [hx] with i hi using by simpa

theorem mul (hx : DegLe q x n) (hy : DegLe q y m) : DegLe q (x*y) (n+m) := by
  apply ((Rep.rep x).mul (Rep.rep y)).degLe.mpr
  filter_upwards [hx, hy] with i hi hj
  rw [add_mul]
  exact (totalDegree_mul _ _).trans (add_le_add hi hj)

end DegLe

/-- Controlled-degree internal polynomials. -/
def bd (σ : Type) (u : Ultrafilter I) (S : I → Type) [∀ i, CommRing (S i)]
    (q : I → ℕ) : Subring (InternalPolynomial σ u S) where
  carrier := {x | ∃ n, DegLe q x n}
  zero_mem' := ⟨0, .zero⟩
  one_mem' := ⟨0, .one⟩
  add_mem' := by
    rintro _ _ ⟨n, hx⟩ ⟨m, hy⟩
    exact ⟨max n m, (hx.mono (le_max_left ..)).add (hy.mono (le_max_right ..))⟩
  neg_mem' := by rintro _ ⟨n, hx⟩; exact ⟨n, hx.neg⟩
  mul_mem' := by rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩; exact ⟨_, hx.mul hy⟩

variable {R : Type} [CommRing R]

/-- Action by standard polynomials, variables acting by q-powers. -/
def polyMap (σ : Type) (e : R →+* Ultrafield u S) (q : I → ℕ) :
    MvPolynomial σ R →+* bd σ u S q :=
  eval₂Hom
    (((Ultrafield.map (fun _ => C)).comp e).codRestrict _ fun a =>
      ⟨0, ((Rep.rep (e a)).map (fun _ => C)).degLe.mpr (.of_forall fun i => by simp)⟩)
    (fun s => ⟨Ultrafield.mk (fun i => X s ^ q i), 1,
      (Rep.mk _).degLe.mpr (.of_forall fun i => by
        cases subsingleton_or_nontrivial (S i)
        · rw [Subsingleton.elim (X s ^ q i) 0]; simp
        · simp [totalDegree_X_pow])⟩)

theorem Rep.polyMap_C (σ : Type) {e : R →+* Ultrafield u S}
    {a : R} {as : ∀ i, S i} (h : Rep (e a) as) :
    Rep (polyMap σ e q (C a)).val (fun i => C (as i)) := by
  simp only [polyMap, eval₂Hom_C]
  exact h.map _

theorem rep_polyMap_X (e : R →+* Ultrafield u S) (q : I → ℕ) (s : σ) :
    Rep (polyMap σ e q (X s)).val (fun i => X s ^ q i) := by
  simp only [polyMap, eval₂Hom_X']
  rfl

/-- Internal coefficient map at an internal multiindex. -/
def ic (d : I → σ →₀ ℕ) (x : InternalPolynomial σ u S) : Ultrafield u S :=
  Ultrafield.mk fun i => MvPolynomial.coeff (d i) (x.rep i)

theorem Rep.ic {x : InternalPolynomial σ u S} {xs : ∀ i, MvPolynomial σ (S i)} (h : Rep x xs)
    (d : I → σ →₀ ℕ) :
    Rep (ic d x) (fun i => MvPolynomial.coeff (d i) (xs i)) := by
  refine (Rep.mk _).congr ?_
  filter_upwards [h.eq (Rep.rep _)] with i hi
  rw [hi]

theorem ic_zero (d : I → σ →₀ ℕ) : ic d (0 : InternalPolynomial σ u S) = 0 := by
  rw [(Rep.zero.ic d).eq_iff Rep.zero]
  simp

theorem ic_add (d : I → σ →₀ ℕ) (x y : InternalPolynomial σ u S) :
    ic d (x+y) = ic d x + ic d y := by
  have hx := Rep.rep x
  have hy := Rep.rep y
  rw [((hx.add hy).ic d).eq_iff ((hx.ic d).add (hy.ic d))]
  simp

/-- Degree inequality when extracting exponents modulo q. -/
theorem deg_le_shift {q n : ℕ} (hq : 0 < q) {d b : σ →₀ ℕ}
    (h : Finsupp.degree (q • d + b) ≤ n * q) : Finsupp.degree d ≤ n := by
  rw [map_add, map_nsmul, smul_eq_mul, mul_comm n] at h
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right ..).trans h) hq

theorem DegLe.degree_of_ic (hq : ∀ i, 0 < q i) {x : InternalPolynomial σ u S} {n : ℕ}
    (hx : DegLe q x n) {d : σ →₀ ℕ} {b : I → σ →₀ ℕ}
    (hne : ic (fun i => q i • d + b i) x ≠ 0) :
    Finsupp.degree d ≤ n := by
  unfold DegLe at hx
  unfold ic at hne
  obtain ⟨i, hdeg, hm⟩ := (hx.and (Ultrafield.mk_ne_zero.mp hne)).exists
  exact deg_le_shift (hq i) ((le_totalDegree (mem_support_iff.mpr hm)).trans hdeg)

theorem exists_probe_poly [Finite σ] (hq : ∀ i, 0 < q i)
    (φ : Ultrafield u S →+ R) (b : I → σ →₀ ℕ) :
    ∃ ψ : bd σ u S q →+ MvPolynomial σ R, ∀ x d,
      MvPolynomial.coeff d (ψ x) = φ (ic (fun i => q i • d + b i) x.val) := by
  let c (x : bd σ u S q) (d : σ →₀ ℕ) :=
    φ (ic (fun i => q i • d + b i) x.val)
  have hfin (x) : (Function.support (c x)).Finite := by
    obtain ⟨n, hx⟩ := x.property
    refine (Finsupp.finite_of_degree_le n).subset fun d hd => ?_
    refine hx.degree_of_ic hq (b := b) ?_
    exact fun h => hd (by simp [c, h])
  let p (x : bd σ u S q) : MvPolynomial σ R :=
    AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (c x) (hfin x))
  have hp (x d) : MvPolynomial.coeff d (p x) = φ (ic (fun i => q i • d + b i) x.val) := rfl
  refine ⟨{ toFun := p, map_zero' := ?_, map_add' := ?_ }, hp⟩
  · ext d; simp [hp, ic_zero]
  · intro x y; ext d; simp [hp, ic_add]

theorem nonzero_ic [Finite σ] (hq : ∀ i, 0 < q i)
    {x : bd σ u S q} (hx : x ≠ 0) :
    ∃ (d : σ →₀ ℕ) (b : I → σ →₀ ℕ), (∀ᶠ i in u, ∀ s, b i s < q i) ∧
      ic (fun i => q i • d + b i) x.val ≠ 0 := by
  obtain ⟨n, hxdeg⟩ := x.property
  have hx' : ∀ᶠ i in u, x.val.rep i ≠ 0 :=
    ((Rep.rep _).ne_iff Rep.zero).mp (fun h => hx (Subtype.ext h))
  let D := {d : σ →₀ ℕ | Finsupp.degree d ≤ n}
  have : Finite D := Finsupp.finite_of_degree_le n
  have h : ∀ᶠ i in u, ∃ d : D, ∃ b : σ →₀ ℕ, (∀ s, b s < q i) ∧
      MvPolynomial.coeff (q i • d.val + b) (x.val.rep i) ≠ 0 := by
    filter_upwards [hx', hxdeg] with i hi hi'
    obtain ⟨e, he⟩ : ∃ e, MvPolynomial.coeff e (x.val.rep i) ≠ 0 := by
      contrapose! hi
      ext; simp [hi]
    let d := Finsupp.equivFunOnFinite.symm (fun s => e s / q i)
    let b := Finsupp.equivFunOnFinite.symm (fun s => e s % q i)
    have hdb : q i • d + b = e := by ext; simp [d, b, Nat.div_add_mod]
    rw [← hdb] at he
    exact ⟨⟨d, deg_le_shift (hq i) ((le_totalDegree (mem_support_iff.mpr he)).trans hi')⟩,
      b, fun s => Nat.mod_lt _ (hq i), he⟩
  obtain ⟨d, hd⟩ := frequently_exists.mp h.frequently
  obtain ⟨b, hb⟩ := (Ultrafilter.frequently_iff_eventually.mp hd).choice
  obtain ⟨hb, hb'⟩ := eventually_and.mp hb
  exact ⟨d, b, hb, Ultrafield.mk_ne_zero.mpr hb'⟩

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_FrobeniusProbes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probes at a Frobenius scale

We define the property of having "bounded probes": linear forms on internal
elements for the scalar action via q-powers, taking internal boxes to
finite-dimensional subspaces.

We also provide compatibility with internal polynomial rings and some lemmas
on their standard-polynomial inclusions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth

open Filter MvPolynomial

section Standard
variable {I : Type} {u : Ultrafilter I}
  {R : Type} [CommRing R] {S : I → Type} [∀ i, CommRing (S i)] {σ : Type}

/-- Map of standard polynomials to internal ones (inclusion if `e` injective). -/
def standard (σ : Type) (e : R →+* Ultrafield u S) :
    MvPolynomial σ R →+* InternalPolynomial σ u S :=
  (bd σ u S (fun _ => 1)).subtype.comp (polyMap σ e (fun _ => 1))

end Standard

variable {k : Type} [Field k]

def q (U : UltraDatum k) (m : ℕ) (i : U.I) := U.p i ^ m

theorem q_pos (U : UltraDatum k) (m : ℕ) (i : U.I) : 0 < q U m i :=
  pow_pos (U.prime i).out.pos _

variable {U : UltraDatum k}
section Frobenius

variable {R : Type} [CommRing R]
  {S : U.I → Type} [∀ i, CommRing (S i)] [∀ i, CharP (S i) (U.p i)]

/-- Frobenius-twisted scalar action. -/
def twist (e : R →+* Ultrafield U.u S) (m : ℕ) : R →+* Ultrafield U.u S :=
  (Ultrafield.map (fun i => iterateFrobenius (S i) (U.p i) m)).comp e

end Frobenius

variable {G : Type} [Field G] [Algebra k G]

/-- Internal box membership, with exponent n times the Frobenius scale. -/
def InBox (E : ExtensionDatum U G) (m : ℕ) (s : Finset G) (n : ℕ)
    (x : Ultrafield U.u E.G') : Prop :=
  ∀ᶠ i in U.u, x.rep i ∈ E.box s i ^ (n * q U m i)

variable {E : ExtensionDatum U G} {m n : ℕ} {s t : Finset G}
  {x : Ultrafield U.u E.G'}

/-- Frobenius probes whose values on an internal box land in a standard,
finite-dimensional vector space. -/
def Bounded (E : ExtensionDatum U G) (m : ℕ) (P : Probes (twist E.incl m)) : Prop :=
  ∀ (s : Finset G) (n : ℕ), ∃ V : Submodule k G, V.FG ∧
    ∀ φ ∈ P.maps, ∀ x, InBox E m s n x → φ x ∈ V

def HasProbes (E : ExtensionDatum U G) : Prop :=
  ∀ m : ℕ, ∃ P, Bounded E m P

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_PolynomialBoxes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial boxes

With respect to finite algebra generators and coordinates, we consider a box:
the degree filtration on the polynomial algebra, with each generator and each
variable costing one unit. We compare with total degree and coefficient bounds.

We also prove the peeling lemma: a high box is spanned by q-th powers of
generators times a lower box.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
open MvPolynomial
variable {σ : Type} [Fintype σ] {J : Type}
variable {k G : Type} [CommRing k] [CommRing G] [Algebra k G]


/-- Box generators: one, the specified constants and new linear coordinates. -/
def generators (t : J → G) (N : Matrix σ σ G) :
    Option (J ⊕ σ) → MvPolynomial σ G
  | none => 1
  | some (.inl j) => C (t j)
  | some (.inr a) => linSub N (X a)

variable (k) in
def pb (t : J → G) (N : Matrix σ σ G) : Submodule k (MvPolynomial σ G) :=
  Submodule.span k (Set.range (generators t N))

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_BoundedProbes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extraction from bounded probes

Pass probes through the polynomial ring, apply them to powers of the
given polynomial. On each chart, the given polynomial satisfies a box
bound; this transfers via peeling to the probe images, giving a uniform
chart bound even as the power varies.

In particular the extraction is from a single family of probes that
works for all the charts. We don't require the probes to *commute* with
substitutions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth

open Filter MvPolynomial

variable {σ : Type} [Fintype σ]
variable {k : Type} [Field k] {U : UltraDatum k}
variable {G : Type} [Field G] [Algebra k G]
variable {J : Type}

def InPB (E : ExtensionDatum U G) (m : ℕ) (t : J → G)
    (N : Matrix σ σ G) (n : ℕ) (p : InternalPolynomial σ U.u E.G') : Prop :=
  ∀ᶠ i in U.u, p.rep i ∈
    pb (U.k' i) (E.red i ∘ t) (N.map (E.red i)) ^ (n * q U m i)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_TypicalMonomials
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Long jets: concentration + dimension count (statement)

For transformations of the positive-slot polynomials as below, construct a
nonzero simultaneous *image*, with typical monomials and low-cost coefficients
in every chart. Two key estimates:

* Concentration of row weights about a common value `D` on an energy simplex,
  with high moments controlling also the energy slack
  (cf. Main, lem:row-weights). We use energy `(2j-1)p^j`.
* Slow dimension growth for coefficients of bounded cost. Typical coordinates
  hence give large finite-dimensional spaces almost invariant under elementary
  transforms: the cost per output coefficient is small on typical monomials
  and the high moment controls the tail.

This module states a shared linear-algebra construction assuming the elementary
transition estimates; establishing those estimates and supplying the relevant
determinant twist are separate tasks.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

/-- Polynomial expressions of total degree `≤ t` in elements of `S`. -/
def cost (S : Finset R) (t : ℝ) : Submodule k R :=
  if 0 ≤ t then (Submodule.span k (insert 1 (S : Set R))) ^ ⌊t⌋₊ else ⊥

/-- Exponents: row `i` and slot `j = j'+1` with `j' : Fin m`. -/
abbrev Exps (I : Type) (m : ℕ) := I × Fin m →₀ ℕ

variable {I : Type} {m : ℕ}

open Classical in
def rowWt (p : ℕ) (i : I) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0

/-- Shifted energy. -/
def shiftEn (p : ℕ) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => (2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1)

variable [Fintype I]

/-- Total deviation of row weights. -/
def dev (p : ℕ) (D : ℝ) (e : Exps I m) : ℝ :=
  ∑ i : I, |rowWt p i e - D|

/-- Elementary transformation (e.g. coordinate change, with an appropriate
twist already applied). -/
structure Move (S : Finset R) (p : ℕ) (D H : ℝ)
    (t : Module.End R (MvPolynomial (I × Fin m) R)) : Prop where
  inj : Function.Injective t
  energy (e f : Exps I m) (hf : f ∈ (t (monomial e 1)).support) :
    shiftEn p f ≤ shiftEn p e
  coeff_mem (e f : Exps I m) :
    (t (monomial e 1)).coeff f ∈ cost k S
      (H * (dev p D e + dev p D f + (shiftEn p e - shiftEn p f)))

/-- Small polynomials. -/
structure Typical (S : Finset R) (p : ℕ) (D δ : ℝ)
    (g : MvPolynomial (I × Fin m) R) : Prop where
  wt (e : Exps I m) (he : e ∈ g.support) (i : I) : |rowWt p i e - D| ≤ δ * D
  coeff_mem (e : Exps I m) : g.coeff e ∈ cost k S (δ * D)

/-- Simultaneous small image at one scale, for a bounded number of charts,
coeff generators, and elementary transformations in each path. -/
def AtScale (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L) {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f

/-- First take `m` large, then `T` large. -/
def LongJets : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale I m p (T * (p : ℝ)^m) L H δ

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_CoefficientSpaces
attribute [-instance] _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Comparing dimensions for coefficient spaces via multiplication tables.
This lets us restrict pilot coefficients to use *only* pilot coordinates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

open MvPolynomial Jacobian.Count Module

variable {I K R : Type}

section
variable [Finite I]

def frange (x : I → R) : Finset R := (Set.finite_range x).toFinset

lemma coe_frange (x : I → R) : (frange x : Set R) = Set.range x :=
  Set.Finite.coe_toFinset _

end


variable [Field K] [CommRing R] [Algebra K R]

variable {Λ T : Type} [CommRing Λ] [CommRing T]

/-- After allowing a common denominator, multiplying by any generator
has a matrix over pilot coordinates, of degree at most C. -/
structure Table (c : Λ →+* T) (s : Set T) (t : I → T) where
  J : Type
  [fin : Fintype J]
  v : J → T
  one : ∃ i, v i = 1
  z : T
  C : ℕ
  step : ∀ x ∈ insert 1 s, ∀ i, ∃ P : J → MvPolynomial I Λ,
    (∀ j, (P j).totalDegree ≤ C) ∧
    x * v i = z * ∑ j, eval₂Hom c t (P j) * v j

attribute [instance] Table.fin

namespace Table
variable {c : Λ →+* T} {s : Set T} {t : I → T}
variable (w : Table c s t) [Fintype I]

def combine (V : Submodule K R) (φ : T →+* R) (n : ℕ) :
    (w.J → V) →ₗ[K] R where
  toFun x := φ w.z ^ n * ∑ j, (x j : R) * φ (w.v j)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a x := by simp [← Finset.smul_sum]


variable (φ : T →+* R) (k : Λ →+* K) (hk : φ.comp c = (algebraMap K R).comp k)

def space (n : ℕ) : Submodule K R :=
  (w.combine (cost K (frange (φ ∘ t)) (w.C * (n : ℝ))) φ n).range

end Table
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_DegreeFiltration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

structure Charge (R : Type*) [CommRing R] where
  ok : ℕ → R → Prop
  mono' {m n x} : ok m x → m ≤ n → ok n x
  add' {m x y} : ok m x → ok m y → ok m (x + y)
  zero' {m} : ok m 0
  neg' {m x} : ok m x → ok m (-x)
  one' : ok 0 1
  mul' {m n x y} : ok m x → ok n y → ok (m+n) (x * y)

namespace Charge
noncomputable section

variable {R : Type*} [CommRing R] {c : Charge R} {m n : ℕ} {x y : R}

lemma ok.mono (hx : c.ok m x) (hmn : m ≤ n) : c.ok n x := c.mono' hx hmn
lemma ok.add (hx : c.ok n x) (hy : c.ok n y) : c.ok n (x + y) := c.add' hx hy
lemma ok.neg (hx : c.ok n x) : c.ok n (-x) := c.neg' hx

lemma ok.mul (hx : c.ok m x) (hy : c.ok n y) : c.ok (m+n) (x * y) := c.mul' hx hy

lemma zero (c : Charge R) : c.ok n 0 := c.zero'
lemma one (c : Charge R) : c.ok 0 1 := c.one'

lemma sum {ι : Type*} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, c.ok n (f i)) : c.ok n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact c.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add <| ih fun i hi => h i (Finset.mem_insert_of_mem hi)

/-- Filtration by powers of a submodule containing one. -/
def powers {k : Type*} [CommRing k] [Algebra k R]
    (M : Submodule k R) (h : 1 ∈ M) : Charge R where
  ok d z := z ∈ M ^ d
  mono' {m n z} hz hmn := (pow_le_pow_right' (Submodule.one_le.mpr h) hmn) hz
  zero' := zero_mem _
  add' := add_mem
  neg' := neg_mem
  one' := by rw [pow_zero]; exact Submodule.one_le.mp le_rfl
  mul' hx hy := by rw [pow_add]; exact Submodule.mul_mem_mul hx hy

section

open MvPolynomial

/-- Coefficientwise. -/
def mv (c : Charge R) (σ : Type*) : Charge (MvPolynomial σ R) where
  ok d f := ∀ e, c.ok d (f.coeff e)
  mono' hx h e := (hx e).mono h
  add' hx hy e := by rw [MvPolynomial.coeff_add]; exact (hx e).add (hy e)
  zero' e := by rw [MvPolynomial.coeff_zero]; exact c.zero
  neg' hx e := by rw [coeff_neg]; exact (hx e).neg

  one' e := by
    classical
    rw [coeff_one]
    split
    · exact c.one
    · exact c.zero
  mul' hx hy e := by
    classical
    rw [coeff_mul]
    exact sum fun p _ => (hx _).mul (hy _)

lemma ok.mv_C (hx : c.ok n x) {σ : Type*} : (c.mv σ).ok n (C x) := by
  classical
  intro e
  rw [coeff_C]
  split
  · exact hx
  · exact c.zero

lemma mv_X (c : Charge R) {σ : Type*} (i : σ) : (c.mv σ).ok 0 (X i) := by
  classical
  intro e
  rw [coeff_X]
  split
  · exact c.one
  · exact c.zero

end

section

open Polynomial

/-- Grant extra budget proportional to degree. -/
def poly (c : Charge R) (a : ℕ) : Charge R[X] where
  ok d f := ∀ i, c.ok (d+a*i) (f.coeff i)
  mono' hx h i := (hx i).mono (by omega)
  add' hx hy i := by rw [coeff_add]; exact (hx i).add (hy i)
  zero' i := by rw [coeff_zero]; exact c.zero
  neg' hx i := by rw [coeff_neg]; exact (hx i).neg
  one' i := by
    rw [coeff_one]
    split
    · exact c.one.mono (Nat.zero_le _)
    · exact c.zero
  mul' hx hy i := by
    rw [coeff_mul]
    refine sum fun p hp => ((hx _).mul (hy _)).mono ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, Nat.mul_add]
    omega

lemma poly_monomial (c : Charge R) {a i : ℕ} (hx : c.ok (n+a*i) x) :
    (c.poly a).ok n (monomial i x) := by
  intro j
  rw [coeff_monomial]
  split
  · subst j; exact hx
  · exact c.zero

end

/-! ### Witt filtration -/

section

open Polynomial

/-- Cost-zero subring. -/
def free (c : Charge R) : Subring R where
  carrier := {x | c.ok 0 x}
  zero_mem' := c.zero
  one_mem' := c.one
  add_mem' := c.add'
  neg_mem' := c.neg'
  mul_mem' := c.mul'

end

end
end Charge
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_ImplicitCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transition lemma for implicit Witt coordinates: interface

This step cost-controls the coordinate changes, notably the lower-slot remainders;
it provides paths to be used with `LongJets`. We use an implicit polynomial format in
order to share the construction between rational Jacobians and log canonical geometry.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

/-- Positive-slot polynomial ring. `Fin m` indexes slot `j+1`. -/
abbrev PosPoly (I : Type) (m : ℕ) (R : Type) [CommRing R] :=
  MvPolynomial (I × Fin m) R

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
  {I : Type} [Fintype I] [DecidableEq I]

/-- Two kinds of elementary matrix. -/
def Elementary (s : Set R) (M : Matrix I I R) : Prop :=
  (∃ d : I → Rˣ, M = Matrix.diagonal (fun i => (d i : R)) ∧
    ∀ i, ((d i : Rˣ) : R) ∈ s ∧ (((d i)⁻¹ : Rˣ) : R) ∈ s) ∨
  (∃ (i j : I) (a : R), i ≠ j ∧ M = Matrix.transvection i j a ∧ a ∈ s)

/-- Cost-controlled elementary matrix. -/
def SmallMatrix (S : Finset R) (b : ℝ) : Matrix I I R → Prop :=
  Elementary (cost k S b : Set R)

/-- Desired output for an array of new positive-slot coordinates u, with linearized
matrix M. -/
def AdmitsPath (S : Finset R) {m : ℕ} (p D : ℕ) (H : ℝ) (len : ℕ)
    (u : I × Fin m → PosPoly I m R) (M : Matrix I I R) : Prop :=
  ∃ path : List (Module.End R (PosPoly I m R)),
    path.length ≤ len ∧
    (∀ t ∈ path, Move k S p D H t) ∧
    ∀ f, aeval u f = C (M.det ^ D) * path.prod f

/-- An explicit uniform constant. -/
def moveCost (b : ℝ) : ℝ := b*b + 4*b

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_ElementaryMatrices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Spreading Gaussian elimination, for implicit-lemma applications. -/

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {I K T R : Type} [Fintype I] [DecidableEq I] [Field K] [CommRing T] [CommRing R]

lemma map_transvection (φ : T →+* R) (i j : I) (a : T) :
    φ.mapMatrix (Matrix.transvection i j a) = Matrix.transvection i j (φ a) := by
  rw [Matrix.transvection, Matrix.transvection, map_add, map_one, RingHom.mapMatrix_apply,
    Matrix.map_single]

lemma Elementary.map (φ : T →+* R) {s : Set T} (s' : Set R)
    (h : ∀ x ∈ s, φ x ∈ s') {G : Matrix I I T} (hG : Elementary s G) :
    Elementary s' (φ.mapMatrix G) := by
  rcases hG with ⟨d, rfl, hd⟩ | ⟨i, j, x, hne, rfl, hx⟩
  · exact Or.inl ⟨fun i => Units.map φ.toMonoidHom (d i), Matrix.diagonal_map (map_zero φ),
      fun i => ⟨h _ (hd i).1, h _ (hd i).2⟩⟩
  · exact Or.inr ⟨i, j, φ x, hne, map_transvection .., h _ hx⟩

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_ImplicitEquations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Using `ImplicitWittTransition` for simple equations on the target. Input is
spread over a finitely generated ring (coefficients in Λ; functions in T).
We produce a path satisfying a specialization statement.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

open Jacobian Jacobian.Count MvPolynomial

variable {Λ T I : Type} [CommRing Λ] [CommRing T] [Fintype I] [DecidableEq I]


/-- Data to apply the implicit lemma at one frame.
`P i` relates `y i` to pilot coordinates `t`; `L i` is inverse
derivative in `y i`; `B` is the resulting Jacobian matrix. `M`
rescales its rows by `g`, to be the reciprocals of `y` in the
application. Factors and coefficients are controlled by `s`. -/
structure Wire (c : Λ →+* T) (s : Set T) (t y g : I → T) (j : T) where
  P : I → MvPolynomial (Option I) Λ
  eq_zero (i) : eval₂Hom c (Option.elim' (y i) t) (P i) = 0
  L : I → T
  d_none (i) : L i * eval₂Hom c (Option.elim' (y i) t) (pderiv none (P i)) = 1
  B : I → I → T
  d_some (i r) : L i * eval₂Hom c (Option.elim' (y i) t) (pderiv (some r) (P i)) = - B i r
  M : Matrix I I T
  entry (i r) : M i r = g i * B i r
  det : M.det = j
  N : Matrix I I T
  right_inv : M * N = 1
  ls : List (Matrix I I T)
  prod : ls.prod = M
  small : ∀ G ∈ ls, Elementary s G
  contains (i) : t i ∈ s ∧ y i ∈ s ∧ g i ∈ s ∧ L i ∈ s
  mat_mem (i r) : B i r ∈ s ∧ N i r ∈ s

variable {c : Λ →+* T} {s : Set T} {t y g : I → T} {j : T}
variable {p m : ℕ} [Fact p.Prime]


variable {R K : Type} [CommRing R] [Field K]

namespace Wire

variable (w : Wire c s t y g j)

/-! Padding for the implicit lemma. -/

def inc (i : I) : Option I → I ⊕ I :=
  Option.elim' (.inr i) Sum.inl


omit [Fintype I] [DecidableEq I] in
lemma inc_eval {U : Type} (a b : I → U) (i : I) :
    Sum.elim a b ∘ inc i = Option.elim' (b i) a := by
  funext r; cases r <;> rfl

def P' (i : I) := rename (inc i) (w.P i)
def B' : I ⊕ I → I → T := Sum.elim (fun i r => if r = i then 1 else 0) w.B
def L' : I ⊕ I → I → T := Sum.elim 0 (fun i r => if r = i then w.L i else 0)

lemma padded (a b : I ⊕ I) :
    ∑ i, w.L' a i * eval₂Hom c (Sum.elim t y) (pderiv b (w.P' i)) =
      (if b = a then 1 else 0) - ∑ i, if b = Sum.inl i then w.B' a i else 0 := by
  rcases a with i | i
  · cases b <;> simp [L', B']
  simp only [L', B', Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, if_true, P']
  have inj : Function.Injective (inc i) := by
    rintro (_|_) (_|_) <;> simp [inc]
  rcases b with r | r
  · erw [pderiv_rename inj (some r), eval₂Hom_rename, inc_eval, w.d_some]
    simp
  · by_cases h : r = i
    · subst r
      erw [pderiv_rename inj none, eval₂Hom_rename, inc_eval, w.d_none]
      simp
    rw [pderiv_eq_zero_of_notMem_vars]
    · simp [h]
    intro hm
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
    cases x <;> simp [inc, Ne.symm h] at hx

variable [Algebra K R]

lemma eval_map {J U : Type} [CommRing U] (k : Λ →+* U) (d : U →+* R)
    (x : J → R) (P : MvPolynomial J Λ) :
    eval₂Hom d x (map k P) = eval₂Hom (d.comp k) x P := eval₂_map ..

end Wire
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_UniformConcentration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
A slightly stronger version of `LongJets`, allowing the final common image
to have coefficients limited to expressions in **fewer generators** if
the cost-space dimensions compare uniformly (even allowing a bounded dilation
of cost). This will also imply the original.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

def AtScale' (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L)
    (S' : Finset R) (_ : S' ⊆ S)
    (_ : ∃ c ≤ L + 1, ∀ d : ℕ, finrank k (cost k S d) ≤
      (L + 1) * finrank k (cost k S' (c * d : ℕ)))
    {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S' p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f

/-- First take `m` large, then `T` large. -/
def LongJets' : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale' I m p (T * (p : ℝ)^m) L H δ

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_FiberBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Path count applied at all positive-characteristic fibers. There is no
additional good-reduction requirement left here.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

open MvPolynomial Jacobian Jacobian.Count

variable {σ I : Type}

abbrev Mixed (σ I : Type) (m : ℕ) :=
  σ ⊕ I × Fin (m+1)

def baseW {m : ℕ} : Mixed σ I m → ℝ := Sum.elim 1 0

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

section lift

variable [Finite σ] [Fintype I]
variable {δ D : ℝ} {p m : ℕ}


lemma row_bound (e : Exps I m) (hD : 0 ≤ D) (hδ : δ ≤ 1)
    (h : ∀ i, |rowWt p i e - D| ≤ δ * D) :
    Finsupp.weight (fun j => (p : ℝ) ^ (j.2.val + 1)) e ≤ 2 * Fintype.card I * D := by
  have eq : ∑ i, rowWt p i e = Finsupp.weight (fun j => (p : ℝ) ^ (j.2.val + 1)) e := by
    classical
    simp only [rowWt, Finsupp.weight_apply, Finsupp.sum]
    rw [Finset.sum_comm]
    simp [smul_ite]
  rw [← eq, mul_comm 2, mul_assoc]
  refine le_trans (Finset.sum_le_sum (g := fun _ => 2*D) fun i _ => ?_) ?_
  · linarith [(abs_le.mp (h i)).2, mul_le_mul_of_nonneg_right hδ hD]
  · simp


end lift


end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_TransferCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witt transfer to cotangent tensors

We state the production of cotangent tensors by Witt transfer. This needs no
assumption corresponding to log general type. Instead we keep track of
the log-canonical twist via Jacobians.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Module MvPolynomial KaehlerDifferential

/-- Cotangent tensor as polynomial on finitely many velocity slots.
This changes its coefficients from basis b to e. -/
def inBasis {G J M Slots : Type} [Field G] [Fintype J]
    [AddCommGroup M] [Module G M] (b e : Basis J G M) :
    MvPolynomial (Slots × J) G →ₐ[G] MvPolynomial (Slots × J) G :=
  aeval fun (s, i) => ∑ j, C (e.repr (b i) j) * X (s, j)

/-- Generic target presentation (no models):
a `k`-field `F` with pilot coordinates `t` and a list of log differential frames. -/
structure TargetData (k F I A : Type) [Field k] [Field F] [Algebra k F]
    [Fintype I] [DecidableEq I] where
  t : I → F
  b : Basis I F Ω[F⁄k]
  hb : ∀ i, b i = D k F (t i)
  f : A → I → F
  hf : ∀ a i, f a i ≠ 0
  hne : ∀ a, (Matrix.of fun i j => b.coord j (D k F (f a i)) / f a i).det ≠ 0

variable {k F I A : Type} [Field k] [Field F] [Algebra k F]
    [Fintype I] [DecidableEq I]

def TargetData.jac (X : TargetData k F I A) (a : A) : F :=
  (Matrix.of fun i j => X.b.coord j (D k F (X.f a i)) / X.f a i).det

/-- Partial evaluation of the target at the generic point of a source. -/
structure Eval (k F G : Type) [Field k] [Field F] [Field G] [Algebra k F] [Algebra k G] where
  R : Subalgebra k F
  p : R →ₐ[k] G
  g : F → G
  agree : ∀ x : R, g x = p x

variable {G : Type} [Field G] [Algebra k G]

def Eval.Good (v : Eval k F G) (D : Finset F) : Prop :=
  ∀ x ∈ D, x ∈ v.R ∧ x⁻¹ ∈ v.R

/-- One source chart with field coordinates x having formally étale coordinate map,
log frame b. -/
structure Chart (k G J : Type) [Field k] [Field G] [Algebra k G] where
  R : Subalgebra k G
  frac : IsFractionRing R G
  x : J → G
  x_mem : ∀ j, x j ∈ R
  etale : letI := (aeval (fun j => (⟨x j, x_mem j⟩ : R)) :
      MvPolynomial J k →ₐ[k] R).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial J k) R
  x_ne : ∀ j, x j ≠ 0
  b : Basis J G Ω[G⁄k]
  hb : ∀ j, b j = (x j)⁻¹ • D k G (x j)

variable {J : Type} [Fintype J]

/-- A source chart where target coordinates pull back monomially, with specified
denominator budget. -/
structure Mark (X : TargetData k F I A) (D : Finset F) (v : Eval k F G)
    (c : Chart k G J) where
  a : A
  r : G
  r_mem : r ∈ c.R
  r_ne : r ≠ 0
  clears : ∀ z ∈ D, r * v.g z ∈ c.R
  monomial : ∀ i, ∃ u : G, u ≠ 0 ∧ u ∈ c.R ∧ u⁻¹ ∈ c.R ∧
    ∃ e : J → ℕ, v.g (X.f a i) = u * ∏ j, c.x j ^ e j

/-- Arbitrarily large cotangent tensors with the given budget at all source charts,
up to loss in fixed finitely-generated modules. -/
def Supply {X : TargetData k F I A} {D : Finset F} {v : Eval k F G}
    (L N : ℕ) (b : Basis J G Ω[G⁄k]) {B : Type}
    (c : B → Chart k G J) (m : ∀ i, Mark X D v (c i)) : Prop :=
  ∃ s : Finset G, ∀ T₀ : ℕ, ∃ T ≥ T₀,
    ∃ (Slots : Type) (_ : Fintype Slots) (P : MvPolynomial (Slots × J) G),
      P ≠ 0 ∧ P.totalDegree ≤ N * T ∧
      ∀ i d, (v.g (X.jac (m i).a) ^ L * (m i).r) ^ T *
          coeff d (inBasis b (c i).b P) ∈
        Submodule.span (c i).R (s : Set G)

/--
Witt input at a fixed target.

`D` prescribes finitely many denominators, to be paid for on the source.
`E`, allowed to depend on the tolerance `1 / L`, prescribes the open.
Neither `D`, `E`, nor the degree bound `N` may depend on the source!
-/
def Transfer (X : TargetData k F I A) : Prop :=
  ∃ D : Finset F, ∀ L : ℕ, 0 < L →
    ∃ (E : Finset F) (N : ℕ),
      ∀ {G J B : Type} [Field G] [Algebra k G] [Algebra.EssFiniteType k G]
        [Fintype J] [Fintype B] [Nonempty B]
        (v : Eval k F G), v.Good D → v.Good E →
      ∀ (b : Basis J G Ω[G⁄k]) (c : B → Chart k G J) (m : ∀ i, Mark X D v (c i)),
        Supply L N b c m

def TransferTheorem : Prop :=
  ∀ {k F I A : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [Nonempty A]
    (X : TargetData k F I A), Transfer X

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_JetPullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Pullback and symbol (interface)

Given a list of charts of a source field, we ask for Witt lifts and a
symbol extraction property. These are meant to have freely prescribed
jets of the log coordinates, though we don't need the prescription in
the interface. All the special-characteristic assertions use the
given reduction (`ExtensionDatum`); no whole variety in positive
characteristic is needed.

See [L] §2 (lemma "Witt filtration"), §5 (yielding equation
"spread-symbol"). Here instead of bundles, log bases are specified,
and twisting is encoded by explicit bounds on coefficients. Regularity
statements meant to hold on spreading out become complexity bounds in
terms of fixed chart generators, compatible with `GoodExtraction`.

Our lift, on each chart, takes the field and produces a sequence
of Witt vectors, using polynomial coefficients in velocity variables
(Y, one copy of the chart indices for each positive Witt slot).
"Witness" allows extraction of tensors from a polynomial in lifts of
field elements, provided this evaluation has the desired nonvanishing
and bounds. The charts to be used, the functions to be substituted
in this polynomial, and the twist factors can all depend on the source.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets

open Filter MvPolynomial
open KaehlerDifferential Module

variable {k : Type} [Field k] {U : UltraDatum k}
variable {G : Type} [Field G] [Algebra k G]

abbrev Slots (s : ℕ) := {j : Fin s // 0 < j.val}
abbrev Vel (E : ExtensionDatum U G) (J : Type) (s : ℕ) (i : U.I) :=
  MvPolynomial (Slots s × J) (E.G' i)

variable {J B : Type} {s : ℕ} {E : ExtensionDatum U G}

/-- Velocity energy. -/
def Ewt (p : ℕ) (t : Slots s × J) : ℝ :=
  (t.1.val.val : ℝ) * (p : ℝ) ^ t.1.val.val

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_FreeLifts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free Witt lift on each chart

We construct the scalar lift and free Witt lifts, with uniqueness for the latter.
These lifts go directly into ultraproducts of rings; their local growth
properties (slot **energy** bound; coefficient-cost bound) are checked by
lifting through suitable **subrings**.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
open Filter hiding mk
open MvPolynomial
open Ultrafield (mk mk_rep mk_eq_mk)
variable {k G : Type} [Field k] [Field G] [Algebra k G] {U : UltraDatum k}
variable {J : Type} {s : ℕ} {E : ExtensionDatum U G}

/-! ## Elementary ultraproduct helpers -/

section
variable {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, CommRing (F i)]

theorem mk_mule (x y : ∀ i, F i) :
    mk (u := u) (fun i => x i * y i) = mk x * mk y := map_mul mk x y
theorem mk_adde (x y : ∀ i, F i) :
    mk (u := u) (fun i => x i + y i) = mk x + mk y := map_add mk x y
theorem mk_zeroe : mk (u := u) (fun i => (0 : F i)) = 0 := map_zero mk
theorem mk_onee : mk (u := u) (fun i => (1 : F i)) = 1 := map_one mk

theorem ev_eq_mk {x : Ultrafield u F} {y : ∀ i, F i} :
    x = mk y ↔ ∀ᶠ i in u, x.rep i = y i := by
  rw [← mk_eq_mk, mk_rep]

theorem map_rep {R : ι → Type} [∀ i, CommRing (R i)] (f : ∀ i, F i →+* R i) (x : Ultrafield u F) :
    mk (fun i => f i (x.rep i)) = Ultrafield.map f x := by
  rw [← Ultrafield.map_mk, mk_rep]

theorem ev_add (x y : Ultrafield u F) : ∀ᶠ i in u, (x+y).rep i = x.rep i + y.rep i := by
  rw [← ev_eq_mk, mk_adde, mk_rep, mk_rep]

theorem ev_mul (x y : Ultrafield u F) : ∀ᶠ i in u, (x*y).rep i = x.rep i * y.rep i := by
  rw [← ev_eq_mk, mk_mule, mk_rep, mk_rep]

end

theorem red_inv (E : ExtensionDatum U G) (g : G) :
    ∀ᶠ i in U.u, E.red i (g⁻¹) = (E.red i g)⁻¹ := by
  rw [← mk_eq_mk, E.mk_red, map_inv₀, ← E.mk_red, ← Ultrafield.mk_inv]
  rfl

/-! ## Scalar lift -/

/-! ## Formal lifting tools -/

section
variable {A T R : Type} [CommRing A] [CommRing T] [CommRing R] [Algebra k A]

def Frame (k : Type) [Field k] [Algebra k A] (x : J → A) : Prop :=
  letI := (aeval x : MvPolynomial J k →ₐ[k] A).toRingHom.toAlgebra
  Algebra.FormallyEtale (MvPolynomial J k) A

lemma frame_lift {x : J → A} (h : Frame k x) (q : T →+* R)
    (hq : IsNilpotent (RingHom.ker q)) (f : A →+* R) (hf : ∀ a, f a ∈ q.range)
    (c : k →+* T) (y : J → T)
    (hc : ∀ a, f (algebraMap k A a) = q (c a)) (hy : ∀ j, f (x j) = q (y j)) :
    ∃ g : A →+* T, (∀ a, q (g a) = f a) ∧
      (∀ a, g (algebraMap k A a) = c a) ∧ (∀ j, g (x j) = y j) := by
  let := (aeval x : MvPolynomial J k →ₐ[k] A).toRingHom.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial J k) A := h
  let := (eval₂Hom c y).toAlgebra
  let := (q.rangeRestrict.comp (eval₂Hom c y)).toAlgebra
  have eq : f.comp (aeval x).toRingHom = q.comp (eval₂Hom c y) := by
    refine ringHom_ext (fun a => ?_) (fun j => ?_)
    · simpa using hc a
    · simpa using hy j
  let f' : A →ₐ[MvPolynomial J k] q.range :=
    ⟨f.codRestrict _ hf, fun p => Subtype.ext (RingHom.congr_fun eq p)⟩
  let q' : T →ₐ[MvPolynomial J k] q.range := ⟨q.rangeRestrict, fun _ => rfl⟩
  have hsur : Function.Surjective q' := q.rangeRestrict_surjective
  have hk : IsNilpotent (RingHom.ker q') := by
    change IsNilpotent (RingHom.ker q.rangeRestrict)
    rwa [RingHom.ker_rangeRestrict]
  let g := Algebra.FormallySmooth.liftOfSurjective f' q' hsur hk
  have hg (p : MvPolynomial J k) : g.toRingHom (aeval x p) = eval₂Hom c y p := g.commutes p
  refine ⟨g.toRingHom, fun a => congrArg Subtype.val
    (Algebra.FormallySmooth.liftOfSurjective_apply f' q' hsur hk a), fun a => ?_, fun j => ?_⟩
  · simpa only [aeval_C, eval₂Hom_C] using hg (C a)
  · simpa using hg (X j)

lemma frame_ext {x : J → A} (h : Frame k x) (q : T →+* R)
    (hq : IsNilpotent (RingHom.ker q)) {f g : A →+* T}
    (hbase : ∀ a, q (f a) = q (g a))
    (hc : ∀ a, f (algebraMap k A a) = g (algebraMap k A a))
    (hx : ∀ j, f (x j) = g (x j)) : f = g := by
  let := (aeval x : MvPolynomial J k →ₐ[k] A).toRingHom.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial J k) A := h
  let := (g.comp (algebraMap (MvPolynomial J k) A)).toAlgebra
  have eq : f.comp (aeval x : MvPolynomial J k →ₐ[k] A).toRingHom =
      g.comp (aeval x).toRingHom := by
    refine ringHom_ext (fun a => ?_) (fun j => ?_)
    · simpa using hc a
    · simpa using hx j
  let f' : A →ₐ[MvPolynomial J k] T := ⟨f, RingHom.congr_fun eq⟩
  let g' : A →ₐ[MvPolynomial J k] T := ⟨g, fun _ => rfl⟩
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext' q hq f' g' hbase)

lemma nil_comp (q : T →+* R) (hq : IsNilpotent (RingHom.ker q)) (S : Subring T) :
    IsNilpotent (RingHom.ker (q.comp S.subtype)) := by
  have le : Ideal.map S.subtype (RingHom.ker (q.comp S.subtype)) ≤ RingHom.ker q :=
    Ideal.map_le_iff_le_comap.mpr (fun _ ha => ha)
  obtain ⟨n, hn⟩ := hq
  have hn' := Ideal.pow_right_mono le (n := n)
  rw [hn, ← Ideal.map_pow] at hn'
  exact ⟨n, (Ideal.map_eq_bot_iff_of_injective S.subtype_injective).mp (eq_bot_iff.mpr hn')⟩

/-- Lift in a smaller subring; then apply uniqueness. -/
lemma frame_mem {x : J → A} (h : Frame k x) (q : T →+* R)
    (hq : IsNilpotent (RingHom.ker q)) (S : Subring T) (f : A →+* T)
    (hf : ∀ a, ∃ t ∈ S, q t = q (f a))
    (hc : ∀ a, f (algebraMap k A a) ∈ S)
    (hx : ∀ j, f (x j) ∈ S) (a : A) : f a ∈ S := by
  let q' := q.comp S.subtype
  have hf' : ∀ b, q (f b) ∈ q'.range := fun b =>
    let ⟨t, ht, e⟩ := hf b
    ⟨⟨t, ht⟩, e⟩
  obtain ⟨g, hg, cg, xg⟩ := frame_lift h q' (nil_comp q hq S) (q.comp f) hf'
    ((f.comp (algebraMap k A)).codRestrict S hc) (fun j => ⟨_, hx j⟩)
    (fun _ => rfl) (fun _ => rfl)
  have e : S.subtype.comp g = f := frame_ext h q hq hg
    (fun b => congrArg Subtype.val (cg b)) (fun j => congrArg Subtype.val (xg j))
  rw [← e]
  exact (g a).property

end

def xR (c : Chart k G J) (j : J) : c.R := ⟨_, c.x_mem j⟩

/-! ## Free lifts -/

def incl : G →+* Ultrafield U.u (Vel E J s) :=
  (Ultrafield.map fun _ => C).comp E.incl

lemma incl_app (g : G) : incl g = mk (u := U.u)
    (fun i => (C (E.red i g) : Vel E J s i)) := (map_rep _ _).symm

/-! ## Energy -/

/-! ## Growth -/

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_QuantitativeShift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.QuantitativeShift

variable {B : Type} [CommRing B]

section

/-- A Henselian property stated as fixed point existence. -/
def Solves (A : Subring B) (τ : B) : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (c : ι → B), (∀ i, c i ∈ A) →
    ∃ z ∈ A, z = 1 + τ * ∑ i, c i * z ^ d i

variable {F I : Type} [Field F]

/-- Finite denominator test allowing controlled perturbation on S.
The coordinate ring R also belongs to the test; inside F,
`S ⊆ D` and D generates R as a k-algebra. -/
structure Test (k : Type) [Field k] [Algebra k F] (t : I → F) (S : Finset F) where
  R : Subalgebra k F
  D : Finset F
  generates : Algebra.adjoin k (D : Set F) = R
  covers : S ⊆ D
  coord : I → R
  val_coord : ∀ i, (coord i : F) = t i
  shift {B : Type} [CommRing B] (A : Subring B) (τ b : B) (δ : I → B) (φ : R →+* B) :
    τ ∈ A → b ∈ A → (∀ i, δ i ∈ A) → Solves A τ → Solves ⊤ τ →
    (∀ x : R, (x : F) ∈ D → b * φ x ∈ A) →
    ∃ ψ : R →+* B,
      (∀ c : k, ψ (algebraMap k R c) = φ (algebraMap k R c)) ∧
      (∀ i, ψ (coord i) = φ (coord i) + τ * b^2 * δ i) ∧
      (∀ x : R, (x : F) ∈ S → ∃ a ∈ A, ψ x = φ x + τ * b * a)

end -- public section

/-! ## A smooth ring in the target field -/

/-! ## The solvability property -/

variable {A : Subring B} {τ : B}

-- Restricted product.
open Filter

section Restricted

variable {ι : Type} (l : Filter ι)
variable {D : ι → Type} [∀ i, CommRing (D i)] (A : ∀ i, Subring (D i))

def restricted : Subring (∀ i, D i) where
  carrier := {x | ∀ᶠ i in l, x i ∈ A i}
  zero_mem' := .of_forall fun _ => zero_mem _
  one_mem' := .of_forall fun _ => one_mem _
  add_mem' hx hy := (hx.and hy).mono fun _ h => add_mem h.1 h.2
  mul_mem' hx hy := (hx.and hy).mono fun _ h => mul_mem h.1 h.2
  neg_mem' hx := hx.mono fun _ => neg_mem

end Restricted

/-! ## From denominator control everywhere to finite tests -/

variable {k R I : Type} [Field k] [CommRing R] [Algebra k R]

-- `Payload` bundles parameters for the shifting operation.
structure Payload (R I : Type) [CommRing R] where
  B : Type
  [inst : CommRing B]
  A : Subring B
  τ : B
  b : B
  δ : I → B
  φ : R →+* B
  hτ : τ ∈ A
  hb : b ∈ A
  hδ : ∀ i, δ i ∈ A
  solve : Solves A τ

attribute [local instance] Payload.inst

def Payload.Moves (P : Payload R I) (k : Type) [Field k] [Algebra k R]
    (t : I → R) (S : Set R) : Prop :=
  ∃ ψ : R →+* P.B,
    (∀ c : k, ψ (algebraMap k R c) = P.φ (algebraMap k R c)) ∧
    (∀ i, ψ (t i) = P.φ (t i) + P.τ * P.b^2 * P.δ i) ∧
    (∀ x ∈ S, ∃ a ∈ P.A, ψ x = P.φ x + P.τ * P.b * a)

/-! ## The actual shift in a Henselian setting -/

open MvPolynomial

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.QuantitativeShift
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_Increments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moving the argument by a Witt increment

The one-parameter translation `move f a` is the polynomial f sampled at
`z + [t] a`, a polynomial in t and in the slots of z. We will use it with
coefficients in different ground rings.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

variable {σ k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable {p s : ℕ} [Fact p.Prime]

def size (p : ℕ) (m : σ × Fin s →₀ ℕ) : ℕ :=
  Finsupp.weight (fun i => p ^ i.2.val) m

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_TaylorBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor coefficient charge estimate (internal calculation)

We work with functions on an infinitesimal disk, i.e., truncated
polynomials with a charge bound that is allowed to grow linearly in
the truncation variable. Contraction by [Z] (Teichmüller of that
variable) can pay Witt charge. This will let us safely solve implicit
problems without a dependence on truncation order.

The estimate derives a charge bound for a Taylor coefficient of the
pilot, assuming bounds satisfied by the inputs and the certificate
identity on the disk.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Polynomial

/-- Truncated polynomial ring. -/
def Disk (R : Type) [CommRing R] (P : ℕ) : Type :=
  R[X] ⧸ Ideal.span ({X^P} : Set R[X])

section
variable {k R : Type} [CommRing k] [CommRing R] {P : ℕ}

namespace Disk

@[no_expose] instance instCommRing : CommRing (Disk R P) := by unfold Disk; infer_instance

def mk : R[X] →+* Disk R P := Ideal.Quotient.mk _

def embed : R →+* Disk R P := mk.comp C

-- Scoped to the disk calculation; don't rely on definitional compatibility
-- with other actions (e.g. of ℤ).
@[no_expose] scoped instance instAlgebra [Algebra k R] : Algebra k (Disk R P) :=
  (embed.comp (algebraMap k R)).toAlgebra

/-- Translation parameter. -/
def Z : Disk R P := mk X

/-- Disk filtration, with slope `a`. -/
def charge (c : Charge R) (a P : ℕ) : Charge (Disk R P) where
  ok d x := ∃ f, mk f = x ∧ (c.poly a).ok d f
  mono' := by
    rintro _ _ _ ⟨f, rfl, hf⟩ h
    exact ⟨_, rfl, hf.mono h⟩
  add' := by
    rintro _ _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨_, map_add _ _ _, hf.add hg⟩
  zero' := ⟨_, map_zero _, (c.poly a).zero⟩
  neg' := by
    rintro _ _ ⟨f, rfl, hf⟩
    exact ⟨_, map_neg _ _, hf.neg⟩
  one' := ⟨_, map_one _, (c.poly a).one⟩
  mul' := by
    rintro _ _ _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨_, map_mul _ _ _, hf.mul hg⟩

variable {c c' : Charge R} {a a' n : ℕ}

lemma charge_mono (h : ∀ d x, c.ok d x → c'.ok d x) (ha : a ≤ a')
    {x : Disk R P} (hx : (charge c a P).ok n x) :
    (charge c' a' P).ok n x := by
  obtain ⟨f, hf, ok⟩ := hx
  exact ⟨f, hf, fun i => (h _ _ (ok i)).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right i ha) _)⟩

/-! ## Cancellation of the low-degree denominator cost -/

/-! ## Taylor coefficient -/

end Disk
end

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_GrowthRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The growth ring for translations

We work with truncated Witt vectors, disk variable Z truncated to
order P = p^m (so we can read Taylor coefficients below P).
Here we set up, inside the ultraproduct of the Witt rings, the
subring of Witt elements with coefficient growth O(p^j + n)
at slot j, degree n in Z. This is with respect to a chart ring R
in the source field. We refer to membership as integrality.
We prove a Henselian property at [Z] for both rings.

We also set up how the lift from Jets fits with this ring,
including log integrality.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Translation

open Filter MvPolynomial Jets
open scoped Disk

variable {k G : Type} [Field k] [Field G] [Algebra k G] {U : UltraDatum k}

section

variable (E : ExtensionDatum U G) (J : Type) (m : ℕ)

/-- Component rings and the ambient Witt ultraproduct. -/
abbrev D (i : U.I) := Disk (Vel E J (m+1) i) (U.p i ^ m)

/-- Budget parameters for growth over R:
a finite set in R and a natural number. -/
abbrev Budget (R : Subalgebra k G) := Finset R × ℕ

variable {R : Subalgebra k G}

def Budget.boxSet (b : Budget R) : Finset G := b.1.map ⟨_, Subtype.val_injective⟩

/-- Velocity polynomial charge induced by the box filtration. -/
def vcharge (b : Budget R) (i : U.I) : Charge (Vel E J (m+1) i) :=
  (Charge.powers (E.box b.boxSet i)
    (by exact Submodule.subset_span (Set.mem_insert _ _))).mv _

end

/-! ## Henselian property by internal iteration -/

/-! ## Teichmüller of base -/

/-! ## Jets inclusion -/

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Translation
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_ScalarProbes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar probes

We prove existence of bounded probes given a reduction with a suitable
transcendence basis (we only require that its lifts be algebraically
independent at each index).

Set A = k[T] for variables indexing that basis, K = k(T) a subfield of G,
B the internal polynomials of degree O(q), with A acting by q-powers.
First obtain probes with values in K by lifting our polynomial probes
for A → B. These are controlled on the B-span of a finite list of elements
of G spanning over K. We prove an expansion lemma: after clearing
denominators any internal box lies in that B-span, with controlled degrees.
Thus these probes send boxes to finite-dimensional k-vector spaces.

Finally pass from K to G by a finite-extension device.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
open Filter MvPolynomial


section Expansion

variable {k G σ ι : Type} [Field k] [Field G] [Algebra k G] [Fintype ι]

/-- Combinations of e with coefficients of bounded polynomial degree. -/
def combos (ev : MvPolynomial σ k →ₐ[k] G) (e : ι → G) (n : ℕ) : Submodule k G where
  carrier := {x | ∃ b : ι → MvPolynomial σ k, (∀ l, (b l).totalDegree ≤ n) ∧
    x = ∑ l, ev (b l) * e l}
  zero_mem' := ⟨fun _ => 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨fun l => b l + c l,
      fun l => (totalDegree_add ..).trans (max_le (hb l) (hc l)),
      by simp [add_mul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro a _ ⟨b, hb, rfl⟩
    exact ⟨fun l => a • b l, fun l => (totalDegree_smul_le ..).trans (hb l),
      by simp [Finset.smul_sum]⟩

end Expansion

variable {k G : Type} [Field k] [Field G] [Algebra k G]
  {U : UltraDatum k} {E : ExtensionDatum U G}
variable {σ : Type}

def evU (ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] E.G' i) :
    InternalPolynomial σ U.u U.k' →+* Ultrafield U.u E.G' :=
  Ultrafield.map (fun i => (ev i).toRingHom)

local notation "A" => MvPolynomial σ k

/-- Compatibility of internal evaluation with reduction and standard
polynomials. -/
def Compatible (K : Type) [Field K] [Algebra A K] [Algebra K G]
    (ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] E.G' i) : Prop :=
  ∀ p, E.incl (algebraMap K G (algebraMap A K p)) =
    evU ev (standard σ U.incl p)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Growth
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_IndependentReductions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Construction of independent reductions; proof of the reduction principle

Includes a code adaptation (ultraproduct algebraically closed) from
`Transcendence.Deep.Primitive.UltraPair`.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
namespace Growth

open Filter MvPolynomial

variable {k G : Type} [Field k] [Field G] [Algebra k G]
variable (U : UltraDatum k) {σ : Type}

local notation "Uk" => Ultrafield U.u U.k'

section InternalVars
variable {F : U.I → Type} [∀ i, Field (F i)] [∀ i, Algebra (U.k' i) (F i)]
variable (ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] F i)

/-- Natural inclusion on the internal fields. -/
def base (F : U.I → Type) [∀ i, Field (F i)] [∀ i, Algebra (U.k' i) (F i)] :
    Uk →+* Ultrafield U.u F :=
  Ultrafield.map (fun i => algebraMap (U.k' i) (F i))

def vars : σ → Ultrafield U.u F :=
  fun s => Ultrafield.mk (fun i => ev i (X s))

end InternalVars

def Realizes (E : ExtensionDatum U G) (t : σ → G) : Prop :=
  ∃ ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] (E.G' i),
    (∀ i, Function.Injective (ev i)) ∧ E.incl ∘ t = vars U ev

end Growth

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_LeadingForm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Leading piece of the jet polynomial

For substitutions respecting energy, leading forms with respect to
the weights `energy - 1` transform just by the same-level linear
terms. More precisely, this gives the transformation rule at the
given top weight (thus giving the new leading form if nonzero).
These new weights refine the comparison against individual variables:
under the energy condition, each variable must go to a linear combination
of variables of its level plus lower-weight terms (see `classify`);
we don't need a refinement of a monomial order.

When as in our application the same-level linear terms involve Frobenius,
we further compose leading forms with variable-wise powers ("stretch"),
giving a transformation by plain linear substitution. This is the
polynomial-level calculation, not yet using any ultraproducts.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
open MvPolynomial

variable {J R : Type} {s p : ℕ} [CommRing R]

/-! ## Top at a weight bound -/

section
variable {σ : Type} {w : σ → ℝ} {d e : ℝ} {f g : MvPolynomial σ R}

abbrev piece (w : σ → ℝ) (d : ℝ) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  weightedHomogeneousComponent w d

theorem coeff_piece (m : σ →₀ ℕ) :
    MvPolynomial.coeff m (piece w d f) =
      if Finsupp.weight w m = d then MvPolynomial.coeff m f else 0 :=
  coeff_weightedHomogeneousComponent ..

end

/-! ## Variable-wise expansion -/

section
variable {σ : Type} (k : σ → ℕ)

def stretch : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X i ^ k i


def scale : (σ →₀ ℕ) →+ (σ →₀ ℕ) where
  toFun m := Finsupp.onFinset m.support (fun i => k i * m i) (by simp)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

end

/-! ## Refining energy -/

local notation "Vars" => Slots s × J


def fine (p : ℕ) : Vars → ℝ := Ewt p - 1
def kpow (p : ℕ) (v : Vars) : ℕ := p ^ v.1.val.val

/-! ## The symbol -/

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_WittTransfer_NegativeTwists
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Negative twists on target Witt jets: statement

Our construction for [L, §§2–4], sharing machinery with the theorem A
argument. At the function field of the target
we use finitely many frames. We produce one polynomial in Witt slots
of the pilot coordinates t. It has, in each chart, expressions using:
* the Jacobian factor,
* log-slot polynomials with coefficients of small degree in a fixed list
  of rational functions S.

Thus it lives in a power of minus log canonical up to a small error. The
expressions actually agree on all lifts of the finite-type coordinate
ring k[S] (not only at the generic point). We formulate this on an
ultraproduct so we can use actual ring maps from k[S], without having
to coordinate explicit reductions between modules of this proof.

We also provide the exceptional polynomial for low index. Since the pilot
expression involves only t, no norm/degree estimate for projection
from a general X to affine space is needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
open Filter MvPolynomial

variable {k F I A : Type} [Field k] [Field F] [Algebra k F]
  [Fintype I] [DecidableEq I]

/-- Functions needed by the chart identities are among the allowed
denominators. -/
structure Covers (X : TargetData k F I A) (S : Finset F) : Prop where
  pilot : ∀ j, X.t j ∈ S
  chart : ∀ a j, X.f a j ∈ S
  inv : ∀ a j, (X.f a j)⁻¹ ∈ S
  jac : ∀ a, X.jac a ∈ S
  jac_inv : ∀ a, (X.jac a)⁻¹ ∈ S

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Foliation_Algebraicity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Foliation algebraicity and slope transfer

This is an elementary Wronskian implementation of the slope step
of [CV]. Here `T` means the vector space of derivations.
It replaces sheaf slope theory by vector space slope theory.
-/

section

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]

/-- Strict seminorm in the sense of approximability by the value group.
Implies positivity on nonzero vectors (not to be confused with `Nondegenerate`). -/
def UltrametricSeminorm.Strict {v : AbsoluteValue K ℝ} {E : Type} [AddCommGroup E] [Module K E]
    (p : UltrametricSeminorm v E) : Prop :=
  ∀ x, x ≠ 0 → ∀ c : ℝ, 1 < c → ∃ a : K, p x ≤ v a ∧ v a < c * p x

/-- Transfer from the top degree bounds along algebraically independent tuples
to nonnegativity of all tangent quotient slopes.
A mild regularity hypothesis on the metric: local unit derivations preserve
the valuation ring and are closed under Lie bracket. -/
def Foliation.Transfer : Prop :=
  ∀ (k K V : Type) [Field k] [Field K] [Algebra k K] [CharZero K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (m : AdelicMetric G (Derivation k K K)),
    m.Good →
    (∀ᵐ v ∂G.μ, (m v).Strict ∧
      (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
      (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1)) →

    (∀ (I : Type) [Fintype I] (x : I → K), AlgebraicIndependent k x →
      ∀ S : Submodule K (Derivation k K K),
        (∀ D : Derivation k K K, D ∈ S ↔ ∀ i, D (x i) = 0) →
        (m.sub S).deg ≤ m.deg) →
    m.MinGE 0

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Foliation_Wronskian
attribute [-instance] _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multidirectional Wronskians

Generic-leaf differential algebra for the first-integrals step of cotangent slope
transfer (compare the foliation step in [CV], section "From canonical degrees
to cotangent slopes"). Here we prepare a direct proof of algebraicity in the
positive-minimum-slope situation.
-/

noncomputable section
open Module Function
namespace OAI.NumberTheory.Vojta.Geometry.Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {P : Submodule K (Derivation k K K)} {ι : Type}

@[expose] def constants (P : Submodule K (Derivation k K K)) :
    IntermediateField k K where
  carrier := {x | ∀ d : P, d.1 x = 0}
  add_mem' hx hy d := by rw [map_add, hx d, hy d, add_zero]
  mul_mem' hx hy d := by rw [Derivation.leibniz, hx d, hy d]; simp
  algebraMap_mem' x d := by simp
  inv_mem' x hx d := by rw [Derivation.leibniz_inv, hx d]; simp


@[expose] def Involutive (P : Submodule K (Derivation k K K)) : Prop :=
  ∀ d e : P, ⁅d.1, e.1⁆ ∈ P

section Multi
variable [Finite ι] {E : Type} [AddCommGroup E] [Module K E]

lemma exists_on_generators (m : MultilinearMap K (fun _ : ι ↦ E) K)
    (s : ι → Set E) (x : ι → E) (hx : ∀ i, x i ∈ Submodule.span K (s i))
    (h : m x ≠ 0) : ∃ y : ι → E, (∀ i, y i ∈ s i) ∧ m y ≠ 0 := by
  classical
  cases nonempty_fintype ι
  suffices ∀ S : Finset ι, ∃ y : ι → E, (∀ i ∈ S, y i ∈ s i) ∧
      (∀ i ∉ S, y i = x i) ∧ m y ≠ 0 by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨x, by simp, by simp, h⟩
  | @insert i S hi ih =>
    obtain ⟨y, hy, hy', h⟩ := ih
    obtain ⟨z, hz, h⟩ : ∃ z ∈ s i, m (update y i z) ≠ 0 := by
      by_contra! bad
      have mem := Submodule.span_le (p := LinearMap.ker (m.toLinearMap y i)) |>.mpr
        (show s i ⊆ _ from fun z hz ↦ bad z hz)
      exact h (by simpa [← hy' i hi] using show m (update y i (x i)) = 0 from mem (hx i))
    refine ⟨_, ?_, ?_, h⟩ <;> intro j hj <;> by_cases hj' : j = i <;> simp_all [update_of_ne]

end Multi

/-! Symbol rows. -/
variable (P)

/-- The row of derivatives of the functions f along a word (rightmost operator first). -/
@[expose] def row (f : ι → K) : List P → ι → K
| [] => f
| d :: l => fun i ↦ d.val (row f l i)

variable (f : ι → K)

def lower (n : ℕ) :=
  Submodule.span K {x | ∃ l, x = row P f l ∧ l.length < n}

lemma row_lower (l : List P) {n} (h : l.length < n) :
    row P f l ∈ lower P f n := Submodule.subset_span ⟨l, rfl, h⟩

lemma lower_mono : Monotone (lower P f) := by
  intro n m h
  refine Submodule.span_mono ?_
  rintro _ ⟨l, rfl, hl⟩
  exact ⟨l, rfl, hl.trans_le h⟩

lemma diff_lower (d : P) {n : ℕ} {x : ι → K} (hx : x ∈ lower P f n) :
    (fun i ↦ d.val (x i)) ∈ lower P f (n+1) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, rfl, hl⟩ := h
    exact row_lower P f (d :: l) (by simpa using hl)
  | zero => simp only [Pi.zero_apply, map_zero]; exact (lower P f _).zero_mem
  | add _ _ _ _ hx hy => simp only [Pi.add_apply, map_add]; exact add_mem hx hy
  | smul a x h hx =>
    have hy := Submodule.smul_mem (lower P f _) (d.val a) (lower_mono P f n.le_succ h)
    convert! add_mem (Submodule.smul_mem _ a hx) hy using 1
    all_goals try with_reducible_and_instances rfl
    ext; simp [Derivation.leibniz, mul_comm]


lemma push (d : P) {n : ℕ} (a : K) {x y : ι → K}
    (hy : y ∈ lower P f (n+1)) (h : x - a • y ∈ lower P f n) :
    (fun i ↦ d.val (x i)) - a • (fun i ↦ d.val (y i)) ∈ lower P f (n+1) := by
  convert! add_mem (diff_lower P f d h) (Submodule.smul_mem _ (d.val a) hy) using 1
  all_goals try with_reducible_and_instances rfl
  ext; simp [Derivation.leibniz] <;> ring

lemma row_add (l r : List P) (x y : P) :
    row P f (l ++ (x+y) :: r) = row P f (l ++ x :: r) + row P f (l ++ y :: r) := by
  induction l with
  | nil => ext; simp [row]
  | cons d l ih => ext; simp [row, ih]

lemma row_smul_dir (l r : List P) (a : K) (x : P) :
    row P f (l ++ (a • x) :: r) - a • row P f (l ++ x :: r) ∈
      lower P f (l ++ x :: r).length := by
  induction l with
  | nil =>
    simp only [List.nil_append, row]
    convert! (lower P f _).zero_mem using 1
    all_goals try with_reducible_and_instances rfl
    ext; simp
  | cons d l ih => exact push P f d a (row_lower P f _ (Nat.lt_succ_self _)) ih


/-! Wronskian determinant and extracting its leading tensor. -/
variable [Fintype ι] [DecidableEq ι]

abbrev det : MultilinearMap K (fun _ : ι ↦ ι → K) K :=
  Matrix.detRowAlternating.toMultilinearMap

/-- The Wronskian determinant, specified by one word for each row. -/
@[expose] def wr (w : ι → List P) : K :=
  (Matrix.of fun i ↦ row P f (w i)).det

def Vanish (n : ℕ) : Prop :=
  ∀ w : ι → List P, (∑ i, (w i).length) < n → wr P f w = 0


lemma det_zero (n : ι → ℕ) (h : Vanish P f (∑ i, n i)) {x : ι → ι → K}
    (hx : ∀ i, x i ∈ lower P f (n i + 1)) (j : ι) (hj : x j ∈ lower P f (n j)) :
    det x = 0 := by
  by_contra hn
  let m i := if i = j then n i else n i + 1
  have hx' (i) : x i ∈ lower P f (m i) := by
    by_cases he : i = j
    · simpa [m, he] using hj
    · simpa [m, he] using hx i
  obtain ⟨y, hy, hn⟩ := exists_on_generators det _ x hx' hn
  choose w hw hl using hy
  apply hn
  rw [funext hw]
  apply h
  refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ _, by simpa [m] using hl j⟩
  intro i _
  have := hl i
  unfold m at this
  split at this <;> omega

lemma det_congr (n : ι → ℕ) (h : Vanish P f (∑ i, n i)) {x y : ι → ι → K}
    (hx : ∀ i, x i ∈ lower P f (n i + 1)) (hy : ∀ i, y i - x i ∈ lower P f (n i)) :
    det y = det x := by
  rw [← sub_add_cancel y x, MultilinearMap.map_add_univ, Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    refine det_zero P f n h ?_ j (by simpa [hj] using hy j)
    intro i

    by_cases hi : i ∈ s
    · simpa [hi] using lower_mono P f (Nat.le_succ _) (hy i)
    · simpa [hi] using hx i
  · simp


lemma split_word {α : Type} {n : ℕ} (v : Fin n → α) (i : Fin n) :
    ∃ l r, ∀ x, List.ofFn (update v i x) = l ++ x :: r := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      exact ⟨[], List.ofFn (fun i ↦ v i.succ), fun x ↦ by simp [List.ofFn_succ]⟩
    | succ i =>
      obtain ⟨l, r, hr⟩ := ih (fun i ↦ v i.succ) i
      refine ⟨v 0 :: l, r, fun x ↦ ?_⟩
      rw [List.ofFn_succ, List.cons_append, ← hr]
      have : (fun j ↦ update v i.succ x j.succ) = update (fun i ↦ v i.succ) i x := by
        ext j
        by_cases e : j = i
        · simp [e]
        · simp [update_of_ne, e]
      rw [this]
      simp [update_of_ne (Ne.symm (Fin.succ_ne_zero i))]

section
variable (n : ι → ℕ)

def rows (v : (Σ i, Fin (n i)) → P) (i : ι) : ι → K :=
  row P f (List.ofFn (fun j ↦ v ⟨i, j⟩))

omit [Fintype ι] in
lemma rows_update (v : (Σ i, Fin (n i)) → P) (j : Σ i, Fin (n i)) (x : P) :
    rows P f n (update v j x) = update (rows P f n v) j.1
      (row P f (List.ofFn (update (fun t ↦ v ⟨j.1, t⟩) j.2 x))) := by
  unfold rows
  funext i
  by_cases h : i = j.1
  · subst i
    rw [update_self]
    congr 2
    funext k
    cases j
    simp [update_apply]
  · rw [update_of_ne h]
    congr 2
    funext k
    exact update_of_ne (fun e ↦ h (congrArg Sigma.fst e)) _ _

def tensor (h : Vanish P f (∑ i, n i)) :
    MultilinearMap K (fun _ : (Σ i, Fin (n i)) ↦ ↥P) K := .mk'
  (fun v ↦ det (rows P f n v))
  (by
    intro v j x y
    obtain ⟨l, r, hl⟩ := split_word (fun t ↦ v ⟨j.1, t⟩) j.2
    simp only [rows_update, hl, row_add, MultilinearMap.map_update_add])
  (by
    intro v j a x
    obtain ⟨l, r, hl⟩ := split_word (fun t ↦ v ⟨j.1, t⟩) j.2
    have hlen : (l ++ x :: r).length = n j.1 := by rw [← hl, List.length_ofFn]
    rw [rows_update, rows_update, hl, hl, ← det.map_update_smul]
    apply det_congr P f n h
    · intro i
      by_cases hi : i = j.1
      · rw [hi, update_self]
        exact Submodule.smul_mem _ _ (row_lower _ _ _ (by rw [hlen]; omega))
      · rw [update_of_ne hi]
        exact row_lower _ _ _ (by simp)
    · intro i
      by_cases hi : i = j.1
      · rw [hi, update_self, update_self]
        rw [← hlen]
        exact row_smul_dir P f l r a x
      · rw [update_of_ne hi, update_of_ne hi, sub_self]
        exact Submodule.zero_mem _)
end

/-! Nonvanishing and counting. -/

end OAI.NumberTheory.Vojta.Geometry.Foliation
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Foliation_AlgebraicityCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A slope criterion for algebraicity
-/

open Module Function MeasureTheory
open OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Vojta.Geometry.Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable (P : Submodule K (Derivation k K K))


@[expose] def HasFirst : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → K), AlgebraicIndependent k x ∧
    ∀ D : Derivation k K K, D ∈ P ↔ ∀ i, D (x i) = 0

end OAI.NumberTheory.Vojta.Geometry.Foliation
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_Determinant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Determinant inequalities
-/

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

namespace UltrametricSeminorm

lemma nonarch (p : UltrametricSeminorm v E) : IsNonarchimedean p := p.add_le

end UltrametricSeminorm
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_QuotientSeminorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

open OAI.NumberTheory.Transcendence.Arith

namespace UltrametricSeminorm

/-- Dummy place system for a single ultrametric field; cf.
`Transcendence.Deep.Vertical.Det` (we do not need its other imports here). -/
structure Spot (K : Type) [Field K] where
  v : AbsoluteValue K ℝ
  hv : IsNonarchimedean v

end UltrametricSeminorm

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_MultilinearForms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The slope inequality applied to multilinear forms

This is the main slope/InvariantTheory statement. For a nonzero multilinear
form on a family of adelic metric spaces, the log norm integral is at
least the sum of the min slopes (formulated with integrable
majorants and lower bounds on quotient slopes).
-/

section

open MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

def SlopeInequality : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V]
    {G : GloballyValuedField K V} {ι : Type} [Fintype ι]
    {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, FiniteDimensional K (E i)]
    (m : ∀ i, AdelicMetric G (E i)), (∀ i, (m i).Good) →
  ∀ (r : ι → ℝ), (∀ i, (m i).MinGE (r i)) →
  ∀ (t : MultilinearMap K E K), t ≠ 0 →
  ∀ (g : V → ℝ), Integrable g G.μ →
  (∀ᵐ v ∂G.μ, ∀ x, G.abs v (t x) ≤ Real.exp (g v) * ∏ i, m i v (x i)) →
  ∑ i, r i ≤ ∫ v, g v ∂G.μ

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Foliation_SlopeTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope transfer via algebraic foliations
-/

noncomputable section
open MeasureTheory Module Function

namespace OAI.NumberTheory.Vojta.Geometry

namespace Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    (P : Submodule K (Derivation k K K))

lemma br_right (d e : P) (a : K) :
    P.mkQ ⁅d.val, (a • e).val⁆ = a • P.mkQ ⁅d.val, e.val⁆ := by
  have h : ⁅d.val, (a • e).val⁆ = a • ⁅d.val, e.val⁆ + d.val a • e.val := by
    ext
    simp [Derivation.commutator_apply, Derivation.leibniz]
    ring
  have he : P.mkQ e.val = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact e.2
  rw [h, map_add, map_smul, map_smul, he, smul_zero, add_zero]

def br : MultilinearMap K (fun _ : Bool ↦ ↥P) (Derivation k K K ⧸ P) := .mk'
  (fun d ↦ P.mkQ ⁅(d false).val, (d true).val⁆)
  (by
    intro d i x y
    cases i <;> simp [add_lie, lie_add])
  (by
    intro d i a x
    cases i <;> simp only [update_self, update_of_ne Bool.false_ne_true,
      update_of_ne Bool.false_ne_true.symm]
    · rw [← lie_skew (a • x).val, map_neg, br_right, ← lie_skew x.val, map_neg,
        smul_neg]
    · rw [br_right])


end Foliation

open Foliation

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_TensorCoordinates
attribute [-instance] _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tensor coordinate calculations

Preliminaries for the tensor certificate proof.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module

variable {ι : Type}

/-- Multi-index for tensor coordinates. -/
abbrev Tup (n : ι → ℕ) := ∀ i, Fin (n i)

/-- Coordinate index in a single factor. -/
abbrev Cell (n : ι → ℕ) := Σ i, Fin (n i)

abbrev Perms (n : ι → ℕ) := ∀ i, Equiv.Perm (Fin (n i))

abbrev Weight (n : ι → ℕ) := Cell n → ℚ

variable {n : ι → ℕ}

def permCell (p : Perms n) : Equiv.Perm (Cell n) := Equiv.sigmaCongrRight p

def permTup (p : Perms n) : Equiv.Perm (Tup n) := Equiv.piCongrRight p

/-- Currying a function defined on the cells. -/
def slot {A : Type} (w : Cell n → A) (i : ι) (j : Fin (n i)) : A := w ⟨i, j⟩

/-- Weights are increasing along each basis. -/
def Increasing {α : Type} [Preorder α] (w : Cell n → α) : Prop :=
  ∀ i, Monotone (slot w i)

variable {R S : Type} [CommRing R] [CommRing S]

variable [Fintype ι]

/-! ## Weights -/

def wt {A : Type} [AddCommMonoid A] (w : Cell n → A) (j : Tup n) : A :=
  ∑ i, w ⟨i, j i⟩

def wtProd {A : Type} [CommMonoid A] (w : Cell n → A) (j : Tup n) : A :=
  ∏ i, w ⟨i, j i⟩

omit [Fintype ι] in
def count (j : Tup n) (a : Cell n) : ℕ := if a.snd = j a.fst then 1 else 0

omit [Fintype ι] in
def mark (j : Tup n) : Weight n := fun a => (count j a : ℚ)

lemma wtProd_count {A : Type} [CommMonoid A] (w : Cell n → A) (j : Tup n) :
    wtProd w j = ∏ a, w a ^ count j a := by
  simp [wtProd, Fintype.prod_sigma, count, pow_ite]

/-! ## Character -/

/-! ## Group action on tensors -/

/-! ## Coordinate-free bridge -/

section

variable {K : Type} [Field K] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

variable (e : ∀ i, Basis (Fin (n i)) K (E i))

def coords (t : MultilinearMap K E K) (j : Tup n) : K :=
  t fun i => e i (j i)

end

/-! ## Tensor powers -/

abbrev Word (n : ι → ℕ) (m : ℕ) := Fin m → Tup n

variable {m : ℕ}

def counts (w : Word n m) (a : Cell n) : ℕ :=
  ∑ l, count (w l) a

/-! ## Passing to associated graded -/

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_StatePolytope
attribute [-instance] _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational nearest point on a state polytope

A nonempty finite family of rational vectors has a rational convex combination
closest to zero. We first use the ordinary Euclidean projection theorem and
then transfer complementary slackness to ℚ. This gives a weight optimization
lemma for tensors in fixed coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Module Filter Topology
open scoped RealInnerProductSpace

section

/-! ## Scaling weights -/

variable {ι : Type} {n : ι → ℕ}

/-- Integer multiplicities realizing a rational weight. -/
structure Scale (w : Weight n) (m : ℕ) (c : Cell n → ℕ) : Prop where
  pos : 0 < m
  cast : ∀ a, (c a : ℚ) = m * w a

/-! ## Best weight in fixed coordinates -/

/-- Rational convex hull membership, with integer multiplicities. -/
def Centered (s : Set (Tup n)) (w : Weight n) : Prop :=
  ∃ m, ∃ a : Word n m, (∀ l, a l ∈ s) ∧ Scale w m (counts a)

variable [Fintype ι]

/-- Objective function (squared norm). -/
def score (w : Weight n) : ℚ := w ⬝ᵥ w

/-- The hyperplane normal to `w` through `w` separates the origin
from the marks of `s`. -/
def Feasible (s : Set (Tup n)) (w : Weight n) : Prop :=
  ∀ j ∈ s, score w ≤ wt w j

/-! ## Tensors -/

open Function (support)

end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_Separation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor invariant separates from zero

Consider the orbit of a row vector (over a characteristic zero field)
under a transpose-stable monoid of rational matrices.
Suppose no valuative degeneration of the orbit to zero exists:
consider the algebra of all functions on the monoid, over the field;
under an algebra homomorphism from it to a valued field extending
the trivially valued field, the orbit coordinates can't all map into
the maximal ideal of the valuation ring.
Then an invariant rational functional applied to some positive tensor
power of the vector is nonzero.

We first use the valuative characterization of closure, in an elementary
form. This gives a positive-degree tensor-power expression, a priori
inhomogeneous and non-invariant, that evaluates identically one on the orbit.
A variant of Reynolds averaging finishes the argument. Here is how this
latter part works:

* Work in the function space on the monoid with values in the field.
  Call a rational subspace good if shift-stable and avoiding the constant
  one.
* Consider one positive-degree term, i.e. a rational tensor coefficient
  vector evaluated on the orbit (and scaled by some fixed scalar).
  Suppose invariant tensors contribute the zero function. Then (`enlarge`)
  adjoining all those functions (varying the coefficient vector while
  fixing the degree and scalar) to any good subspace leaves a good
  subspace. Otherwise consider the vectors giving the function one modulo
  the subspace. The orthogonally distinguished point of this affine space
  is invariant: matrices act on this affine space, and by transpose
  stability also preserve orthogonality to its direction.
* This would imply any finite sum of such terms can be absorbed by a good
  subspace, impossible since one is such a sum.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix

/-! ## Valuative closure -/

variable {K R I : Type} [Field K] [CommRing R]

section

variable (K) [Algebra K R]

/-- No valuative degeneration of a tuple in `R` to the zero tuple. -/
@[expose] def NoZeroLimit (y : I → R) : Prop :=
  ∀ (L : Type) [Field L] (φ : R →+* L) (O : ValuationSubring L),
    (∀ x, φ (algebraMap K R x) ∈ O) → ¬ ∀ i, O.valuation (φ (y i)) < 1

end

/-! ## Reynolds averaging -/

variable [CharZero K] {G : Type} [Monoid G]

def shift (g : G) : (G → K) →ₗ[ℚ] (G → K) :=
  LinearMap.funLeft ℚ K (· * g)

structure Good (W : Submodule ℚ (G → K)) : Prop where
  avoids : 1 ∉ W
  stable : ∀ g, ∀ f ∈ W, shift g f ∈ W

variable [Fintype I]

def absorbable (K : Type) [Field K] [CharZero K] (G : Type) [Monoid G] : Submodule K (G → K) where
  carrier := {x | ∀ (c : K) W, Good W → ∃ V ≥ W, Good V ∧ c • x ∈ V}
  zero_mem' := fun _ W h => ⟨W, le_rfl, h, by simp⟩
  add_mem' hx hy c W h := by
    obtain ⟨V, i, hv, u⟩ := hx c W h
    obtain ⟨U, j, hu, v⟩ := hy c V hv
    exact ⟨U, i.trans j, hu, by rw [smul_add]; exact U.add_mem (j u) v⟩
  smul_mem' r _ hx c W h := by rw [smul_smul]; exact hx _ W h

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_LeviInvariant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separating invariant at optimal weight

Apply the separation criterion to a twist of the action of the Levi.
To test the valuative condition, use Cartan decomposition; the obstruction
to tending to zero under diagonal matrices will be convex hull membership
of the scaled twisting character in the residue field tensor's state
polytope, as ensured by optimality.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {d : ℕ} {p : Cell n → ℕ}

variable {K : Type} [Field K] {w : Weight n}

/-! ## Rational points of twisted Levi -/

variable [DecidableEq ι]

@[expose] def ivec (R : Type) [CommRing R] {J : Type} (a : J → ℤ) (j : J) : R :=
  a j

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_InvariantTheory_TensorCertificate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tensor certificate

We prove `tensorPrinciple` using separation and the Levi invariant.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Module Matrix

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : Weight n} {m d : ℕ} {p : Cell n → ℕ}
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

/-! ## Polynomial extension of invariance -/

/-! ## Upper triangular change of basis -/

abbrev Entries (n : ι → ℕ) := Σ i, Fin (n i) × Fin (n i)

/-! ## Valuative estimates -/

/-! ## Conclusion -/

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Jacobian_WittRetraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open MvPolynomial

variable {σ : Type} {p s : ℕ} [Fact p.Prime]

/-! ## Taylor through weight b with cleared scalar denominator -/

def wtNat (p : ℕ) (m : σ × Fin s →₀ ℕ) : ℕ :=
  Finsupp.weight (fun i => p ^ i.2.val) m

/-! ## Integer correction polynomials -/

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Jacobian_AmbientBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.Transcendence.Arith MvPolynomial Filter

variable {I A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)

-- ambient variables: input, and one output tuple for each chart
local notation "σ" => I ⊕ (A × I)
open Sum (inl inr)

-- Equations of the graph, i.e. errors giving correction E/Z to each row.
def E : σ → MvPolynomial σ ℤ
  | .inl _ => 0
  | .inr (a, i) => rename inl (N a i) - rename inl Z * X (inr (a, i))

def pts (p : ℕ) : Set (σ → ℤ) :=
  { ξ | (eval (ξ ∘ inl) Z : ZMod p) ≠ 0 ∧ ∀ i, eval ξ (E Z N i) = 0 }

-- Weighted cost allowance per row = indicator of that chart block plus error.
def cost [DecidableEq A] (δ : ℝ) (a : A) : σ → ℝ :=
  fun i => Sum.elim (fun _ => 0) (fun j => if j.1 = a then 1 else 0) i + δ

def index (a : A) : I ⊕ I → σ :=
  Sum.elim inl (fun i => inr (a, i))

variable [DecidableEq I] [DecidableEq A]

variable [Fintype I] [Fintype A]
local notation "J" => (fun a => clearedJacobian Z (N a))
local notation "e" => (2 * Fintype.card I)

def other (a : A) : MvPolynomial I ℤ :=
  ∏ b ∈ Finset.univ.erase a, J b

def allJ : MvPolynomial I ℤ :=
  ∏ a, J a

-- Clearing factor complementing the Jacobian contribution.
def q (a : A) : MvPolynomial σ ℤ :=
  rename inl (other Z N a * Z ^ e)

/-! ## Computing the charges -/

open Real

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Jacobian_DigitScales
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The digit-scale interface

Internal form after extracting a common exceptional polynomial and a
fixed digit format on a hypothetical unbounded set.

We choose finite-obstruction parameters such as degree, radius and
saving factors in terms of `s`, `E`, `u` and `#α`, before the number
of variables, degree of `q`, weight bound factor `K`, etc. In
contrast the obstruction *list length* can depend on those data.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

/-- Prescribed factors `q` (with total degree used in the translation costs)
and weight budgets `K` for residuals. -/
structure Plan (σ α : Type) where
  q : α → MvPolynomial σ ℤ
  K : α → ℝ
  K_nn : ∀ a, 0 ≤ K a

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Jacobian_IntegerProbes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

variable {σ α : Type}

/-- Column order. -/
def J (u : ℝ) (T : ℕ) : ℕ := ⌊2 * u * T⌋₊

namespace Plan

variable (g : Plan σ α)

def L (T j : ℕ) (a : α) : ℕ := ⌈g.K a * T + 2 * j * (g.q a).totalDegree⌉₊ + j

end Plan

open scoped NNReal

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Jacobian_ObstructionBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

variable {σ α τ : Type}

/-! ### Digit space -/

/-! ### Witness substitution -/

/-! ### Cover all decoded points outside the exception -/

variable [Fintype σ]

structure Scheme (σ α : Type) [Fintype σ] where
  q : α → MvPolynomial σ ℤ
  c : α → σ → ℝ
  L : ℝ
  hL : 1 ≤ L
  c_nn : ∀ a i, 0 ≤ c a i
  c_le : ∀ a, ∑ i, c a i ≤ L
  q_le : ∀ a, (q a).totalDegree ≤ L

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_BoxComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coefficient boxes and their slow dimension growth. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

def pencil (x : R) : Submodule k R := Submodule.span k {1, x}

def box (S : Finset R) (n : ℕ) : Submodule k R := (∏ x ∈ S, pencil k x) ^ n

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_CoefficientSpaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Linear algebra for approximate-invariance path gluing and coefficient spaces. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]

section Spaces
open MvPolynomial
variable {σ : Type} (s : Finset (σ →₀ ℕ)) (b : (σ →₀ ℕ) → Submodule k R)

@[expose] def space : Submodule k (MvPolynomial σ R) where
  carrier := {f | f.support ⊆ s ∧ ∀ e, f.coeff e ∈ b e}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    classical
    constructor
    · exact support_add.trans (Finset.union_subset hx.1 hy.1)
    · intro e
      rw [MvPolynomial.coeff_add]
      exact (b e).add_mem (hx.2 e) (hy.2 e)
  smul_mem' z x hx := by
    constructor
    · exact support_smul.trans hx.1
    · intro e
      rw [coeff_smul]
      exact (b e).smul_mem z (hx.2 e)

def coeffsL : (space s b) →ₗ[k] (∀ e : s, b e) where
  toFun f e := ⟨f.val.coeff e.val, f.prop.2 _⟩
  map_add' _ _ := funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => Subtype.ext (coeff_smul _ _ _)

end Spaces

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_Deviation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Deviation and internal concentration interface. -/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {I : Type} [Fintype I] {m : ℕ}

/-- Deviation including the slack from an energy cap. -/
def err (p : ℕ) (D E : ℝ) (e : Exps I m) : ℝ :=
  dev p D e + (E - shiftEn p e)

def good (g : Finset (Exps I m)) (p : ℕ) (D E τ : ℝ) : Finset (Exps I m) :=
  g.filter fun e => err p D E e ≤ τ * D

/-- Concentration at one scale with an energy cap. The weighted count comparison
is phrased to include the cost of atypical coordinates. -/
def Concentrated (I : Type) [Fintype I] (m p : ℕ) (D b τ a c : ℝ) : Prop :=
  ∃ E : ℝ, ∃ g : Finset (Exps I m), (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
    a * ∑ e ∈ g, Real.exp (b * (err p D E e / D)) < c * (good g p D E τ).card

/-- Uniform concentration as needed for `LongJets`. -/
def Concentration : Prop :=
  ∀ (I : Type) [Fintype I] (b τ a c : ℝ), 0 ≤ b → 0 < τ → 0 ≤ a → a < c →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        Concentrated I m p (T * (p : ℝ)^m) b τ a c

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_DimensionEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! From concentration to simultaneous small images. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial Module Real

variable {I : Type} [Fintype I] {m p : ℕ} {D E δ τ H : ℝ} {g : Finset (Exps I m)}
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R] {S : Finset R}

-- Enlarge the coefficient box at each output coordinate to hold the
-- one-step image of typical inputs.
def bump (p : ℕ) (D E H τ : ℝ) (e : Exps I m) : ℕ :=
  ⌊H * (τ * D + err p D E e)⌋₊

variable {n : ℕ}

variable {α b : ℝ} {L : ℕ}

def reserve (L : ℕ) := (L+1)^(2*L+1) * L^2

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_ExponentialMoment
attribute [-instance] _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential moment by product geometric masses

Take rate `q` and independent geometrics in all slots, together with
an extra geometric on ℕ playing the role of slack. Give mass
`exp(-q * (energy + slack))` before normalization.

In `tilt_total` we bound the exponential moment of
`(q/2) * (deviation + slack)`, deviation counting one absolute value
per row around `D = (odd harmonic sum)/q`. This choice is natural
from the continuous analogue with exponentials replacing geometrics:
the row mean there is D. Our mgf estimate reduces entirely to geometric
series. We do both signs of each row deviation and use (a) smallness
of q to handle discreteness, (b) bounded sum of inverse squares.
The downstream argument will condition on energy+slack, giving a
*uniform* distribution on some energy simplex.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

/-- `Tilt f g c`: The mass exp(f) has finite positive sum and the
exponential moment of g against the normalized mass is bounded by c. -/
@[expose] def Tilt {α : Type} (f g : α → ℝ) (c : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ HasSum (fun a => exp (f a)) x ∧
    HasSum (fun a => exp (f a + g a)) y ∧ y ≤ c * x

def Z (a : ℝ) : ℝ := (1 - exp (-a))⁻¹

variable {I : Type} [Fintype I] {m : ℕ}

@[expose] def oddH (m : ℕ) : ℝ := ∑ j : Fin m, 1 / (2*(j.val : ℝ) + 1)

def signRate (s : ℝ) (j : Fin m) : ℝ := s / (2*(j.val : ℝ) + 1)
def factor (q : ℝ) (p : ℕ) (j : Fin m) : ℝ :=
  q * (2*(j.val : ℝ) + 1) * (p : ℝ)^(j.val+1)

variable {p : ℕ} {q : ℝ}

def rowBase (q : ℝ) (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, -(x j * factor q p j)

def rowVal (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, x j * (p : ℝ)^(j.val+1)

def tableEquiv : Exps I m ≃ (I → Fin m → ℕ) :=
  Finsupp.equivFunOnFinite.trans (Equiv.curry _ _ _)

@[expose] def natEnergy (p : ℕ) (e : Exps I m) : ℕ :=
  ∑ s, e s * ((2 * s.2.val + 1) * p^(s.2.val+1))

@[expose] def total (p : ℕ) (x : Exps I m × ℕ) : ℕ := natEnergy p x.1 + x.2

@[expose] def bound (I : Type) [Fintype I] : ℝ := (2 * exp 5)^Fintype.card I * 2

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_JetCounting_SimplexConcentration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concentration on a weighted simplex

Condition the moment bound on fixed energy plus slack. Some fiber has
uniformly bounded average exp((q/2) err). Since q D → ∞ (harmonic
series), this gives arbitrarily tight concentration even with any
fixed exponential penalty on err/D.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}

def proj (t : ℕ) : {x : Exps I m × ℕ // total p x = t} ↪ Exps I m where
  toFun x := x.val.1
  inj' := by
    rintro ⟨⟨e, n⟩, hn⟩ ⟨⟨f, l⟩, hl⟩ (hef : e = f)
    subst f
    have : n = l := Nat.add_left_cancel (hn.trans hl.symm)
    subst l
    rfl

open Filter

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Lang_IntegralSections
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Theorem C, strong Bombieri–Lang and integral points

The statement below quantifies over K, X, D and K' as in Theorem C.
See the geometric definitions shared with Theorem B, in particular the
description and properties of `exceptional` (see `ExceptionalLocusTheorem`).

* Part (i): finiteness of K'-valued points (that is,
  K-morphisms Spec K' → X) landing in the complement of `exceptional`,
  when D is empty.
* Part (ii):
  * The inclusion A ⊆ K' with Frac A = K' is given by an algebra structure
    with `IsFractionRing`.
  * M is the A-model (𝒰).
  * We quantify over the identification of M_{K'} with (X ∖ D)_{K'}:
    an isomorphism of the corresponding pullbacks commuting with
    projection to Spec K'.
  * We assert finiteness for the **sections** over Spec A (𝒰(A))
    whose generic value, via the identification, avoids `exceptional`.
-/

section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

/-- Sections of f. -/
def sectionsOf {X Y : Scheme.{0}} (f : X ⟶ Y) :=
  { s : Y ⟶ X // s ≫ f = 𝟙 Y }

/-- Base change of a section s along a. -/
def sectionBC {X Y T : Scheme.{0}} {f : X ⟶ Y} (s : sectionsOf f) (a : T ⟶ Y) :
    T ⟶ pullback f a :=
  pullback.lift (a ≫ s.val) (𝟙 T) (by rw [Category.assoc, s.property]; simp)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Lang_SpreadingMorphisms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spreading a morphism over a generic neighbourhood

Wrapper around
`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`.
We form the inverse system of restrictions of X to affine
neighbourhoods of the generic point; any cone maps canonically to X
with range inside the generic fibre (`universal`), giving the limit.
Apply the lemma to descend a morphism.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry.Lang

variable {S : Scheme.{0}} [IsIntegral S] {U₀ : S.Opens}

abbrev Idx (U₀ : S.Opens) :=
  { U : S.Opens // U ≤ U₀ ∧ genericPoint S ∈ U ∧ IsAffineOpen U }

variable {X F : Scheme.{0}} (x : X ⟶ S)

abbrev diag (U₀ : S.Opens) : Idx U₀ ⥤ Scheme.{0} where
  obj i := (x ⁻¹ᵁ i.val).toScheme
  map g := X.homOfLE (x.preimage_mono (leOfHom g))
  map_id i := by simp
  map_comp _ _ := by simp

abbrev leg (i : Idx U₀) : (diag x U₀).obj i ⟶ X := (x ⁻¹ᵁ i.val).ι

end OAI.NumberTheory.Vojta.Geometry.Lang
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LogDifferential_Elimination
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elimination for log differentials over a valued field

The main local lemma for isometry, formulated with a log symbol so
it can also track residues.

Setup: algebraically closed valued extension K of a trivially valued
field k of characteristic zero. Let L(x) be dlog(x) (relative to k),
optionally decorated with extra data such as a residue. L must take
values in a module over the valuation ring and obey the log rules:

* multiplicative to additive on nonzero elements, L(0)=0,
* xL(x) additive on the valuation ring.

If an integral linear combination of L-symbols has differential part
in the K-linear span of the dlogs of a subfield E over k, we can rewrite it
as an **integral** combination of L-symbols of elements of E.

Key steps:

1. Algebraic. Induction on degree for an algebraic x. We do an integral
   implicit differentiation of the minimal polynomial; for this to work
   we center it at a point y that is zero or of lower degree, sufficiently
   close to x (take one closest among 0 and all critical points). The necessary
   valuation bound for coefficients comes from splitting the derivative.
2. Transcendental. For E(x), by factoring, we need besides symbols from E
   only L(x-y) for algebraic y. These give a chain of one-generator extensions
   (a closer y also takes care of a farther y), and are detected at differential
   level. This eliminates one transcendental at a time.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Dlog

open Polynomial

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M]

/-- Log rules for a symbol over a valuation ring. -/
structure IsLog (O : ValuationSubring K) [Module O M] (l : K → M) : Prop where
  zero : l 0 = 0
  mul {x y} : x ≠ 0 → y ≠ 0 → l (x * y) = l x + l y
  add (x y : O) : (x + y) • l (x + y : O) = x • l x + y • l y

variable {O : ValuationSubring K} [Module O M] {l : K → M}

namespace IsLog

variable (hl : IsLog O l)
include hl

def scaled (hl : IsLog O l) (t : K) : O →+ M where
  toFun x := x • l x + x • l t
  map_zero' := by simp
  map_add' x y := by rw [hl.add, add_smul, add_add_add_comm]

omit hl in
@[elab_as_elim]
lemma split_induction [IsAlgClosed K] {motive : K[X] → Prop}
    (constant : ∀ c, motive (C c)) (step : ∀ p z, motive p → motive (p * (X - C z)))
    (p) : motive p := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  induction p.roots using Multiset.induction with
  | empty => simpa using constant p.leadingCoeff
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - _), ← mul_assoc]
    exact step _ _ ih

open IntermediateField

end IsLog
end OAI.NumberTheory.Vojta.Geometry.Dlog
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LogDifferential_UnitCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The unit test

Consequence of the valuative residues principle: dlog of a nonzero non-unit
is not spanned integrally by dlogs of units. We choose an additive map on the
value group detecting this non-unit, by divisibility (the residue field has
characteristic zero).
-/

section

namespace OAI.NumberTheory.Vojta.Geometry

namespace Dlog

variable {K κ : Type} [Field K] [Field κ] {O : ValuationSubring K}

/-- An additive map out of the value group, evaluated on field elements
(by convention returning zero at zero). -/
structure OrderMap (O : ValuationSubring K) (ord : K → κ) : Prop where
  vanishes : ∀ x, x ∈ O → x⁻¹ ∈ O → ord x = 0
  mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y

end Dlog

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_TangentMetric
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tangent metric

Here we build the tangent metric, assuming the determinant bound. It tests
dlogs of units, or all dlogs if the step is zero. A priori, supremal
seminorms over an infinite family might not even be finite; determinant
control is used to get adelicity. We also check closure of unit balls
under Lie bracket.
-/

section
noncomputable section

open MeasureTheory Module KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V k K ι : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

/-- The canonical pairing. -/
def pair : Derivation k K K ≃ₗ[K] Dual K Ω[K⁄k] :=
  (linearMapEquivDerivation k K).symm

/-! ## Denominator estimates -/

/-! ## Polar seminorm -/

/-! ## Regularity -/

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_TangentSlopeCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tangent slopes on a product-formula field

Transfer from LogJac to (co)tangent slopes via the first-integrals argument.
-/

section

open MeasureTheory Module

namespace OAI.NumberTheory.Vojta.Geometry

/-- From LogJac transfer to the slope bound on the tangent space
(with the unit-dlog refinement at places with a counting step). -/
def TangentBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∃ m : AdelicMetric G (Derivation k K K), m.Good ∧ m.MinGE 0 ∧
      ∀ᵐ v ∂G.μ, (∀ D, D ≠ 0 → ∀ c : ℝ, 1 < c →
        ∃ a, m v D ≤ G.abs v a ∧ G.abs v a < c * m v D) ∧
        ∀ D c, m v D ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_TangentSlopeBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open MeasureTheory Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V k K ι J U : Type} [MeasurableSpace V] [Field k] [Field K] [Algebra k K]
  [Fintype ι] [AddCommGroup U] [Module K U]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

/-- Tangent projection induced by an inclusion `f`. -/
def project (f : U →ₗ[K] Ω[K⁄k]) : Derivation k K K →ₗ[K] Dual K U :=
  f.dualMap.comp pair.toLinearMap

lemma project_onto {f : U →ₗ[K] Ω[K⁄k]} (hf : Function.Injective f) :
    Function.Surjective (project f) :=
  (LinearMap.dualMap_surjective_of_injective hf).comp pair.surjective

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_TangentTensorCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tangent tensor bound

Final output of the slope-transfer stage in the proof of A. Applied to a
limit GloballyValuedField built from arithmetic data. For the analytic and algebraic arguments
this is a convenient concrete formulation auxiliary-free: for the explicitly
given tangent unit balls we control all multilinear forms.
-/

open MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry

@[expose] def TensorBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∀ (ι : Type) [Fintype ι] (t : MultilinearMap K (fun _ : ι ↦ Derivation k K K) K), t ≠ 0 →
    ∀ (g : V → ℝ), Integrable g G.μ →
    (∀ᵐ v ∂G.μ, ∀ d : ι → Derivation k K K,
      (∀ i x, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (d i x / x) ≤ 1) →
      G.abs v (t d) ≤ Real.exp (g v)) →
    0 ≤ ∫ v, g v ∂G.μ

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_TensorSlopeBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope inequality by a InvariantTheory certificate and flags

The certificate gives full flags on each factor and monotone weights.
We split each flag triangularly at a place using near-optimal quotient lifts.
Taking the local limit yields a bound on the invariant by a power of the multilinear norm
times a product of powers of norms of the graded lines. Integrating kills
the invariant by the product formula; weighted sums of degrees are controlled
by summation by parts along each flag and the lower bounds on quotient slopes.
-/

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry
namespace Flag

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

variable {n : ℕ} (b : Basis (Fin n) K E)

/-- Flag determined by an ordered basis. -/
def cut (j : ℕ) : Submodule K E where
  carrier := {x | ∀ i : Fin n, j ≤ i.val → b.coord i x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' _ _ hx i hi := by rw [map_smul, hx i hi, smul_zero]

lemma cut_step (j : ℕ) : cut b j ≤ cut b (j + 1) :=
  fun _ hx i hi => hx i (le_of_lt hi)

/-- Projection onto a graded line. -/
def proj (i : Fin n) : cut b (i.val + 1) →ₗ[K] K :=
  (b.coord i).comp (cut b (i.val + 1)).subtype

lemma proj_surj (i : Fin n) : Function.Surjective (proj b i) := by
  have hb : b i ∈ cut b (i.val + 1) := by
    intro j hj
    simp [(show i < j from hj).ne]
  intro a
  exact ⟨a • ⟨b i, hb⟩, by simp [proj]⟩

end Flag

open Filter Topology

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_ChartModels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spreading the coefficient list

We plan to apply `ImplicitWittTransition` to rational coordinate changes, using the coefficient
field `Frac ((ZMod p)[x])`, with an appropriate finite set of cost generators. Here we
prepare those generators (including the entries for a Gaussian reduction). We need
uniformity of constants as p grows, so work first with fractions over the integers,
specializing all data at large p.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

section chart
variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)

@[expose] def jac {R : Type} [CommRing R] (f : MvPolynomial I ℤ →+* R) (q : R) :
    Matrix I I R :=
  Matrix.of fun i j => (q ^ 2) * f (Z * pderiv j (N i) - N i * pderiv j Z)

/-- Small rational chart data at base f. -/
@[expose] def GoodChart
    (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (f : MvPolynomial I ℤ →+* R) (G : Finset R) (b : ℝ) (l : ℕ) : Prop :=
  ∃ q : R, f Z * q = 1 ∧ q ∈ cost k G b ∧
    (∀ i, f (X i) ∈ cost k G b) ∧
    (∀ i, f (N i) * q ∈ cost k G b) ∧
    (∀ i j, jac Z N f q i j ∈ cost k G b) ∧
    (∃ B, jac Z N f q * B = 1 ∧ ∀ i j, B i j ∈ cost k G b) ∧
    ∃ ls : List (Matrix I I R), ls.length = l ∧ ls.prod = jac Z N f q ∧
      ∀ A ∈ ls, SmallMatrix k G b A

end chart

section clearing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- All elements of bounded cost admit simultaneous clearing (from coefficient fractions
to polynomials) with linear degree loss. -/
@[expose] def Clears (u : MvPolynomial I k →ₐ[k] R)
    (G : Finset R) (d : ℕ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ q : R, q ≠ 0 ∧ ∀ a ∈ cost k G t,
    ∃ P, u P = q * a ∧ (P.totalDegree : ℝ) ≤ d * t

end clearing

open Filter

/-- The table of integral polynomials at the symbolic point. -/
@[expose] def integral {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (u : MvPolynomial I k →ₐ[k] R) : MvPolynomial I ℤ →+* R :=
  u.toRingHom.comp (map (Int.castRingHom k))

-- Model with inputs and two legs (one injective into char zero).
def Model {K : Type} [Field K] (v : MvPolynomial I ℤ →+* K) (S : Finset K)
    {k R : Type} [Field k] [Field R] [Algebra k R] (u : MvPolynomial I k →ₐ[k] R) (G : Finset R)
    : Prop :=
  ∃ (T : Type) (_ : CommRing T) (t : MvPolynomial I ℤ →+* T)
    (ι : T →+* K) (φ : T →+* R),
    Function.Injective ι ∧ ι.comp t = v ∧ φ.comp t = integral u ∧
    ∀ a ∈ S, ∃ r, ι r = a ∧ φ r ∈ G

open scoped nonZeroDivisors

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_Filtration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial

/-- Lightweight real-indexed ring filtration, cf. `IsRingFiltration`.
`F.has d x`: x has degree at most d. -/
structure EnergyFiltration (R : Type*) [CommRing R] where
  has : ℝ → R → Prop
  zero {d} : has d 0
  weaken {d e x} : has d x → d ≤ e → has e x
  add {d x y} : has d x → has d y → has d (x + y)
  neg {d x} : has d x → has d (-x)
  one : has 0 1
  mul {d e x y} : has d x → has e y → has (d + e) (x * y)

namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}

lemma pow {x} (hx : F.has d x) (n : ℕ) : F.has (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using F.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact F.mul ih hx

lemma sum {x : ι → R} {s : Finset ι} (h : ∀ i ∈ s, F.has d (x i)) :
    F.has d (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => F.add) F.zero h

/-- Polynomial extension by a weight. No signs required. -/
def poly (w : σ → ℝ) : EnergyFiltration (MvPolynomial σ R) where
  has d f := ∀ m, F.has (d - Finsupp.weight w m) (f.coeff m)
  zero _ := by rw [MvPolynomial.coeff_zero]; exact F.zero
  weaken h le m := F.weaken (h m) (by gcongr)
  add h g m := by rw [MvPolynomial.coeff_add]; exact F.add (h m) (g m)
  neg h m := by rw [coeff_neg]; exact F.neg (h m)
  one m := by
    classical
    rw [coeff_one]
    split
    · subst m; simpa using F.one
    · exact F.zero
  mul h g m := by
    classical
    rw [coeff_mul]
    refine F.sum ?_
    rintro ⟨a, b⟩ hab
    obtain rfl : a+b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    exact F.weaken (F.mul (h a) (g b)) (by rw [map_add]; linarith)

/-! ## Witt extension -/

section
open AddMonoidAlgebra

lemma single_rees (x : R) :
    (∀ a, F.has a ((single d x).coeff a)) ↔ F.has d x := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact F.zero

def rees : Subring (AddMonoidAlgebra R ℝ) where
  carrier := {x | ∀ a, F.has a (x.coeff a)}
  zero_mem' := fun _ => F.zero
  one_mem' := (F.single_rees (d := 0) 1).mpr F.one
  add_mem' hx hy a := F.add (hx a) (hy a)
  neg_mem' hx a := F.neg (hx a)
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine F.sum fun b _ => ?_
    simpa using F.mul (hx b) (hy (-b+a))

end

/-- An admissible sequence of extra allowances. -/
structure Allowance where
  val : ℕ → ℝ
  nn : 0 ≤ val 0
  mono : Monotone val
  supadd : ∀ i j, val i + val j ≤ val (i+j)

lemma Allowance.nonneg (a : Allowance) (i : ℕ) :
    0 ≤ a.val i := a.nn.trans (a.mono i.zero_le)

end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_SlotEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharpened slot energy estimate

For implicit coordinate changes we need nonlinearity (terms from lower slots)
to strictly lower a shifted energy, thus paying for its coefficients.
For the polynomial equation the key is the allowance profile
`max (2i−1) 0`, which remains superadditive and nondecreasing if we lower
any one positive-index value by 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}


def capped (j : ℕ) (M : ℝ) (hM : 0 ≤ M) (hj : 0 < j) : EnergyFiltration.Allowance where
  val i := M * ((2 * i - (if i = j then 2 else 1) : ℕ) : ℝ)
  nn := by positivity
  mono := by
    intro a b h
    apply mul_le_mul_of_nonneg_left _ hM
    apply Nat.cast_le.mpr
    split_ifs <;> omega
  supadd a b := by
    rw [← mul_add, ← Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ hM
    apply Nat.cast_le.mpr
    split_ifs <;> omega

/-- Shifted energy rate at a level `j`; the actual energy is multiplied by p^j. -/
@[expose] def shiftRate (j : ℕ) : ℝ := ((2 * j - 1 : ℕ) : ℝ)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_UnipotentSubstitution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary moves for unipotent substitutions and linear changes
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (S : Finset R) {σ I : Type} {p m : ℕ}

def price (p : ℕ) (H : ℝ) (s : I × Fin m) : ℝ :=
  H * ((2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1))

variable (p) [Fact p.Prime] [CharP R p] [Fintype I]

def mix (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (s : I × Fin m) : PosPoly I m R :=
  ∑ j, C (iterateFrobenius R p (s.2.val + 1) (M s.1 j)) * u (j, s.2)

variable [DecidableEq I]

def zrow (i : I) : Exps I m →+ ℤ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℤ) ^ (s.2.val + 1) else 0

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_WittTransition_UniversalIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generic equality to universal equality

A polynomial identity on the Witt vectors x, N(x)/Z(x), valid for symbolic slots over
the field of rational functions of the base slots, specializes whenever Z(x)
is invertible, even when some other denominators used in its derivation are not.
To see this just work universally over the localization at Z.

This file also derives paths in generic coordinates from the implicit lemma.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open MvPolynomial

variable {I : Type} {p m : ℕ} [Fact p.Prime]

variable {R S : Type} [CommRing R] [CommRing S]

variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

/-- Integer polynomial equations for the chart. -/
@[expose] def equations (i : I) : MvPolynomial (I ⊕ I) ℤ :=
  rename Sum.inl Z * X (Sum.inr i) - rename Sum.inl (N i)

variable [DecidableEq I]

def clift (f : MvPolynomial I ℤ →+* R) (q : R) : I ⊕ I → R :=
  Sum.elim (fun i => f (X i)) (fun i => f (N i) * q)

def Blift (M : Matrix I I R) : I ⊕ I → I → R :=
  Sum.elim (fun i j => if j = i then 1 else 0) (fun i => M i)

def Llift (q : R) : I ⊕ I → I → R :=
  Sum.elim (fun _ _ => 0) (fun i j => if j = i then q else 0)

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end


