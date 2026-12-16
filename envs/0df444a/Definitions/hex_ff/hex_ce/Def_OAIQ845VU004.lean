-- Prove2me | Definitions.hex_ff.hex_ce.Def_OAIQ845VU004
-- name    : OAIQ845VU004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T05:53:49.100764+00:00
-- url     : https://prove2.me/theorems/ffcec8c3-3424-553b-99e6-f51d26b2f807
-- title:
--   Definitions bundle OAIQ845VU004 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 964 declarations of OpenAI's Lean: 671 definitions, 58 inductive types or structures, 21 instances and 214 theorems. The definitions and types are `AlgebraicGeometry.Sees`, `OAI.NumberTheory.ABC.Cost.StackBound.carrier`, `OAI.NumberTheory.ABC.Polar.Cube.Q`, `OAI.NumberTheory.ABC.Polar.Cube.extend`, `OAI.NumberTheory.ABC.Polar.Cube.val`, `OAI.NumberTheory.ABC.Polar.annihilator`, `OAI.NumberTheory.ABC.Transport.Expansion.Large`, `OAI.NumberTheory.ABC.Transport.Expansion.overhead`, `OAI.NumberTheory.ABC.Transport.Hermite.Bound`, `OAI.NumberTheory.Transcendence.Arith.Scl.Simplex.sc`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Claim`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Dual`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Hyp`, `OAI.NumberTheory.Transcendence.Arith.TransferProof.Near`, `OAI.NumberTheory.Transcendence.Geo.SmoothID.Peaks`, `OAI.NumberTheory.Transcendence.Geo.SmoothID.cl`, `OAI.NumberTheory.Transcendence.Geo.SmoothID.pieces`, `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.act`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Check`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Label`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.Ordered`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.distance`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.label`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.orbit`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.root`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Runs.step`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.Balanced`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.Skew`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.checks`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor.slots`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Above`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Allowed`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Almost`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Below`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.code`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.cuts`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Fits`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Legal` and 689 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Cost_StackBoundProof`, `ABC_Polar_LinearFold`, `ABC_Polar_LinearLaplacian`, `ABC_Polar_LinearReduction`, `ABC_Polar_LinearSquare`, `ABC_Transport_ExpansionScheduleProof`, `ABC_Transport_HermiteHeight`, `Transcendence_Arith_Galois`, `Transcendence_Arith_Geometry_Transference`, `Transcendence_Arith_Scl_Simplex`, `Transcendence_Basic`, `Transcendence_Geo_Proj_ProjectiveClopen`, `Transcendence_Geo_SmoothCharts`, `Transcendence_Schanuel_TensorHeight_Powers`, `Transcendence_Shared_Compound`, `Transcendence_Tensor_Diagonal_DSLRealize`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_Jobs`, `Transcendence_Tensor_Diagonal_PatchCut`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchInitial`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_PatchPolygon`, `Transcendence_Tensor_Diagonal_PatchStraighten`, `Transcendence_Tensor_Diagonal_PatchUncross`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SoupFast`, `Transcendence_Tensor_Dual_Separation`, `Transcendence_Tensor_Dual_SplitPower`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_Grid`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Table`, `Transcendence_Tensor_Robust_TablePush`, `Transcendence_Tensor_Tropical_Crossing`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Separation`, `Transcendence_Tensor_Tropical_Simulation`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_Realize`, `Vojta_Comparison_Archimedean`, `Vojta_Comparison_LineBundle`, `Vojta_Comparison_Variety`, `Vojta_Geometry_AlgebraicPoint_TruncatedBoundOfClosedPoints`, `Vojta_Geometry_ArithmeticJacobian_AdelicUpperBound`, `Vojta_Geometry_ArithmeticJacobian_ConjugateSequences`, `Vojta_Geometry_ArithmeticJacobian_ConjugateTensor`, `Vojta_Geometry_ArithmeticJacobian_GaloisUltraproduct`, `Vojta_Geometry_ArithmeticJacobian_HeightCriterion`, `Vojta_Geometry_ArithmeticLimit_Basic`, `Vojta_Geometry_ArithmeticLimit_Density`, `Vojta_Geometry_ArithmeticLimit_Places`, `Vojta_Geometry_Birational_Morphism`, `Vojta_Geometry_Foliation_Algebraicity`, `Vojta_Geometry_Foliation_AlgebraicityCriterion`, `Vojta_Geometry_Foliation_SlopeTransfer`, `Vojta_Geometry_Foliation_Wronskian`, `Vojta_Geometry_Height_WeilHeight`, `Vojta_Geometry_InvariantTheory_LeviInvariant`, `Vojta_Geometry_InvariantTheory_Separation`, `Vojta_Geometry_InvariantTheory_StatePolytope`, `Vojta_Geometry_InvariantTheory_TensorCertificate`, `Vojta_Geometry_InvariantTheory_TensorCoordinates`, `Vojta_Geometry_InvariantTheory_TensorInvariants`, `Vojta_Geometry_JetCounting_Deviation`, `Vojta_Geometry_JetCounting_ExponentialMoment`, `Vojta_Geometry_JetCounting_SimplexConcentration`, `Vojta_Geometry_JetCounting_TypicalMonomials`, `Vojta_Geometry_LineBundle_Volume`, `Vojta_Geometry_LogDifferential_Basic`, `Vojta_Geometry_LogDifferential_Elimination`, `Vojta_Geometry_LogDifferential_UnitCriterion`, `Vojta_Geometry_Logarithmic_Boundary`, `Vojta_Geometry_Logarithmic_BoundaryLine`, `Vojta_Geometry_Logarithmic_Coordinates`, `Vojta_Geometry_Logarithmic_CrossingsDescent`, `Vojta_Geometry_Logarithmic_ParameterProduct`, `Vojta_Geometry_Logarithmic_SimpleCrossings`, `Vojta_Geometry_Scheme_Image`, `Vojta_Geometry_Scheme_Separated`, `Vojta_Geometry_Slope_AdelicMetric`, `Vojta_Geometry_Slope_Determinant`, `Vojta_Geometry_Slope_JacobianControl`, `Vojta_Geometry_Slope_MultilinearForms`, `Vojta_Geometry_Slope_QuotientSeminorm`, `Vojta_Geometry_Slope_TangentMetric`, `Vojta_Geometry_Slope_TangentSlopeBound`, `Vojta_Geometry_Slope_TangentSlopeCriterion`, `Vojta_Geometry_Slope_TangentTensorCriterion`, `Vojta_Geometry_Slope_TensorSlopeBound`, `Vojta_Geometry_Ultrafield_Basic`, `Vojta_Geometry_WittTransition_Filtration`, `Vojta_Noetherian`, `Vojta_Statements`, `Vojta_Unbounded_BelyiPolynomial`, `Vojta_Unbounded_LinearForms_AlgebraicTransport_Basic`, `Vojta_Unbounded_LinearForms_AlgebraicTransport_Hermite`, `Vojta_Unbounded_LinearForms_AlgebraicTransport_HermiteBounds`, `Vojta_Unbounded_LinearForms_AlgebraicTransport_RowCost`, `Vojta_Unbounded_LinearForms_Central_CoordinateRestriction`, `Vojta_Unbounded_LinearForms_Central_Grid`, `Vojta_Unbounded_LinearForms_Central_JetIndex`, `Vojta_Unbounded_LinearForms_Central_Parameters`, `Vojta_Unbounded_LinearForms_Central_TaylorMatrix`, `Vojta_Unbounded_LinearForms_Encoding_Denominators`, `Vojta_Unbounded_LinearForms_Encoding_Existence`, `Vojta_Unbounded_LinearForms_Encoding_SmallQuotient`, `Vojta_Unbounded_LinearForms_Encoding_TaylorCoefficients`, `Vojta_Unbounded_LinearForms_ExceptionalPolynomial`, `Vojta_Unbounded_LinearForms_FiniteObstruction_Scales`, `Vojta_Unbounded_LinearForms_HorizontalPacket_Transport`, `Vojta_Unbounded_LinearForms_JetCount_Degree`, `Vojta_Unbounded_LinearForms_JetCount_Divisibility`, `Vojta_Unbounded_LinearForms_JetCount_Exponents`, `Vojta_Unbounded_LinearForms_JetCount_InitialPolynomial`, `Vojta_Unbounded_LinearForms_JetCount_Substitution`, `Vojta_Unbounded_LinearForms_JointRadicalBound`, `Vojta_Unbounded_LinearForms_PolynomialCertificate_Residual`, `Vojta_Unbounded_LinearForms_ProbePlan_Construction`, `Vojta_Unbounded_LinearForms_ProbePlan_Factorization`, `Vojta_Unbounded_LinearForms_ProbePlan_Format`, `Vojta_Unbounded_LinearForms_ProbePlan_LocalLosses`, `Vojta_Unbounded_LinearForms_ProbePlan_Matching`, `Vojta_Unbounded_LinearForms_ProbePlan_Padding`, `Vojta_Unbounded_LinearForms_ProbePlan_ProbeSavings`, `Vojta_Unbounded_LinearForms_ProbePlan_Recovery`, `Vojta_Unbounded_LinearForms_UniformBound`, `Vojta_Unbounded_LinearForms_UniformBoundOfObstruction`, `Vojta_Unbounded_ProjectiveRadical`, `Vojta_Unbounded_Switch_AdjoinCoordinate`, `Vojta_Unbounded_Switch_BelyiChangeOfVariables`, `Vojta_Unbounded_Switch_BoundedHeightField`, `Vojta_Unbounded_Switch_Compactness`, `Vojta_Unbounded_Switch_CoordinateChanges`, `Vojta_Unbounded_Switch_DominationCriterion`, `Vojta_Unbounded_Switch_ElementaryInterpolation`, `Vojta_Unbounded_Switch_GeneratedExpressions`, `Vojta_Unbounded_Switch_IntegralForms`, `Vojta_Unbounded_Switch_Interpolation`, `Vojta_Unbounded_Switch_MonicInterpolation`, `Vojta_Unbounded_Switch_MonicReduction`, `Vojta_Unbounded_Switch_ProjectiveLineSpecialization`, `Vojta_Unbounded_Switch_SpecializationOfExpressions`, `Vojta_Unbounded_Switch_VerticalPivot`, `Vojta_Unbounded_Transfer_ConjugateUltraproduct`, `Vojta_Unbounded_Transfer_JacobianInequalities`, `Vojta_Unbounded_Truncated_HeightInequality`.
--
--   **Imports.** It imports the published bundle `Def_VojtaUnbounded`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ845VU008` and `OAIQ845VU009`; the statements `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.clearDen_deg_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.clearDen_norm_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_505_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_792_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_153_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_155_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_52_s845`, `ec65329_3861_1_285_s845`, `ec65329_3962_1_394_s845`, `ec65329_4070_1_319_s845` and `ec65329_4298_1_160_s845`; the proofs of `OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.clearDen_deg_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_153_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_155_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_52_s845`, `ec65329_3962_1_394_s845`, `ec65329_4070_1_319_s845` and `ec65329_4298_1_160_s845`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Divisibility.Lemmas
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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.Basic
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
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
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
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cocardinal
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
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
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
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
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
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
import Definitions.hex_fd.hex_64.Def_VojtaUnbounded

section
-- module Solutions.OAIQ845VU.Compat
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Layout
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
-- module Solutions.OAIQ845VU.ABC_Cost_StackBoundProof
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
-- module Solutions.OAIQ845VU.ABC_Polar_LinearFold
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
-- module Solutions.OAIQ845VU.ABC_Polar_LinearLaplacian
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
-- module Solutions.OAIQ845VU.ABC_Polar_LinearReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction of square-free solutions

For a fixed rational solution, clear denominators in the finitely
many polynomials `w(s)` and reduce modulo any prime not dividing
the denominator.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

open MvPolynomial

variable {I J : Type*} [Fintype I] [DecidableEq I] {A : I → J → ℤ} {D : ℕ}

-- Compare Transcendence.Groups.clear_poly_denoms_int (single polynomial case).
attribute [local instance] MvPolynomial.algebraMvPolynomial in
lemma clear {T : Type*} [Finite T] (w : T → MvPolynomial J ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ v : T → MvPolynomial J ℤ,
      (fun s ↦ map (algebraMap ℤ ℚ) (v s)) = (fun s ↦ C (d : ℚ) * w s) := by
  obtain ⟨⟨_, d, hd, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((nonZeroDivisors ℤ).map (C (σ := J))) w
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  have hh (s) : ∃ b, map (algebraMap ℤ ℚ) b = C (d : ℚ) * w s := by
    obtain ⟨b, hb⟩ := h s
    change algebraMap _ _ b = C d • w s at hb
    rw [Algebra.smul_def, MvPolynomial.algebraMap_def, map_C] at hb
    exact ⟨b, hb⟩
  choose v hv using hh
  exact ⟨v, funext hv⟩

open Filter

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ845VU.ABC_Polar_LinearSquare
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
-- module Solutions.OAIQ845VU.ABC_Transport_ExpansionScheduleProof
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
-- module Solutions.OAIQ845VU.ABC_Transport_HermiteHeight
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
-- module Solutions.OAIQ845VU.Transcendence_Basic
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
-- module Solutions.OAIQ845VU.Transcendence_Arith_Galois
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
-- module Solutions.OAIQ845VU.Transcendence_Arith_Geometry_Transference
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
-- module Solutions.OAIQ845VU.Transcendence_Arith_Scl_Simplex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Transcendence_Geo_Proj_ProjectiveClopen
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Transcendence_Geo_SmoothCharts
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Powers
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
-- module Solutions.OAIQ845VU.Transcendence_Shared_Compound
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSLRealize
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskEuler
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

end Runs

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskRouting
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Jobs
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchNetwork
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchCut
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchPolygon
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchInitial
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchUncross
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchStraighten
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PatchFinish
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SoupFast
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PhaseA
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PhaseBProfile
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_PhaseBRows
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorProgress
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorDecision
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorRound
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorMeso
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

open Graded

set_option exponentiation.threshold 6000

namespace Separator.Fast

abbrev base := (10:ℕ)^24

end Separator.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Dual_Separation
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Dual_SplitPower
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Split powers

Coordinates for the degree-`j` term of `(a+t*b)^{⊗ n}`. These are used for vanishing
to high multiplicity against an integral linear functional.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Polynomial Finset

section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficient of degree `j` in `(a+t*b)^{⊗ n}`. -/
def splitPower (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j

end SplitPower

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_AmplifierSpec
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_Labels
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_Grid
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_Table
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_TablePush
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Separation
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Object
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Simulation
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Laws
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Crossing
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_WireGeometry_Crossing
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
-- module Solutions.OAIQ845VU.Transcendence_Tensor_WireGeometry_Realize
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_BoundaryLine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_Boundary
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Statements
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

def vanishing (D : Set X) : X.IdealSheafData :=
  .vanishingIdeal (.closure D)

def IsEffectiveCartier (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
    a ∈ (Γ(X, U))⁰ ∧ D.ideal U = Ideal.span {a}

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
-- module Solutions.OAIQ845VU.Vojta_Comparison_LineBundle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Scheme_Separated
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Height_WeilHeight
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Scheme_Image
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Noetherian
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Ultrafield_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Comparison_Archimedean
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_LineBundle_Volume
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_Coordinates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_ParameterProduct
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_SimpleCrossings
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Logarithmic_CrossingsDescent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Comparison_Variety
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_AlgebraicPoint_TruncatedBoundOfClosedPoints
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_LogDifferential_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticJacobian_HeightCriterion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticJacobian_AdelicUpperBound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticJacobian_ConjugateSequences
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticJacobian_ConjugateTensor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticJacobian_GaloisUltraproduct
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_AdelicMetric
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_JacobianControl
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticLimit_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

end ArithmeticLimit

open ArithmeticLimit

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticLimit_Density
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_ArithmeticLimit_Places
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Birational_Morphism
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Foliation_Algebraicity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Foliation_Wronskian
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Foliation_AlgebraicityCriterion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_Determinant
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_QuotientSeminorm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_MultilinearForms
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Foliation_SlopeTransfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_TensorInvariants
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_TensorCoordinates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_StatePolytope
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_Separation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_LeviInvariant
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_InvariantTheory_TensorCertificate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_JetCounting_TypicalMonomials
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_JetCounting_Deviation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Geometry_JetCounting_ExponentialMoment
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_JetCounting_SimplexConcentration
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_LogDifferential_Elimination
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_LogDifferential_UnitCriterion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_TangentMetric
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_TangentSlopeCriterion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_TangentSlopeBound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_TangentTensorCriterion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_Slope_TensorSlopeBound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Geometry_WittTransition_Filtration
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ845VU.Vojta_Unbounded_BelyiPolynomial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Polynomial

namespace OAI.NumberTheory.Vojta.Unbounded

namespace Belyi

variable {K : Type*} [Field K] [CharZero K]

/-- Existence of a polynomial taking the prescribed marks, and all roots of
its derivative, into the two-point set. -/
def Solves (S : Set K) : Prop :=
  ∃ f : ℚ[X], 0 < f.natDegree ∧ ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 →
    aeval x f = 0 ∨ aeval x f = 1

/-! ## Rational marks -/

/-! ## From algebraic to rational -/

/-! ## Reduced fiber polynomial -/

/-
The root-count rewrites in `dvd_of_dvd_derivative` and `dvd_support_pow`
are adapted from the proof of `Polynomial.isRoot_of_isRoot_iff_dvd_derivative_mul`
in Mathlib.FieldTheory.IsAlgClosed.Basic.
Copyright (c) 2020 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau
-/

end Belyi

end OAI.NumberTheory.Vojta.Unbounded
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open Filter NumberField

variable {d s : ℕ} {ι κ : Type}

variable (K : Type) [Field K] [NumberField K]

/-- Log bound on archimedean absolute row sums. -/
def RowCost [Fintype κ] (M : Matrix ι κ (𝓞 K)) (h : ℝ) : Prop :=
  ∀ (v : InfinitePlace K) (i : ι), ∑ j, v (M i j) ≤ Real.exp h

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_HorizontalPacket_Transport
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Polynomial

/-- Numbering of contiguous, inhabited blocks. -/
structure Shape (d s : ℕ) where
  wt : Fin (d+1) → Fin (s+1)
  mono : Monotone wt
  onto : Function.Surjective wt

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_Hermite
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebraic Hermite transport

Variant of Main Lemma Horizontal interpolation, lines 2168–2184.

Starting from packet properties along a horizontal polynomial curve,
build a transport (with a return trip) between its values on an integer
grid and on the grid with an algebraic shift.

As for integral shifts in WJ, we change basis within each node of the
input grid (the packets are repeated there). We now also multiply the matrix
by a scalar to clear the new denominator from the shift. We retain linear-cost
height estimates in terms of house bounds for a fraction representation;
only the variable being shifted contributes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

open Polynomial Filter NumberField HorizontalPacket

/-- Number of nodes in degree `D`. -/
def nodes (σ : ℝ) (D : ℕ) : ℕ := ⌈2 * D / σ ^ 2⌉₊

/-- Number of copies at each node. -/
def copies (σ : ℝ) (q : ℕ) : ℕ := ⌊σ * q⌋₊

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_RowCost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Row costs at archimedean places
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost

open Matrix NumberField

variable {ι κ τ K : Type} [Field K]
variable [Fintype κ] {R : Matrix ι κ (𝓞 K)} {h k : ℝ}

theorem entry_le (hR : RowCost K R h) (v : InfinitePlace K) (i : ι) (j : κ) :
    v (R i j) ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => apply_nonneg v (R i x : K))
    (Finset.mem_univ j)).trans (hR v i)

theorem mul [Fintype τ] {S : Matrix κ τ (𝓞 K)}
    (hR : RowCost K R h) (hS : RowCost K S k) : RowCost K (R * S) (h + k) := by
  intro v i
  calc
    _ ≤ ∑ t, ∑ j, v (R i j) * v (S j t) := by
      simp only [mul_apply, map_sum, _root_.map_mul (algebraMap (𝓞 K) K), ← _root_.map_mul v]
      exact Finset.sum_le_sum fun _ _ => v.1.sum_le _ _
    _ ≤ ∑ j, v (R i j) * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS v j) (apply_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR v i) (Real.exp_pos _).le

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_AlgebraicTransport_HermiteBounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hermite transport estimates

Leakage uses WJ Hermite interpolation applied to the curve on reduced masks.
Our change-of-node matrix (after accounting for the scalar clearing denominators)
is precisely the WJ one at shift given by the base slot. WJ `Line` wants packets
along an integer-indexed curve and an integer shift; we apply it using an integer
representative of the entire Witt shift. The `HorizontalPacket.Supports` property in the new
setting supplies the lift data for this `Line` at all integer samples.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

open Polynomial Filter NumberField
open OAI.NumberTheory.ABC.Transport.Hermite HorizontalPacket

variable {d s D m ν q : ℕ} [NeZero s] {a σ : ℝ}

/-- The numerical conditions needed for applying the leakage bound. -/
structure Fits (d : ℕ) (a σ : ℝ) (q D m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  large : (d : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : D * (4 * (d : ℝ)^2 * q) ≤ (2 * (d : ℝ)^3 * σ / a) * (m * ν)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Central_JetIndex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordering a Taylor coefficient array

Following Main §`moves`, index the columns (apart from the first) of the
encoding's Taylor matrix by monomials of degree less than `s`. Assign to such a
column its block number `s - degree`, leaving block zero for the very first
column.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

/-- Exponents for terms in `r` variables. -/
abbrev Multi (r : ℕ) := Fin r →₀ ℕ

/-- An indexing of the Taylor coefficients in decreasing degree order. -/
structure JetIndex (s r d : ℕ) where
  power : Fin d → Multi r
  lt (j) : (power j).degree < s
  anti : Antitone (fun j ↦ (power j).degree)
  inj : Function.Injective power
  cover (u : Multi r) : u.degree < s → ∃ j, power j = u

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)

/-- Degreeing of matrix indices, i.e., assignment to blocks. -/
def wt : Fin (d + 1) → Fin (s + 1) :=
  Fin.cases 0 (fun j ↦ ⟨s - (J.power j).degree, by omega⟩)

@[simp] theorem wt_zero : J.wt 0 = 0 := rfl

@[simp] theorem val_wt_succ (j : Fin d) :
    (J.wt j.succ).val = s - (J.power j).degree := by simp [wt]

theorem monotone_wt : Monotone J.wt := by
  refine Fin.cases (fun i _ ↦ by simp) (fun i ↦ ?_)
  refine Fin.cases ?_ (fun j hij ↦ ?_)
  · simp
  rw [Fin.le_def, J.val_wt_succ, J.val_wt_succ]
  exact Nat.sub_le_sub_left (J.anti (Fin.succ_le_succ_iff.mp hij)) s

theorem wt_onto [NeZero r] : Function.Surjective J.wt := by
  refine Fin.cases ⟨0, rfl⟩ fun i ↦ ?_
  let u : Multi r := Finsupp.single 0 (s - i.val - 1)
  have deg : u.degree = s - i.val - 1 := Finsupp.degree_single ..
  obtain ⟨j, hj⟩ := J.cover u (by omega)
  refine ⟨j.succ, Fin.ext ?_⟩
  rw [J.val_wt_succ, hj, deg, Fin.val_succ]
  omega

/-- An earlier exponent cannot be dominated by a later one. -/
theorem not_power_le {i j : Fin d} (h : i < j) : ¬ J.power i ≤ J.power j := by
  intro hij
  obtain ⟨u, hu⟩ := exists_add_of_le hij
  have deg : u.degree = 0 := by
    simpa [hu] using J.anti h.le
  rw [Finsupp.degree_eq_zero_iff] at deg
  rw [deg, add_zero] at hu
  exact h.ne' (J.inj hu)

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Central_TaylorMatrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The Taylor-matrix motion

This is the horizontal motion `A_F` of Main, §“From a constant Taylor
expansion to a central translation”. The rows are the Taylor expansions
of a list of polynomials: `F`, followed by all monomials of degree
less than `s` in decreasing degree order. Therefore any linear combination
of rows is another Taylor expansion. In particular changing coordinates
by `A_F(t)⁻¹` gives polynomials with standard basis vectors as their
rows at `t`. At `t'` close to `t`, entries in each such row with lower
degrees than the designated entry must vanish to order at least the gap
in degree (for the top row, declared to have degree `s`, this follows
from vanishing through degrees less than `s` at `t`). This proves
horizontality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open MvPolynomial

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R A : Type*} [CommRing R] [CommRing A]

def row : Fin (d + 1) → MvPolynomial (Fin r) ℤ :=
  Fin.cases F fun i ↦ monomial (J.power i) 1

@[simp] theorem row_zero : J.row F 0 = F := rfl

@[simp] theorem row_succ (i : Fin d) :
    J.row F i.succ = monomial (J.power i) 1 := by simp [row]

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Central_CoordinateRestriction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinate wires

Feed the Taylor motion into the horizontal interpolation lemma along
any of the coordinate lines.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open MvPolynomial HorizontalPacket

namespace JetIndex

variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R : Type} [CommRing R] (base : Fin r → R) (i : Fin r)

def shape [NeZero r] : Shape d s where
  wt := J.wt
  mono := J.monotone_wt
  onto := J.wt_onto

def axis : Fin r → Polynomial R :=
  Function.update (Polynomial.C ∘ base) i Polynomial.X

end JetIndex

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Central_Grid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding on a grid

Overlay a translate of the encoding polynomial at each grid node, with
independent multiplicities. Evaluate the Taylor-matrix motion for this
sum on the shifted grid. Increasing just the `j`-th multiplicity realizes
our prescribed central translation at the `j`-th node, giving a match
(except the rare wraparound case).
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open MvPolynomial OAI.NumberTheory.ABC.Transport

variable {s r d m M : ℕ}

/-- Grid of `m^r` nodes. -/
abbrev Node (r m : ℕ) := Fin r → Fin m

/-- A grid point over a specified ring. -/
def point (R : Type) [CommRing R] (j : Node r m) : Fin r → R :=
  fun i ↦ (j i).val

/-- Multiplicities, up to and including `M`. -/
abbrev Color (r m M : ℕ) := Node r m → Fin (M+1)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Central_Parameters
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters and rounding for central transport

Fix aperture and starting box log scale. Fix Hermite parameters to make
leakage small even for all variables. Given encoding bounds, pick a
sufficiently large log scale on the geometric grid; show that expansion
to that scale and interpolation along the wires fit in the budget.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open Real Filter AlgebraicTransport.Hermite

def wireCost (m ν : ℕ) (H : ℝ) : ℝ :=
  10 * m * ν * (Real.log (2 + m) + H)

def wireLeak (d : ℕ) (a σ : ℝ) : ℝ :=
  10 * (d : ℝ)^3 * σ / a

def slack (d : ℕ) (L : ℝ) : ℝ :=
  exp (-L / (64 * (d : ℝ)))

/-- Grid parameters for leakage, fixed before the encoding. -/
structure Parameters (r d : ℕ) (a L : ℝ) where
  σ : ℝ
  pos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  one : σ ≤ 1
  leak : (r : ℝ) * wireLeak d a σ ≤ slack d L
  M : ℕ
  wrap : 1 ≤ slack d L * (M + 1 : ℝ)

namespace Parameters

variable {r d : ℕ} {a L : ℝ}

variable (p : Parameters r d a L)

def slope : ℝ := 2 / p.σ ^ 2 + 1

/-- Multiplier in the log bound for the integer masks. -/
def radius : ℝ := 1 + (r + 2) * p.slope + p.M

def factor : ℝ := 10 * p.slope * (p.slope + 2)

end Parameters

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_TaylorCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Independent Taylor coefficients

Over a field, interpolation on values implies interpolation of jets after a controlled
increase in degree. Extract monomials whose jets form a basis. Consequently, at the point
provided by `generators`, jets on suitable monomials are linearly independent over ℤ.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial
open scoped Matrix

variable {ι κ ν : Type*} {R S : Type*} [CommRing R] [CommRing S] {m s : ℕ}

/-! ## Quotient by the jet ideal -/

/-- Quotient map to jets (around zero). -/
abbrev trunc (s : ℕ) :=
  Ideal.Quotient.mk (idealOfVars ι R ^ s)

/-! ## Sparse polynomials -/

/-! ## Interpolation -/

/-! ## Jet at an integral point -/

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_SmallQuotient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A quotient with small coefficients

We want integer polynomials `P` and `Q` with `Q/P` having Taylor coefficients
matching a given integral constant up to the desired order. The packing argument
allows a bigger box for the coefficients of `Q` than for `P`.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial
open NumberField Real

variable {L : Type*} [Field L] [NumberField L]

/-! ## Collision lemma -/

variable {R S : ℝ}

@[reducible] noncomputable def _root_.ec43541_3918_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def _root_.ec43541_3918_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def _root_.ec43541_3918_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def _root_.ec43541_3918_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def _root_.ec43541_3918_1_28 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec43541_3918_1_32 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def _root_.ec43541_3918_1_134 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def _root_.ec43541_3918_1_137 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

/-! ## Bounds -/

variable {ι κ : Type*} {m s M : ℕ} {U : ℝ} {b : ι → 𝓞 L}

/-! ## Boxes -/

abbrev Box (κ : Type*) (R : ℝ) :=
  κ → Fin ⌈exp R⌉₊

def boxVal (x : Box κ R) (i : κ) : ℤ := (x i).val

@[reducible] noncomputable def _root_.ec43541_7572_1_0 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec43541_7572_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def _root_.ec43541_7572_1_4 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def _root_.ec43541_7572_1_7 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec43541_7572_1_9 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec43541_7572_1_13 :
    Real :=
  ec43541_7572_1_0 ec43541_7572_1_4

@[reducible] noncomputable def _root_.ec43541_7572_1_30 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))

@[reducible] noncomputable def _root_.ec43541_7669_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec43541_7669_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def _root_.ec43541_7669_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def _root_.ec43541_7669_1_10 :
    CommSemiring Int :=
  @CommRing.toCommSemiring Int Int.instCommRing

@[reducible] noncomputable def _root_.ec43541_7669_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def _root_.ec43541_7669_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def _root_.ec43541_7669_1_28 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec43541_7669_1_42 :
    Real → Real → Real :=
  @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd)

@[reducible] noncomputable def _root_.ec43541_7669_1_44 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec43541_7669_1_54 :
    Real :=
  ec43541_7669_1_4 ec43541_7669_1_22

@[reducible] noncomputable def _root_.ec43541_7669_1_145 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))

/-! ## Quotient -/

variable [Finite ι]

@[reducible] noncomputable def _root_.ec43541_9219_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def _root_.ec43541_9219_1_3 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec43541_9219_1_10 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def _root_.ec43541_9219_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec43541_9219_1_22 :
    Real :=
  ec43541_9219_1_3 ec43541_9219_1_10

@[reducible] noncomputable def _root_.ec43541_9919_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

@[reducible] noncomputable def _root_.ec43541_9919_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def _root_.ec43541_9919_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def _root_.ec43541_9919_1_10 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec43541_9919_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def _root_.ec43541_9919_1_36 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def _root_.ec43541_9919_1_42 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec43541_9919_1_59 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec43541_9919_1_80 :
    Real :=
  ec43541_9919_1_10 ec43541_9919_1_36

@[reducible] noncomputable def _root_.ec43541_9919_1_192 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def _root_.ec43541_9919_1_193 :
    Real :=
  @OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))

@[reducible] noncomputable def _root_.ec43541_9919_1_199 :
    Real :=
  @OfNat.ofNat Real (nat_lit 64) (@instOfNatAtLeastTwo Real (nat_lit 64) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 63) (instOfNatNat (nat_lit 63))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 62) (instOfNatNat (nat_lit 62))))))

@[reducible] noncomputable def _root_.ec43541_10035_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def _root_.ec43541_10035_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def _root_.ec43541_10035_1_12 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec43541_10035_1_18 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec43541_10035_1_71 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Denominators
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing the denominator

Given the quotient of integer polynomials, introduce a new variable to obtain a genuine
integer polynomial, still having the correct jet. Explicit cost bound.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial
open NumberField Real

variable {s : ℕ}

/-! ## Functoriality (base change and adding variables) -/

/-! ## Finite geometric series -/

variable {κ : Type*}

/-- Reciprocal trick: with `t` evaluating to the reciprocal of `p`, this polynomial
is congruent to `q/p` on jets. -/
def clearDen (s : ℕ) (t : κ) (p q : MvPolynomial κ ℤ) : MvPolynomial κ ℤ :=
  q * X t * ∑ i ∈ Finset.range s, (1 - p * X t) ^ i

variable {M : ℕ}

variable {R J : ℝ}

@[reducible] noncomputable def ec98938_5036_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec98938_5036_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def ec98938_5036_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec98938_5036_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

@[reducible] noncomputable def ec98938_5036_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec98938_5036_1_25 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec98938_5036_1_105 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec98938_5036_1_107 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec98938_5036_1_138 :
    Real → Real :=
  fun (R : Real) ↦ ec98938_5036_1_25 ec98938_5036_1_105 R

@[reducible] noncomputable def ec98938_5036_1_143 :
    Real → Real :=
  fun (R : Real) ↦ ec98938_5036_1_25 ec98938_5036_1_107 R

@[reducible] noncomputable def ec98938_5036_1_145 :
    Real → Real :=
  fun (R : Real) ↦ Real.exp (ec98938_5036_1_138 R)

@[reducible] noncomputable def ec98938_5036_1_146 :
    Real → Real :=
  fun (R : Real) ↦ Real.exp (ec98938_5036_1_143 R)

@[reducible] noncomputable def ec98938_5036_1_174 :
    Real → Real :=
  fun (R : Real) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec98938_5036_1_22 (ec98938_5036_1_146 R)

@[reducible] noncomputable def ec98938_5534_1_1 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec98938_5534_1_4 :
    NonAssocSemiring Real :=
  @Semiring.toNonAssocSemiring Real Real.semiring

@[reducible] noncomputable def ec98938_5534_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 327679))

@[reducible] noncomputable def ec98938_5534_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec98938_5534_1_12 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_5534_1_1 s

@[reducible] noncomputable def ec98938_5534_1_14 :
    [self : HMul Real Real Real] → Real → Real → Real :=
  @HMul.hMul Real Real Real

@[reducible] noncomputable def ec98938_5534_1_17 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec98938_5534_1_28 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec98938_5534_1_34 :
    Real → Real → Real :=
  @ec98938_5534_1_14 (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec98938_5534_1_43 :
    Real :=
  ec98938_5534_1_1 ec98938_5534_1_17

@[reducible] noncomputable def ec98938_5534_1_44 :
    Real → Real → Real :=
  fun (J : Real) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) J

@[reducible] noncomputable def ec98938_5534_1_50 :
    Real → Real → Real :=
  fun (R : Real) ↦ ec98938_5534_1_34 R

@[reducible] noncomputable def ec98938_5534_1_70 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec98938_5534_1_34 (ec98938_5534_1_12 s)

@[reducible] noncomputable def ec98938_5534_1_79 :
    Nat → Real :=
  fun (s : Nat) ↦ @Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddCommMonoidWithOne.toAddMonoidWithOne Real (@NonAssocSemiring.toAddCommMonoidWithOne Real ec98938_5534_1_4))) s

@[reducible] noncomputable def ec98938_5534_1_81 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_50 R (ec98938_5534_1_12 s)

@[reducible] noncomputable def ec98938_5534_1_90 :
    Real → Real :=
  fun (R : Real) ↦ ec98938_5534_1_50 R ec98938_5534_1_28

@[reducible] noncomputable def ec98938_5534_1_97 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_5534_1_70 s ec98938_5534_1_28

@[reducible] noncomputable def ec98938_5534_1_98 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec98938_5534_1_17)))

@[reducible] noncomputable def ec98938_5534_1_100 :
    Real :=
  @OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))

@[reducible] noncomputable def ec98938_5534_1_101 :
    Real :=
  @OfNat.ofNat Real (nat_lit 32) (@instOfNatAtLeastTwo Real (nat_lit 32) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 31) (instOfNatNat (nat_lit 31))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))

@[reducible] noncomputable def ec98938_5534_1_112 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_50 R (ec98938_5534_1_97 s)

@[reducible] noncomputable def ec98938_5534_1_116 :
    Real → Real :=
  fun (R : Real) ↦ ec98938_5534_1_34 ec98938_5534_1_98 R

@[reducible] noncomputable def ec98938_5534_1_117 :
    Real → Real :=
  fun (R : Real) ↦ ec98938_5534_1_34 ec98938_5534_1_100 R

@[reducible] noncomputable def ec98938_5534_1_118 :
    Real → Real :=
  fun (R : Real) ↦ Real.exp (ec98938_5534_1_117 R)

@[reducible] noncomputable def ec98938_5534_1_122 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_5534_1_34 ec98938_5534_1_101 (ec98938_5534_1_12 s)

@[reducible] noncomputable def ec98938_5534_1_134 :
    Real → Real → Real :=
  fun (R J : Real) ↦ ec98938_5534_1_44 J (ec98938_5534_1_116 R)

@[reducible] noncomputable def ec98938_5534_1_139 :
    Real → Real → Real :=
  fun (R J : Real) ↦ Real.exp (ec98938_5534_1_134 R J)

@[reducible] noncomputable def ec98938_5534_1_142 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec98938_5534_1_34 (ec98938_5534_1_122 s)

@[reducible] noncomputable def ec98938_5534_1_143 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_142 s R

@[reducible] noncomputable def ec98938_5534_1_145 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_70 s (ec98938_5534_1_117 R)

@[reducible] noncomputable def ec98938_5534_1_152 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec98938_5534_1_118 R) s

@[reducible] noncomputable def ec98938_5534_1_153 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_5534_1_142 s ec98938_5534_1_28

@[reducible] noncomputable def ec98938_5534_1_165 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_44 J (ec98938_5534_1_143 s R)

@[reducible] noncomputable def ec98938_5534_1_166 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (R J : Real) ↦ Real.exp (ec98938_5534_1_165 s R J)

@[reducible] noncomputable def ec98938_5534_1_185 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_50 R (ec98938_5534_1_153 s)

@[reducible] noncomputable def ec98938_5534_1_231 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ @ec98938_5534_1_14 (@instHMul Real (@Distrib.toMul Real (@NonUnitalNonAssocSemiring.toDistrib Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring Real ec98938_5534_1_4)))) (ec98938_5534_1_79 s) (ec98938_5534_1_152 s R)

@[reducible] noncomputable def ec98938_5534_1_267 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_34 (ec98938_5534_1_139 R J) (ec98938_5534_1_231 s R)

@[reducible] noncomputable def ec98938_5534_1_581 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_5534_1_231 s R

@[reducible] noncomputable def ec98938_5534_1_582 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_267 s R J

@[reducible] noncomputable def ec98938_5534_1_584 :
    Nat → Real → Real → Real :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_166 s R J

@[reducible] noncomputable def ec98938_7219_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec98938_7219_1_9 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec98938_7219_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

@[reducible] noncomputable def ec98938_7219_1_15 :
    Nat → Real :=
  fun (M : Nat) ↦ ec98938_7219_1_9 M

@[reducible] noncomputable def ec98938_7219_1_17 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_7219_1_9 s

@[reducible] noncomputable def ec98938_7219_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec98938_7219_1_29 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec98938_7219_1_35 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec98938_7219_1_44 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec98938_7219_1_53 :
    Nat → Nat → Nat :=
  @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)

@[reducible] noncomputable def ec98938_7219_1_56 :
    Real → Real → Real :=
  fun (R : Real) ↦ ec98938_7219_1_44 R

@[reducible] noncomputable def ec98938_7219_1_58 :
    Real :=
  ec98938_7219_1_9 ec98938_7219_1_19

@[reducible] noncomputable def ec98938_7219_1_65 :
    Real :=
  ec98938_7219_1_9 ec98938_7219_1_29

@[reducible] noncomputable def ec98938_7219_1_93 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec98938_7219_1_44 (ec98938_7219_1_17 s)

@[reducible] noncomputable def ec98938_7219_1_121 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_56 R (ec98938_7219_1_17 s)

@[reducible] noncomputable def ec98938_7219_1_143 :
    Nat → Nat :=
  fun (M : Nat) ↦ ec98938_7219_1_53 M ec98938_7219_1_29

@[reducible] noncomputable def ec98938_7219_1_145 :
    Real → Real :=
  fun (R : Real) ↦ ec98938_7219_1_56 R ec98938_7219_1_35

@[reducible] noncomputable def ec98938_7219_1_159 :
    Nat → Real :=
  fun (M : Nat) ↦ ec98938_7219_1_9 (ec98938_7219_1_143 M)

@[reducible] noncomputable def ec98938_7219_1_165 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_7219_1_93 s ec98938_7219_1_35

@[reducible] noncomputable def ec98938_7219_1_172 :
    Real :=
  @OfNat.ofNat Real (nat_lit 32) (@instOfNatAtLeastTwo Real (nat_lit 32) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 31) (instOfNatNat (nat_lit 31))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))

@[reducible] noncomputable def ec98938_7219_1_181 :
    Nat → Nat → Nat :=
  fun (s M : Nat) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) s (ec98938_7219_1_143 M)

@[reducible] noncomputable def ec98938_7219_1_192 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7219_1_9 (ec98938_7219_1_181 s M)

@[reducible] noncomputable def ec98938_7219_1_195 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_93 s (ec98938_7219_1_145 R)

@[reducible] noncomputable def ec98938_7219_1_206 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7219_1_93 s (ec98938_7219_1_159 M)

@[reducible] noncomputable def ec98938_7219_1_216 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_7219_1_44 ec98938_7219_1_172 (ec98938_7219_1_17 s)

@[reducible] noncomputable def ec98938_7219_1_244 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec98938_7219_1_44 (ec98938_7219_1_216 s)

@[reducible] noncomputable def ec98938_7219_1_247 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_244 s R

@[reducible] noncomputable def ec98938_7219_1_263 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_7219_1_244 s ec98938_7219_1_35

@[reducible] noncomputable def ec98938_7219_1_264 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7219_1_9 (ec98938_7219_1_53 (ec98938_7219_1_143 M) (ec98938_7219_1_181 s M))

@[reducible] noncomputable def ec98938_7219_1_287 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_56 R (ec98938_7219_1_263 s)

@[reducible] noncomputable def ec98938_7219_1_294 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec98938_7219_1_35 (ec98938_7219_1_264 s M)

@[reducible] noncomputable def ec98938_7219_1_502 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7219_1_294 s M

@[reducible] noncomputable def ec98938_7219_1_503 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_7219_1_247 s R

@[reducible] noncomputable def ec98938_7285_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

@[reducible] noncomputable def ec98938_7285_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

@[reducible] noncomputable def ec98938_7285_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec98938_7285_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def ec98938_7285_1_13 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_7285_1_5 s

@[reducible] noncomputable def ec98938_7285_1_16 :
    Nat → Real :=
  fun (M : Nat) ↦ ec98938_7285_1_5 M

@[reducible] noncomputable def ec98938_7285_1_19 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec98938_7285_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def ec98938_7285_1_27 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec98938_7285_1_38 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec98938_7285_1_48 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec98938_7285_1_51 :
    Nat → Nat → Nat :=
  @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)

@[reducible] noncomputable def ec98938_7285_1_55 :
    Real :=
  ec98938_7285_1_5 ec98938_7285_1_27

@[reducible] noncomputable def ec98938_7285_1_61 :
    Real :=
  ec98938_7285_1_5 ec98938_7285_1_19

@[reducible] noncomputable def ec98938_7285_1_86 :
    Nat → Real → Real :=
  fun (M : Nat) ↦ ec98938_7285_1_48 (ec98938_7285_1_16 M)

@[reducible] noncomputable def ec98938_7285_1_110 :
    Nat → Nat :=
  fun (M : Nat) ↦ ec98938_7285_1_51 M ec98938_7285_1_27

@[reducible] noncomputable def ec98938_7285_1_119 :
    Nat → Real :=
  fun (M : Nat) ↦ ec98938_7285_1_5 (ec98938_7285_1_110 M)

@[reducible] noncomputable def ec98938_7285_1_121 :
    Nat → Real :=
  fun (M : Nat) ↦ ec98938_7285_1_86 M ec98938_7285_1_38

@[reducible] noncomputable def ec98938_7285_1_125 :
    Real :=
  @OfNat.ofNat Real (nat_lit 32) (@instOfNatAtLeastTwo Real (nat_lit 32) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 31) (instOfNatNat (nat_lit 31))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))

@[reducible] noncomputable def ec98938_7285_1_127 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))

@[reducible] noncomputable def ec98938_7285_1_131 :
    Nat → Real :=
  fun (s : Nat) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec98938_7285_1_13 s) ec98938_7285_1_26

@[reducible] noncomputable def ec98938_7285_1_133 :
    Nat → Nat → Nat :=
  fun (s M : Nat) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) s (ec98938_7285_1_110 M)

@[reducible] noncomputable def ec98938_7285_1_145 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7285_1_5 (ec98938_7285_1_133 s M)

@[reducible] noncomputable def ec98938_7285_1_149 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7285_1_48 (ec98938_7285_1_13 s) (ec98938_7285_1_119 M)

@[reducible] noncomputable def ec98938_7285_1_158 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_7285_1_48 ec98938_7285_1_125 (ec98938_7285_1_13 s)

@[reducible] noncomputable def ec98938_7285_1_163 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7285_1_86 M (ec98938_7285_1_131 s)

@[reducible] noncomputable def ec98938_7285_1_182 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_7285_1_48 (ec98938_7285_1_158 s) R

@[reducible] noncomputable def ec98938_7285_1_202 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7285_1_5 (ec98938_7285_1_51 (ec98938_7285_1_110 M) (ec98938_7285_1_133 s M))

@[reducible] noncomputable def ec98938_7285_1_216 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_7285_1_48 ec98938_7285_1_127 (ec98938_7285_1_131 s)

@[reducible] noncomputable def ec98938_7285_1_253 :
    Nat → Real → Real :=
  fun (s : Nat) ↦ ec98938_7285_1_48 (ec98938_7285_1_216 s)

@[reducible] noncomputable def ec98938_7285_1_264 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7285_1_253 s (ec98938_7285_1_16 M)

@[reducible] noncomputable def ec98938_7285_1_267 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_7285_1_253 s ec98938_7285_1_38

@[reducible] noncomputable def ec98938_7285_1_279 :
    Nat → Nat → Real → Real :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_48 (ec98938_7285_1_264 s M) R

@[reducible] noncomputable def ec98938_7285_1_292 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7285_1_86 M (ec98938_7285_1_267 s)

@[reducible] noncomputable def ec98938_7285_1_310 :
    Nat → Nat → Real → Real :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_48 (ec98938_7285_1_202 s M) (ec98938_7285_1_182 s R)

@[reducible] noncomputable def ec98938_7285_1_771 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7285_1_145 s M

@[reducible] noncomputable def ec98938_7285_1_772 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7285_1_149 s M

@[reducible] noncomputable def ec98938_7285_1_780 :
    Nat → Nat → Real :=
  fun (s M : Nat) ↦ ec98938_7285_1_202 s M

@[reducible] noncomputable def ec98938_7285_1_790 :
    Nat → Nat → Real → Real :=
  fun (s M : Nat) (R : Real) ↦ ec98938_7285_1_310 s M R

@[reducible] noncomputable def ec98938_7413_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

@[reducible] noncomputable def ec98938_7413_1_4 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def ec98938_7413_1_6 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_7413_1_4 s

@[reducible] noncomputable def ec98938_7413_1_8 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec98938_7413_1_13 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def ec98938_7413_1_15 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def ec98938_7413_1_19 :
    Real :=
  ec98938_7413_1_4 ec98938_7413_1_8

@[reducible] noncomputable def ec98938_7413_1_33 :
    Real :=
  @OfNat.ofNat Real (nat_lit 32) (@instOfNatAtLeastTwo Real (nat_lit 32) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 31) (instOfNatNat (nat_lit 31))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))))))

@[reducible] noncomputable def ec98938_7413_1_35 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec98938_7413_1_8)))

@[reducible] noncomputable def ec98938_7413_1_50 :
    Real → Real :=
  fun (R : Real) ↦ ec98938_7413_1_15 ec98938_7413_1_35 R

@[reducible] noncomputable def ec98938_7413_1_56 :
    Nat → Real :=
  fun (s : Nat) ↦ ec98938_7413_1_15 ec98938_7413_1_33 (ec98938_7413_1_6 s)

@[reducible] noncomputable def ec98938_7413_1_67 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_7413_1_15 (ec98938_7413_1_56 s) R

@[reducible] noncomputable def ec98938_7413_1_158 :
    Nat → Real → Real :=
  fun (s : Nat) (R : Real) ↦ ec98938_7413_1_67 s R

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Existence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of the encoding lemma

Choosing the degrees and estimating the costs.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open NumberField Real

variable {ℓ s : ℕ}

@[reducible] noncomputable def _root_.ec65329_1969_1_0 :
    Real → Real → Prop :=
  @LE.le Real Real.instLE

@[reducible] noncomputable def _root_.ec65329_1969_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5))

@[reducible] noncomputable def _root_.ec65329_1969_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

@[reducible] noncomputable def _root_.ec65329_1969_1_6 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec65329_1969_1_11 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def _root_.ec65329_1969_1_15 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec65329_1969_1_18 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec65329_1969_1_24 :
    Real :=
  ec65329_1969_1_6 ec65329_1969_1_11

@[reducible] noncomputable def _root_.ec65329_1969_1_46 :
    Real :=
  @OfNat.ofNat Real (nat_lit 64) (@instOfNatAtLeastTwo Real (nat_lit 64) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 63) (instOfNatNat (nat_lit 63))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 62) (instOfNatNat (nat_lit 62))))))

@[reducible] noncomputable def _root_.ec65329_3529_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def _root_.ec65329_3529_1_5 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec65329_3529_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 721))

@[reducible] noncomputable def _root_.ec65329_3529_1_12 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def _root_.ec65329_3529_1_13 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def _root_.ec65329_3529_1_18 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def _root_.ec65329_3529_1_22 :
    Real :=
  @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)

@[reducible] noncomputable def _root_.ec65329_3529_1_23 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec65329_3529_1_29 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec65329_3529_1_36 :
    Real :=
  ec65329_3529_1_5 ec65329_3529_1_18

@[reducible] noncomputable def _root_.ec65329_3529_1_38 :
    Real :=
  ec65329_3529_1_5 ec65329_3529_1_12

@[reducible] noncomputable def _root_.ec65329_3529_1_65 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def _root_.ec65329_3861_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def _root_.ec65329_3861_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

@[reducible] noncomputable def _root_.ec65329_3861_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec65329_3861_1_22 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec65329_3861_1_29 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec65329_3861_1_39 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec65329_3861_1_180 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def _root_.ec65329_3962_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def _root_.ec65329_3962_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3276799))

@[reducible] noncomputable def _root_.ec65329_3962_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def _root_.ec65329_3962_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 209711999))

@[reducible] noncomputable def _root_.ec65329_3962_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19199))

@[reducible] noncomputable def _root_.ec65329_3962_1_14 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec65329_3962_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def _root_.ec65329_3962_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def _root_.ec65329_3962_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 639))

@[reducible] noncomputable def _root_.ec65329_3962_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1599))

@[reducible] noncomputable def _root_.ec65329_3962_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def _root_.ec65329_3962_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 209715199))

@[reducible] noncomputable def _root_.ec65329_3962_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 209721599))

@[reducible] noncomputable def _root_.ec65329_3962_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec65329_3962_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 419423999))

@[reducible] noncomputable def _root_.ec65329_3962_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def _root_.ec65329_3962_1_42 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def _root_.ec65329_3962_1_45 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def _root_.ec65329_3962_1_58 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec65329_3962_1_65 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def _root_.ec65329_3962_1_73 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec65329_3962_1_105 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec65329_3962_1_120 :
    Real :=
  ec65329_3962_1_14 ec65329_3962_1_45

@[reducible] noncomputable def _root_.ec65329_3962_1_141 :
    Real :=
  ec65329_3962_1_14 ec65329_3962_1_65

@[reducible] noncomputable def _root_.ec65329_3962_1_253 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec65329_3962_1_344 :
    Real :=
  @OfNat.ofNat Real (nat_lit 64) (@instOfNatAtLeastTwo Real (nat_lit 64) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 63) (instOfNatNat (nat_lit 63))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 62) (instOfNatNat (nat_lit 62))))))

@[reducible] noncomputable def _root_.ec65329_3962_1_350 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def _root_.ec65329_4070_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def _root_.ec65329_4070_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

@[reducible] noncomputable def _root_.ec65329_4070_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4915199))

@[reducible] noncomputable def _root_.ec65329_4070_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19199))

@[reducible] noncomputable def _root_.ec65329_4070_1_10 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec65329_4070_1_14 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 67108607))

@[reducible] noncomputable def _root_.ec65329_4070_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 33554175))

@[reducible] noncomputable def _root_.ec65329_4070_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

@[reducible] noncomputable def _root_.ec65329_4070_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8388607))

@[reducible] noncomputable def _root_.ec65329_4070_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

@[reducible] noncomputable def _root_.ec65329_4070_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

@[reducible] noncomputable def _root_.ec65329_4070_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16777215))

@[reducible] noncomputable def _root_.ec65329_4070_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

@[reducible] noncomputable def _root_.ec65329_4070_1_46 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def _root_.ec65329_4070_1_50 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def _root_.ec65329_4070_1_51 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec65329_4070_1_63 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec65329_4070_1_65 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec65329_4070_1_89 :
    Real :=
  ec65329_4070_1_10 ec65329_4070_1_46

@[reducible] noncomputable def _root_.ec65329_4070_1_95 :
    Real :=
  ec65329_4070_1_10 ec65329_4070_1_50

@[reducible] noncomputable def _root_.ec65329_4070_1_202 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec65329_4070_1_283 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def _root_.ec65329_4298_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

@[reducible] noncomputable def _root_.ec65329_4298_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1023))

@[reducible] noncomputable def _root_.ec65329_4298_1_8 :
    Nat → Real :=
  @Nat.cast Real Real.instNatCast

@[reducible] noncomputable def _root_.ec65329_4298_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

@[reducible] noncomputable def _root_.ec65329_4298_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10879))

@[reducible] noncomputable def _root_.ec65329_4298_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 69945))

@[reducible] noncomputable def _root_.ec65329_4298_1_20 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def _root_.ec65329_4298_1_21 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

@[reducible] noncomputable def _root_.ec65329_4298_1_23 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def _root_.ec65329_4298_1_25 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

@[reducible] noncomputable def _root_.ec65329_4298_1_26 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

@[reducible] noncomputable def _root_.ec65329_4298_1_32 :
    Nat :=
  @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def _root_.ec65329_4298_1_38 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)

@[reducible] noncomputable def _root_.ec65329_4298_1_56 :
    Real → Real → Real :=
  @HMul.hMul Real Real Real (@instHMul Real Real.instMul)

@[reducible] noncomputable def _root_.ec65329_4298_1_58 :
    Real :=
  ec65329_4298_1_8 ec65329_4298_1_32

@[reducible] noncomputable def _root_.ec65329_4298_1_59 :
    Real :=
  ec65329_4298_1_8 ec65329_4298_1_20

@[reducible] noncomputable def _root_.ec65329_4298_1_99 :
    Real → Nat → Real :=
  @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))

@[reducible] noncomputable def _root_.ec65329_4298_1_116 :
    Real :=
  @OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))

@[reducible] noncomputable def _root_.ec65329_4298_1_118 :
    Real :=
  @OfNat.ofNat Real (nat_lit 1024) (@instOfNatAtLeastTwo Real (nat_lit 1024) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1023) (instOfNatNat (nat_lit 1023))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1022) (instOfNatNat (nat_lit 1022))))))

@[reducible] noncomputable def _root_.ec65329_4298_1_123 :
    Real :=
  @OfNat.ofNat Real (nat_lit 64) (@instOfNatAtLeastTwo Real (nat_lit 64) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 63) (instOfNatNat (nat_lit 63))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 62) (instOfNatNat (nat_lit 62))))))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ExceptionalPolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

open Filter MvPolynomial NumberField

namespace Descent

variable {ι α : Type}

/-! ### Linear algebra -/

/-! ### Trace detection -/

/-! ### The exceptional polynomial -/

/-! ### Common field and supply of reductions -/

section
open OAI.NumberTheory.Transcendence (qbar)

abbrev Stage := FiniteGaloisIntermediateField ℚ qbar

end

/-! ### Simultaneous avoidance -/

end Descent
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_FiniteObstruction_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two scales

We capture in `Pair` the key sizes needed to build the two-stage
transport. Use scale X for the start box and scale Y for the hub box.
Both must be within the mask budgets from WJ and make leakage
sufficiently small. As in WJ, for a fixed packet group (`d` here) we can
meet these demands by choosing X, Y to have roughly appropriate powers
of the master scale parameter S. The estimates here abstract away from
the digit and polarization data of WJ's `ABC.Assembly.Plan`, and target
the leakage of Main `prop:central` at scale Y in place of the
expand–match–contract leakage.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC Real

/-- Choice of two box scales. -/
structure Pair (d : ℕ) (S X Y : ℝ) : Prop where
  pos : 0 < d
  plenty : 64 * d ≤ S
  start : X = S ^ 196
  grid : ∃ r : ℕ, Y = (1 + 1 / (8 * d : ℝ)) ^ r * X
  lo : S ^ 214 ≤ Y
  hi : Y ≤ S ^ 215

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_Degree
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree bound in JetCount

See `JetCount.WittPolynomial` for explanation.
This grows extremely fast; not intended for actual evaluation.
-/

section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount

def coarse (n : ℕ) := (2 * 3 ^ 5) ^ n * 2 + 1

/-- Number of positive slots, for `n` rows, target center `k * B`,
and desired ratio `Q`. -/
def slots (n k Q : ℕ) : ℕ :=
  3 ^ (20 + 4 * k * ((2*Q+1) * coarse n))

def tests (n b E : ℕ) := b * (n * (E + 1) ^ n + 1)

def dilation (n E : ℕ) := (E + 1) * (n * (10*E + 2)) + 1

def number (n b E : ℕ) :=
  slots n (10*E) (tests n b E * dilation n E ^ n)

def buffer (E m : ℕ) := 2*(E + (m+1)) + m^3

def unitScale (n E m : ℕ) := n * (10*E + 2) * buffer E m

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_Divisibility
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {α σ R : Type} [CommRing R]

variable [DecidableEq α]

/-- Weight recording the exponent of the ith base slot. -/
@[expose] def baseWt (i : α) (a : α × Fin s) : ℝ :=
  if a = (i, 0) then 1 else 0

variable {w : σ → ℝ}
  {i : α}
  {r : α → ℕ}
  {d : ℝ}

/-! ## Formal variables for the substitutions -/

inductive Var (α : Type)
  | g
  | y (j : α)
  | δ (j : α)

open Var

def pack {A : Type} (G : A) (Y Δ : α → A) : Var α → A
  | g => G
  | y j => Y j
  | δ j => Δ j

/-- Weight in formal variables, charging one per G-base and k times weight
in the perturbations. -/
def charge (p k : ℕ) : Var α × Fin s → ℝ
  | (g, a) => if a = 0 then 1 else 0
  | (y _, _) => 0
  | (δ _, a) => k * (p : ℝ) ^ a.val

variable {k : ℕ}

/-! ## Freeing the multiplier -/

/-- Shear by powers of Yᵢ₀. In the Witt ring the resulting jth multiplier
has form `[Yᵢ₀]^(r j) Uⱼ`, with Uᵢ having base 1. -/
def slide (p : ℕ) (i : α) (r : α → ℕ) : Var α × Fin s → ℕ
  | (y j, a) => if j = i ∧ a = 0 then r j - 1 else r j * p ^ a.val
  | _ => 0

variable [CharP R p]

/-! ## Perturbation -/

/-- Shear on the perturbation variables, adding their cost to G₀-degree. -/
def shrink (p k : ℕ) : Var α × Fin s → ℕ
  | (δ _, a) => k * p ^ a.val
  | _ => 0

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_Exponents
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)

variable {α : Type} [Fintype α] {p m B : ℕ}

/-- Positive-slot exponents -/
@[expose] def above (e : Exps α (m+1)) : Exps α m :=
  Finsupp.equivFunOnFinite.symm (fun a => e (a.1,a.2.succ))

def plug (x : Exps α m × (α → Fin B)) : Exps α (m+1) :=
  Finsupp.equivFunOnFinite.symm fun a =>
    Fin.cases (x.2 a.1).val (fun j => x.1 (a.1,j)) a.2

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_Substitution
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution bounds

Energy using the superadditive-allowance Witt extension of a
filtration from Vojta; degree/order via `WDeg`/`WLow` as in ABC.Count.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {α R : Type}
  {s p E : ℕ}
  [Fact p.Prime]
  [CommRing R]
  {d : ℝ}

section
variable [CharP R p]

def allowance : EnergyFiltration.Allowance where
  val j := ↑(2 * j - 1 : ℕ)
  nn := by norm_num
  mono := by intro i j h; rw [Nat.cast_le]; omega
  supadd := by intro i j; rw [← Nat.cast_add, Nat.cast_le]; omega

end

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JetCount_InitialPolynomial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An initial nonzero Witt polynomial

Regularity of both frame pullback and share substitution implies
divisibility with all patterns. Use counting to impose these tests.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {α β K : Type}
  [Fintype α]
  [Field K]
  {m p E : ℕ}
  {c tol : ℝ}

variable [DecidableEq α] [Fact p.Prime]

@[expose] def Margin (n s E ρ D c tol : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ((t - 1) / n - t / E + (E + s) * ρ) * D ≤ t * (c - tol) - (c + tol)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_ProjectiveRadical
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded
open NumberField IsDedekindDomain

variable {ι E : Type} [Field E] [NumberField E]

open Classical in
/-- Logarithmic radical: primes where the orders aren't all the same,
counted with log norm / absolute degree. -/
def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

end OAI.NumberTheory.Vojta.Unbounded
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_UniformBound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear forms bound with effective degree control (interface)

A version of the paper's thm:forms with the following conventions.

* It's enough to handle unimodular frames over ℤ as basis changes, and
  we allow a list of just some bases.
* View a "basis" as an arbitrary tuple indexing entries in a finite tuple
  of form-values. They are not required actually independent or even
  nonrepeating; the change of basis data and pointwise relations are
  the only hypotheses connecting them.
* Rather than the field cost involving generators, already use the simpler
  (larger) one involving the degree and discriminant.
* State for arbitrary local selection function (in particular can
  select the maximizing basis at each place).
* "Effective" here refers just to an upper bound for the degree, and
  is expressed for an integer parameter `E` which scales as 1/ε.
  No control on the height of the equation or on the constant in the
  Diophantine bound.

`α` indexes coordinates in a basis, `β` indexes bases,
`γ` indexes form-values.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Fintype (card)

/-- Coefficient of projective height in the linear forms bound. -/
def factor (α γ : Type) [Fintype α] [Fintype γ] (E : ℕ) : ℝ :=
  card α + 100 * (card α : ℝ) ^ 2 * card γ / E

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_JointRadicalBound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith
open MvPolynomial
open Fintype (card)

variable {ι K : Type} [Field K]

namespace JointRadicalBound

/-! ### Frames -/

def a (z : ι → K) : Option (ι × Bool) → K
  | none => 1
  | some (i, false) => z i
  | some (i, true) => 1 - z i

def idx (b : ι → Bool) : Option ι → Option (ι × Bool)
  | none => none
  | some i => some (i, b i)

def base : ι → Bool := fun _ => false

section

variable [DecidableEq ι] {R : Type} [Ring R]

def mat (R : Type) [Ring R] (b : ι → Bool) : Matrix (Option ι) (Option ι) R :=
  Matrix.of fun i j => if i.elim false b then
    (if none = j then 1 else 0) - (if i = j then 1 else 0)
  else (if i = j then 1 else 0)

variable [Fintype ι]

lemma mat_mulVec (b : ι → Bool) (x : Option ι → R) (i : Option ι) :
    (mat R b).mulVec x i = if i.elim false b then x none - x i else x i := by
  cases h : i.elim false b <;>
    simp [mat, Matrix.mulVec, dotProduct, h, sub_mul, ite_mul, Finset.sum_sub_distrib]

lemma mat_mul (b : ι → Bool) :
    mat ℤ b * mat ℤ b = 1 := by
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  ext i
  simp only [mat_mulVec]
  cases h : i.elim false b <;> simp

def frame (b : ι → Bool) : (Matrix (Option ι) (Option ι) ℤ)ˣ :=
  ⟨_, _, mat_mul b, mat_mul b⟩

end

/-! ### Exception -/

def chart (P : MvPolynomial (Option ι) ℚ) : MvPolynomial ι ℚ :=
  bind₁ (fun i => i.elim 1 X) P

/-! ### Height calculation -/

/-! ### Conclusion -/

end JointRadicalBound
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_PolynomialCertificate_Residual
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Residuals after shared factors

See “A common jet for all bases” in the main paper. In one frame write
`f` for the auxiliary Witt polynomial in those coordinates. At Witt
arguments comprising products of powers of shared factors (with small
discrepancies), it admits representatives with large powers of their base
slots and controlled residual degrees/energies.

We divide *before* substituting digit polynomials, so need neither
coprimality nor lower degree bounds on them. This file does that step in
one frame, given hypotheses on the auxiliary polynomial.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable {α τ : Type} [Fintype τ]

/- `m e j` is the multiplicity for factor label `e` in coordinate `j`. -/
variable {m : τ → α → ℕ}

/-! ## Formal expansion -/

variable [NeZero s]

def baseSlot (e : τ) : (τ ⊕ α) × Fin s := (.inl e, 0)

/-! ## Cost in degree and energy -/

/-! ## Prescribed powers -/

/-! ## Specialize -/

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Format
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

open MvPolynomial

/-- `α` indexes coordinates within a basis, `β` bases, `γ` all forms;
`τ` indexes factors, `σ` variables. `E` is the pattern cap; we tie
the paper's parameter σ to it by σ=1/E. `k` is k_* (degree budget). -/
structure ProbePlan {α β γ : Type} (idx : β → α → γ)
    (τ σ : Type) [Fintype τ] (E k : ℕ) where
  mult : τ → γ → ℕ
  mult_le : ∀ e j, mult e j ≤ E
  len : τ → ℕ
  len_pos : ∀ e, 0 < len e
  budget : ∀ j, ∑ e, mult e j * len e ≤ k
  g : τ → MvPolynomial σ ℤ
  deg : ∀ e, (g e).totalDegree ≤ len e

namespace ProbePlan

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k)

/-- Whole digit polynomial. -/
def a (j : γ) : MvPolynomial σ ℤ :=
  ∏ e, F.g e ^ F.mult e j

/-- Its value. -/
def val {R : Type*} [CommRing R] (z : σ → R) (j : γ) : R :=
  aeval z (F.a j)

variable [Fintype α]

/-- Weight of a pattern in this basis. -/
def mass (b : β) (e : τ) : ℕ :=
  ∑ i, F.mult e (idx b i)

/-- β in the paper. -/
def quota (T : ℕ) (b : β) (e : τ) : ℕ :=
  ⌊(T : ℝ) * (((F.mass b e : ℝ) - 1) / Fintype.card α - F.mass b e / (E : ℝ))⌋₊

/-- β' in the paper. -/
def quota' (T J : ℕ) (b : β) (e : τ) : ℕ :=
  F.quota T b e - 2 * J

/-- p_B in the paper. -/
def h (T J : ℕ) (b : β) : MvPolynomial σ ℤ :=
  ∏ e, F.g e ^ F.quota' T J b e

/-- Its degree budget. -/
def degH (T J : ℕ) (b : β) : ℕ :=
  ∑ e, F.quota' T J b e * F.len e

/-- Allowed multiplier degree. -/
def L (T J : ℕ) (b : β) : ℕ :=
  (k + 1) * T - F.degH T J b

end ProbePlan

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Matching
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {α β γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {idx : β → α → γ} {τ σ : Type} [Fintype τ]

/-- Budget per digit: H/k with padding in increments of H/(kE). -/
def pad (E k : ℕ) (H i : ℝ) : ℝ :=
  (1 + i / E) * (H / k)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_LocalLosses
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open OAI.NumberTheory.Transcendence.Arith

/-- Remainder patterns. -/
abbrev Remainder (γ : Type) (E : ℕ) := {r : γ → Fin E // ∃ j, 0 < (r j).val}

/-- Axis (mass `E`) or remainder. We will add unit patterns later
as *extra* copies, used as "correction factors". -/
abbrev Pattern (γ : Type) (E : ℕ) := γ ⊕ Remainder γ E

variable {γ : Type} [DecidableEq γ] {E : ℕ}

def weights (e : Pattern γ E) (j : γ) : ℕ := match e with
  | .inl i => if i = j then E else 0
  | .inr r => (r.val j).val

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Factorization
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open NumberField Real OAI.NumberTheory.Transcendence.Arith
open Fintype (card)

variable {γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {E : ℕ} {a : γ → K}

/-- Patterns, plus correction factors (unit patterns). -/
abbrev Factors (γ : Type) (E : ℕ) := Pattern γ E ⊕ γ

section
variable [DecidableEq γ]

def powers : Factors γ E → γ → ℕ :=
  Sum.elim weights (fun i j => if i = j then 1 else 0)

end

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Padding
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slack for padding
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

def slack (E k : ℕ) (H : ℝ) : ℝ := H / k / E

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Construction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finding a plan

Common integer polynomials for digit recovery depending only on
lengths. `Factored.m` gives the budget to determine lengths. We
slightly pad the amount per digit to absorb rounding in the total
degree budget.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode

open Fintype (card)
open Real NumberField MvPolynomial
open OAI.NumberTheory.Transcendence.Arith

variable {α β γ τ K : Type} [Fintype τ] {E k : ℕ}

abbrev Axis (τ : Type) (k : ℕ) := Option (τ × Fin k)

/-- Allowed lengths (one per factor). -/
abbrev Lengths (k : ℕ) (r : τ → γ → ℕ) :=
  {len : τ → Fin (k + 1) // (∀ e, 0 < (len e).val) ∧ (∀ j, ∑ e, r e j * (len e).val ≤ k)}

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_ProbeSavings
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open Fintype (card)
open NumberField Filter
open OAI.NumberTheory.Transcendence.Arith

variable {α β γ K σ : Type} [Field K] [NumberField K]

/-- Size bound as required by the finite obstruction. -/
def Modest (k : ℕ) (H : ℝ) (z : σ → 𝓞 K) : Prop :=
  ∀ i (v : InfinitePlace K), v (z i : K) ≤ Real.exp (2 * H / k)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_ProbePlan_Recovery
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan

open NumberField Real MvPolynomial OAI.NumberTheory.Transcendence.Arith

variable {σ : Type}

variable {α β γ : Type} {idx : β → α → γ} {τ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k)

/-- Factor copies left after Taylor differentiation. -/
def retained [Fintype α] (T J : ℕ) (b : β) (e : τ) : ℕ :=
  F.quota' T J b e - J

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Transfer_JacobianInequalities
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jacobian inequalities at high points

Two milestones. The proofs use `RationalJac` as input to `RelativeJac`,
and the latter for both A and B. Compare Main lines 3139 (Jacobian
estimates on affine space) and 3920 (the passage through tuples).

We present open-subset bounds via asymptotic evaluations of the
function field at sequences of points. A fixed list of logarithmic
Jacobian charts is evaluated and, at each place separately, one such
chart picked. If its tuple is all units there the charge is zero;
otherwise a *single* prime step (zero at infinity). Weights/finsums
and heights are as in the previous bounded-degree Jacobian argument.

`Cheap` describes a scale large enough to absorb any multiple
depending on the choice of rate. For the application the rates may
themselves vary; this is important for extracting a single exceptional
locus independent of rate.

`RelativeJac`: evaluations in extensions E of bounded degree over
the base fields F (unbounded degrees). Includes a cost of relative
ramification. `NF.IsEval` says we have a ring map into the ultraproduct.

`RationalJac`: only rational targets (purely transcendental function
field), evaluating in the base fields. Here there is no relative
ramification term. We specify a ring hom rather than `NF.IsEval`
for convenience.
-/

section
noncomputable section
open OAI.NumberTheory.Vojta.Geometry Filter Module OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Unbounded

def NegligibleFieldCost {ι : Type} (u : Ultrafilter ι) (H : ι → ℝ) (F : ι → Type)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] : Prop :=
  ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
    ∀ C : ℝ → ℝ, ∀ᶠ i in u, C (r i) * cost (r i) (F i) ≤ H i

end OAI.NumberTheory.Vojta.Unbounded
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_UniformBoundOfObstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

open Filter NumberField MvPolynomial
open OAI.NumberTheory.ABC
open OAI.NumberTheory.Transcendence.Arith
open Fintype (card)
open scoped Matrix

namespace Assembly

variable {α β γ τ σ : Type} {idx : β → α → γ}
variable [Fintype α] [DecidableEq α] {E k s T₀ : ℕ} {ρ u : ℝ}
variable {base : β} {M : β → (Matrix α α ℤ)ˣ} {Q : MvPolynomial α ℚ}

/-! ### Choosing parameters for the obstruction -/

/-! ### The basis relations and exceptional equations -/

def frame (R : Type) [CommRing R] (m : (Matrix α α ℤ)ˣ) : (Matrix α α R)ˣ :=
  Units.map (Int.castRingHom R).mapMatrix.toMonoidHom m

/-! ### Assembly -/

end Assembly

open _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.Assembly

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_GeneratedExpressions
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A grammar for generated chart expressions (Main lines 3262ff).

We work in an ambient field, on a tuple of elements algebraically independent over
the rationals. Regard the tuple as generic affine coordinates. Instead of formal syntax
for composites of maps on the affine space, we can track the allowed transformations
of tuples within the field itself.

The quantity tracked by `Generated` stands for the logarithmic Jacobian. We generate it by
recipes implementing the chain rule. There is no need in the switches argument itself
to identify it as a Jacobian of some actual map: we can just prove the desired estimate
on the generated expressions, then show that actual Jacobians of interest admit
valuation-wise domination by these. -/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial Function

def extend {I K : Type} (x : I → K) (t : K) : Option I → K :=
  fun z => z.elim t x

variable {I K : Type} [Field K] [CharZero K] [DecidableEq I]

/-- Polynomial functions in the other variables. -/
def others (x : I → K) (i : I) : Subalgebra ℚ K :=
  Algebra.adjoin ℚ (x '' {k | k ≠ i})

/-- Transformation of a tuple tracking output tuple, ordinary determinant
factor and complexity level. At level one we restrict homotheties to reflections,
coordinate changes to one or two variables. -/
inductive Move (x : I → K) : (I → K) → K → ℕ → Prop
 | reflect (i : I) (a : ℚ) : Move x (update x i ((2 : K) * a - x i)) (-1) 1
 | invert (i : I) : Move x (update x i (x i)⁻¹) (-1 / x i ^ 2) 1
 | pair (i j : I) (h : i ≠ j) :
    Move x (update (update x i (x i)⁻¹) j (x j / x i)) (-1 / x i ^ 3) 1
 | monic (i : I) (p : K[X]) (hm : p.Monic) (hd : 2 ≤ p.natDegree)
      (hc : ∀ n, p.coeff n ∈ others x i) :
    Move x (update x i (p.eval (x i))) ((derivative p).eval (x i)) p.natDegree

variable [Fintype I]

/-- Our separated expressions use just translations. -/
def Separated (x : I → K) (j : K) : Prop :=
  ∃ c : I → ℚ, j = ∏ i, (x i - c i)⁻¹

/-- A generated expression of specified costs. Each occurrence of a transformation
contributes its level to the multiset. -/
inductive Generated : (I → K) → K → Multiset ℕ → Prop
 | sep {x : I → K} {j : K} (h : Separated x j) : Generated x j 0
 | step {x y : I → K} {d j : K} {n : ℕ} {l : Multiset ℕ}
     (move : Move x y d n) (tail : Generated y j l) : Generated x (d * j) (n ::ₘ l)

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_AdjoinCoordinate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Appending a coordinate. -/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Function (update)

variable {I K : Type}

@[simp] lemma extend_some (x : I → K) (t : K) (i : I) :
    extend x t (some i) = x i :=
  rfl

@[simp] lemma extend_none (x : I → K) (t : K) :
    extend x t none = t :=
  rfl

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_BelyiChangeOfVariables
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separated expressions: change of variables by Belyi polynomial

Compare the proof of the separated case in Main (l.3189ff).
Given finitely many translated charts of a generic tuple, take a
Belyi map per-variable (we even use the same polynomial `R`),
sending all the translation marks into `{0,1}`. Get a new tuple
`z` for use with the joint-radical bound. Pull back the entire
`{0,1}` fiber (polynomial `E`), and set `e = ∏ i, E(x i)`.
As a function of `x`, this is akin to the section cutting out
the marked divisor after enlarging the marks.

Record how the pullback factor interacts with valuations: `j * e`
is controlled by the local height of `z`; where all the `x` are
integral, `e` earns a gain if the joint radical incurs a cost.
These comparisons replace some of Main's height counting
and are statements over value groups rather than ℝ.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Separated

open Polynomial

variable {K I : Type} [Field K] [CharZero K] [Fintype I]

/-- A change of variables certified by its valuative properties. -/
structure Linkage (x : I → K) (J : Finset K) (z : I → K) (e : K) : Prop where
  nonzero : e ≠ 0
  coeff : ∀ j ∈ J, j ≠ 0
  independent : AlgebraicIndependent ℚ z
  chart (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O) :
    ∃ T : Finset I, ∀ j ∈ J, O.valuation (j * e) ≤ O.valuation (∏ i ∈ T, z i)
  outside (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
      (hx : ∀ i, O.valuation (x i) ≤ 1) :
    O.valuation e < 1 ∨
      O.valuation e ≤ 1 ∧ ∀ i, O.valuation (z i) = 1 ∧ O.valuation (1 - z i) = 1

end OAI.NumberTheory.Vojta.Unbounded.Switch.Separated
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_BoundedHeightField
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Interface for interpolation arguments.

We derive a version of (JT), Main l.3167, for **generic sequences**, allowing a variable
rate to address the requirement that the final locus be uniform in all cost exponents.
For the rate hypothesis used with this interface see `NegligibleFieldCost` (Transfer.Statement).
The main arithmetic inputs for (JT) are the joint radical bound and geometry-of-numbers
covering estimate.
-/

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

/-- Setting for (JT). Heights in the sequence of number fields should be
O(`H`) to give elements of our working field `K`. -/
structure Stage where
  ι : Type
  F : ι → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  u : Ultrafilter ι
  H : ι → ℝ
  tends : Tendsto H u atTop

attribute [instance] Stage.field Stage.numberField

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_Compactness
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Varying-place compactness

A spot over a Stage is an ultrafilter of places and associated coarse
valuation on the working field. A valuation comparison means the same
comparison (on representatives) at that ultrafilter of places, up to some
constant factor depending only on the underlying rational place and equal
to one except at finitely many of these. In particular at an escaping spot
(base places go to infinity) it means the exact comparison.

Thus one can transfer a local comparison proved with valuation theory back
to comparisons within the number fields themselves. `Spot.compact` allows
passing from finite data for each spot to joint finite data at all places;
e.g. to obtain a single finite list of charts and a single set of adèlic
error bounds.
-/

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

section

/-- A finitely supported error term, on the places of the rationals. -/
abbrev Error := Option Nat.Primes →₀ ℝ

end

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_CoordinateChanges
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating transformations

Main (lines 3262ff), with some generator restriction as in `Generated`.
Realizing shears and other transformations by sequences of moves of bounded level,
tracking the determinant factors needed for generated chart expressions.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Function Polynomial

variable {I K : Type} [Field K] [CharZero K] [DecidableEq I]
variable {x y z : I → K} {i j : I} {d : K} {m n : ℕ}

/-- A chain of moves of level at most `n`, with cumulative determinant factor. -/
inductive Link (n : ℕ) : (I → K) → (I → K) → K → Prop
  | refl (x : I → K) : Link n x x 1
  | move {m : ℕ} {x y : I → K} {d : K} (h : Move x y d m) (le : m ≤ n) : Link n x y d
  | trans {x y z : I → K} {d e : K} :
      Link n x y d → Link n y z e → Link n x z (d * e)

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_DominationCriterion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Valuative domination lemma (statement)

Cf. Main lines 3763–3848 on dominating rational charts by generated ones.
Here we need a statement one valuation at a time, also with a strictness
clause. Our proof will eliminate one variable at a time as in Main (including
the general rational linear change of variables), but using the dlog isometry
instead of splitting the monic polynomials and using partial fractions.

Informal reading: work in a field `K` of characteristic zero with a tuple
`x` algebraically independent over ℚ and a volume functional `ℓ` on
differentials, normalized so `dx` has volume one. Given a valuation
(trivial on ℚ) and a finite set `S` of tests in ℚ(`x`), there is a generated
expression `j` dominating all logarithmic Jacobians (`ℓ` applied to the
tuple of logarithmic differentials) of tuples `f` of elements of `S`.
The comparison is by the multiplicative valuation. And it is strict if
every entry of `f` is a unit but some nonzero test is not.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open KaehlerDifferential OAI.NumberTheory.Vojta.Geometry

def ValuativeDominationCriterion : Prop :=
  ∀ {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    (O : ValuationSubring K) (_ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (ℓ : Ω[K⁄ℚ] [⋀^I]→ₗ[K] K) (_ : ℓ (D ℚ K ∘ x) = 1)
    (S : Finset K) (_ : ∀ t ∈ S, t ∈ IntermediateField.adjoin ℚ (Set.range x)),
    ∃ (j : K) (l : Multiset ℕ), Generated x j l ∧
      ∀ f : I → K, (∀ i, f i ∈ S) →
        O.valuation (ℓ (dlog ℚ ∘ f)) ≤ O.valuation j ∧
        ((∀ i, O.valuation (f i) = 1) → (∃ t ∈ S, t ≠ 0 ∧ O.valuation t ≠ 1) →
          O.valuation (ℓ (dlog ℚ ∘ f)) < O.valuation j)

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_ProjectiveLineSpecialization
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Specialization at a point of the projective line

For switching logarithmic Jacobians (Main §"Interpolating logarithmic Jacobians"),
we work over an ultraproduct-type field and present rational functions by their
values (up to even cocountable equivalence). To specify behavior at a switch state
or at infinity, we only need a presentation by a quotient in a local parameter;
having the actual polynomials to hand will also be useful to estimate precisions.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial Filter

variable {K : Type*} [Field K]

/-- Two switch states 0 and 1. -/
def state : Bool → K
  | false => 0
  | true => 1

@[simp] theorem state_false : state false = (0 : K) := rfl

@[simp] theorem state_true : state true = (1 : K) := rfl

/-- Local parameter. `none` means infinity. -/
def coord : Option K → K → K
  | some z, t => t - z
  | none, t => t⁻¹

/-- Cocountably agree with a rational function regular at `z` with value `y`.
Mainly useful when the field is uncountable. -/
def Specializes (z : Option K) (f : K → K) (y : K) : Prop :=
  ∃ p q : K[X], p.eval 0 = y ∧ q.eval 0 = 1 ∧
    ∀ᶠ t in cocountable, f t * q.eval (coord z t) = p.eval (coord z t)

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_Interpolation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The interpolation-family condition for a single move, to be used
for switching as in Main lines 3370–3483.

For each of the two choices `a`, we ask for a tuple and a scalar depending
on `t`. They stand for $y=g_t(x)$ and $\Delta$. They have the prescribed
specializations at 0, 1 and infinity. At "new places", an extra generated
chart needs to overpay the pulling-back cost. For this condition we may work
purely valuatively; it suffices to produce a chart with a valuation-strict
inequality for one valuation at a time (see analytic transfer).
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Filter

variable {I K : Type} [Field K] [CharZero K]

/-- Condition covering new places. `y` is the full target tuple (including the
parameter). A valuation merits attention when some entry acquires a pole,
or $\Delta$ is not a unit. `t` is assumed integral along with `x`. -/
def Pays (x : I → K) (t : K) (y : Option I → K) (Δ : K) (helpers : Set K) : Prop :=
  ∀ O : ValuationSubring K, (∀ q, algebraMap ℚ K q ∈ O) →
  (∀ i, x i ∈ O) → t ∈ O →
  (O.valuation Δ ≠ 1 ∨ ∃ i, y i ∉ O) →
  ∃ j ∈ helpers, 1 < O.valuation (Δ * j)

/-- Requested specializations. -/
def Endpoints (a : Bool) (f : K → K) (x y : K) : Prop :=
  Specializes (some 0) f x ∧ Specializes (some 1) f y ∧
    Specializes none f (if a then y else x)

variable [DecidableEq I] [Fintype I]

/-- All expressions generated strictly below the current level. -/
def helpers (n : ℕ) (y : I → K) : Set K :=
  {j | ∃ l, Generated y j l ∧ ∀ m ∈ l, m < n}

/-- Interpolating families for a move of level `n`, from tuple `x` to tuple
`z` with factor `d`. Generic here means cocountable. When checking payment
we allow the target tuple including the parameter to be assumed algebraically
independent; this is possible thanks to the specialization at zero. -/
def Interpolation (x z : I → K) (d : K) (n : ℕ) : Prop :=
  ∀ a : Bool, ∃ (y : K → I → K) (Δ : K → K),
    (∀ i, Endpoints a (fun t => y t i) (x i) (z i)) ∧
    Endpoints a Δ 1 d ∧
    ∀ᶠ t in cocountable, AlgebraicIndependent ℚ (extend x t) →
      AlgebraicIndependent ℚ (extend (y t) t) → Δ t ≠ 0 →
      Pays x t (extend (y t) t) (Δ t) (helpers n (extend (y t) t))

end OAI.NumberTheory.Vojta.Unbounded.Switch
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_ElementaryInterpolation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation for level one

Main lines 3484ff. We use reflections and changes of affine chart
(in one or two variables), and interpolate them together by
one formula with a distinguished principal coordinate.

* We choose split interpolation multipliers `mult` so that we
  need only linear shifts as auxiliaries, even in the parameter slot.
* At a new place we seek shifts $c_k$ of the new coordinates such that
  each $|y_k-c_k|$ is at most the size of the corresponding
  factor of $\Delta$, with some strict inequality. For the
  main coordinate use fixed-point shifts as in Main
  (we use such a shift also when only the spatial denominator degenerates).
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

namespace ElementaryInterpolation

noncomputable section

open Function Filter

variable {I K : Type} [Field K] [CharZero K]

/-! ## Split multipliers -/

def ratio (a b : ℚ) (t : K) : K :=
  (t - a) / (t - b)

def mult : Bool → K → K
  | false, t => ratio (-2) 2 t * ratio (1 / 2) (-1 / 2) t
  | true, t => -(ratio 3 (-1) t * ratio (1 / 2) (3 / 2) t)

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-! ## Local fixed point choice

In the principal coordinate $u$ we interpolate by
$$Y=e+B(u - e)/L,\qquad L=1+r(1-B)(u - e)$$
with $B$ a value of the multiplier function. For nonzero multiplier there is also a fixed point
$e-r^{-1}$ if $r\ne0$. Compare the shifted $Y$ to the
determinant factor $B/L ^ 2$.
-/

/-! ## Interpolation formulas

`s` indicates the side variables (empty for inversion or reflection;
one variable in the pair change).
-/

def den (e r : ℚ) (u B : K) : K := 1 + r * (1 - B) * (u - e)

def det (s : Finset I) (B L : K) : K :=
  B / L ^ 2 * (L⁻¹) ^ s.card

variable [DecidableEq I]

def scale (s : Finset I) (L : K) (k : I) : K :=
  if k ∈ s then L⁻¹ else 1

def point (x : I → K) (i : I) (s : Finset I) (e : ℚ) (B L : K) (k : I) : K :=
  if k = i then e + B * (x i - e) / L else scale s L k * x k

def fac (i : I) (s : Finset I) (B L : K) (k : I) : K :=
  (if k = i then B / L ^ 2 else 1) * scale s L k

end
end ElementaryInterpolation

end OAI.NumberTheory.Vojta.Unbounded.Switch
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_MonicReduction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction to monic polynomials

Given integral log differentials supported on certain variables,
we shear and generate them integrally using dlogs of polynomials
monic in the distinguished variable.

The integral reduction to the subfield in fewer variables uses
`OAI.NumberTheory.Vojta.Geometry.dlogIsometry` from the bounded-degree library. The shear
follows Main lines 3790–3797; we reuse
`LinearNormalization` (which notes ports under
Apache License 2.0; see its header). In particular our restriction
and scaling along a line are adapted from the proofs of
`base_shear` and `isIntegral_of_line_root` there.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination

open OAI.NumberTheory.Vojta.Geometry

variable {I K : Type} [Field K] [CharZero K]

open Polynomial

variable [DecidableEq I]

/-- Simultaneously shear entries in `s` along entry `i` (used with `i ∉ s`). -/
@[expose] def shear (x : I → K) (i : I) (s : Finset I) (c : I → ℚ) : I → K :=
  fun j => if j ∈ s then x j - algebraMap ℚ K (c j) * x i else x j

end OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_VerticalPivot
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pivoting vertically

Pick a monic polynomial to give the strongest vertical dlog among a
given finite family. Clear all vertical parts with this pivot. Since the
family is integral and we subtract integral multiples, the resulting
horizontal forms are still integral, ready for induction on the base
variables (using the dlog isometry).
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination

open OAI.NumberTheory.Vojta.Geometry Polynomial KaehlerDifferential

variable {K : Type} [Field K] [CharZero K]

def vert (t : K) (p : K[X]) : K :=
  (p.eval t)⁻¹ * (derivative p).eval t

end OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_IntegralForms
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Capturing integral forms by generated charts

Over a field valued trivially on ℚ, a finite list of integral log forms
supported on the given independent variables can all be captured in the
dlog lattice of one chart with generated logarithmic Jacobian.

We induct on the set of variables needed. Make the tests monic in one
variable (by `MonicReduction`), replace that variable by a polynomial in it
(by `VerticalPivot`), then recurse horizontally. Both the shear used in the
reduction and the pivot substitution are generated by the results
in `CoordinateChanges`.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination

open OAI.NumberTheory.Vojta.Geometry
open Polynomial KaehlerDifferential Function

variable {I K : Type} [Field K] [CharZero K] [DecidableEq I]
variable {x y z : I → K}

-- In our applications of generation we also directly know that the
-- determinant factor tracked by Link scales all volume evaluations.
def Routed (x y : I → K) : Prop :=
  ∃ n d, Link n x y d ∧ ∀ ℓ : Ω[K⁄ℚ] [⋀^I]→ₗ[K] K,
    ℓ (D ℚ K ∘ y) = d * ℓ (D ℚ K ∘ x)

end OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_MonicInterpolation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial
open Function (update)

variable {I K : Type} [Field K]

namespace MonicStep

def mix (r x y : K) := x + r * (y - x)

end MonicStep

open MonicStep

end OAI.NumberTheory.Vojta.Unbounded.Switch
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Switch_SpecializationOfExpressions
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial Function

variable {I K : Type} [Field K] {z : Option K}

def Fiber (z : Option K) (y : K → I → K) (x : I → K) : Prop :=
  ∀ i, Specializes z (fun t => y t i) (x i)

end OAI.NumberTheory.Vojta.Unbounded.Switch
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Transfer_ConjugateUltraproduct
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois action on ultraproducts

For an indexed family N of Galois number fields over base fields B, of bounded relative degree,
there's a finite group acting on the ultraproduct such that:

* every element acts by a sequence of conjugations;
* invariants come from the ultraproduct of base fields;
* likewise for intermediate invariants (fixed field of those g
  acting trivially on a given ultraproduct of intermediate fields).

We take the group to be the image of the product of the Galois
groups. For the fixed-field property, at each stage the elements
invariant under all automorphisms fixing a particular intermediate
field are just that subfield. The transferred property uses that to
detect this at a particular point just *one* such automorphism
suffices (`test_fixing`).

Also record the bound on the degree of a normal closure
that we will use to obtain N in the first place.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Transfer

open Filter Module OAI.NumberTheory.Vojta.Geometry

section Closure

open IntermediateField

variable (B F : Type) [Field B] [NumberField B] [Field F] [NumberField F] [Algebra B F]

structure Closure where
  N : Type
  [field : Field N]
  [nf : NumberField N]
  [alg : Algebra B N]
  [galois : IsGalois B N]
  emb : F →ₐ[B] N
  bound : finrank B N ≤ finrank B F ^ finrank B F

attribute [instance] Closure.field Closure.nf Closure.alg Closure.galois

end Closure

variable {ι : Type} (u : Ultrafilter ι) (B N : ι → Type)
  [∀ i, Field (B i)] [∀ i, NumberField (B i)]
  [∀ i, Field (N i)] [∀ i, NumberField (N i)] [∀ i, Algebra (B i) (N i)]
local notation "U" => Ultrafield u N

structure Symmetry where
  G : Type
  [group : Group G]
  [fin : Fintype G]
  [act : MulSemiringAction G U]
  rep : G → ∀ i, N i →ₐ[B i] N i
  smul_mk (g : G) (x) : g • (Ultrafield.mk x : U) = Ultrafield.mk (fun i => rep g i (x i))
  inv {F : ι → Type} [∀ i, Field (F i)] [∀ i, Algebra (B i) (F i)]
    (e : ∀ i, F i →ₐ[B i] N i)
    (x : U) :
    (∀ g : G, (∀ a : Ultrafield u F, g • Ultrafield.map (fun i => (e i).toRingHom) a =
        Ultrafield.map (fun i => (e i).toRingHom) a) → g • x = x) →
    x ∈ Set.range (Ultrafield.map (fun i => (e i).toRingHom))

attribute [instance] Symmetry.group Symmetry.fin Symmetry.act

noncomputable section

abbrev galPi := ∀ i, N i ≃ₐ[B i] N i
local notation "P" => galPi B N

def restrict : P →* ArithmeticJacobian.galPi N where
  toFun f i := (f i).restrictScalars ℚ
  map_one' := rfl
  map_mul' _ _ := rfl

def hom : P →* (U ≃+* U) :=
  (ArithmeticJacobian.hom u N).comp (restrict B N)

end

end OAI.NumberTheory.Vojta.Unbounded.Transfer
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_Truncated_HeightInequality
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open OAI.NumberTheory.Vojta AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Unbounded

/-- Truncated height inequality over a varying base. -/
def RelativeTruncatedHeightInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (L : X.Modules) (_ : IsLine L) (_ : Big π L)
    (M : CountingModel π) (b : ℕ) (_ : 1 ≤ b) (η : ℝ) (_ : 0 < η),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (hKD hL : AlgPt π → ℝ), Weil (logCanonicalBundle π D) hKD → Weil L hL →
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
            [Algebra F E] [Algebra K E]
            (P : Pt π E) (σ : E →ₐ[K] AlgebraicClosure K)
            (x : AlgPt π) (_ : x.val = spMap σ.toRingHom ≫ P.val),
            supp P.val ∉ Z → Module.finrank F (pointField F P.val) ≤ b →
            hKD x ≤ count M D.support P + charge F E + η * hL x + C * cost u F

end OAI.NumberTheory.Vojta.Unbounded
end
end
end


