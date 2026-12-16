-- Prove2me | Definitions.hex_06.hex_8a.Def_OAIQ843VT015
-- name    : OAIQ843VT015
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-15T23:59:39.905733+00:00
-- url     : https://prove2.me/theorems/068a4024-11e9-5a77-9956-a61041fac9a7
-- title:
--   Definitions bundle OAIQ843VT015 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.truncated_height_inequality`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1173 declarations of OpenAI's Lean: 309 definitions, 29 inductive types or structures, 84 instances and 751 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.AbSh.Arrow.d1`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.hom`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.liftQ`, `OAI.NumberTheory.Transcendence.AbSh.Arrow.mapQuot`, `OAI.NumberTheory.Transcendence.AbSh.D2`, `OAI.NumberTheory.Transcendence.AbSh.Hom.liftQ`, `OAI.NumberTheory.Transcendence.AbSh.Hom.liftSub`, `OAI.NumberTheory.Transcendence.AbSh.Hom.mapQuot`, `OAI.NumberTheory.Transcendence.AbSh.Hom.restrict`, `OAI.NumberTheory.Transcendence.AbSh.mkQ`, `OAI.NumberTheory.Transcendence.AbSh.quot`, `OAI.NumberTheory.Transcendence.AbSh.quotSheets`, `OAI.NumberTheory.Transcendence.AbSh.δ0`, `OAI.NumberTheory.Transcendence.AbSh.δ1`, `OAI.NumberTheory.Transcendence.Cell`, `OAI.NumberTheory.Transcendence.Cell.BotDegree`, `OAI.NumberTheory.Transcendence.Cell.Cochain`, `OAI.NumberTheory.Transcendence.Cell.Cochain.horiz`, `OAI.NumberTheory.Transcendence.Cell.Cochain.mat`, `OAI.NumberTheory.Transcendence.Cell.Cochain.pull`, `OAI.NumberTheory.Transcendence.Cell.Cochain.vert`, `OAI.NumberTheory.Transcendence.Cell.Cut`, `OAI.NumberTheory.Transcendence.Cell.Cut.Hi`, `OAI.NumberTheory.Transcendence.Cell.Cut.Lo`, `OAI.NumberTheory.Transcendence.Cell.Cut.attach`, `OAI.NumberTheory.Transcendence.Cell.Cut.equiv`, `OAI.NumberTheory.Transcendence.Cell.Cut.high`, `OAI.NumberTheory.Transcendence.Cell.Cut.incl`, `OAI.NumberTheory.Transcendence.Cell.Cut.low`, `OAI.NumberTheory.Transcendence.Cell.Cut.proj`, `OAI.NumberTheory.Transcendence.Cell.Hom`, `OAI.NumberTheory.Transcendence.Cell.Hom.Row`, `OAI.NumberTheory.Transcendence.Cell.Hom.Spot`, `OAI.NumberTheory.Transcendence.Cell.TopDegree`, `OAI.NumberTheory.Transcendence.Cell.atom`, `OAI.NumberTheory.Transcendence.Cell.botIncl`, `OAI.NumberTheory.Transcendence.Cell.coh`, `OAI.NumberTheory.Transcendence.Cell.cohAlong`, `OAI.NumberTheory.Transcendence.Cell.cohFunctor`, `OAI.NumberTheory.Transcendence.Cell.cohMapIso` and 298 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Deep_Lisse_Near`, `Transcendence_Geo_Cx_Actions`, `Transcendence_Geo_Cx_Cart`, `Transcendence_Geo_Cx_Cone`, `Transcendence_Geo_Cx_ConeF`, `Transcendence_Geo_Cx_Fiber`, `Transcendence_Geo_Cx_HomScalar`, `Transcendence_Geo_Cx_Ops`, `Transcendence_Geo_Cx_SemiBase`, `Transcendence_Geo_Cx_Shift`, `Transcendence_Geo_Cx_Subcomplex`, `Transcendence_Geo_Cx_Sum`, `Transcendence_Geo_Cx_Tower`, `Transcendence_Geo_Cx_Trunc`, `Transcendence_Geo_Limit_Approximation`, `Transcendence_Geo_Limit_Local`, `Transcendence_Geo_Limit_SNC`, `Transcendence_Geo_Limit_Spectral`, `Transcendence_Geo_ModSh_BC`, `Transcendence_Geo_ModSh_IsPush`, `Transcendence_Geo_ModSh_IsPushTop`, `Transcendence_Geo_ModSh_Multi`, `Transcendence_Geo_ModSh_Pull`, `Transcendence_Geo_ModSh_Push`, `Transcendence_Geo_Proj_LineBC`, `Transcendence_Geo_Proj_LineScheme`, `Transcendence_Geo_QC_HFinite`, `Transcendence_Geo_QC_Scalar`, `Transcendence_Geo_QC_SectionsBC`, `Transcendence_Geo_Resolution_Family`, `Transcendence_Geo_Resolution_Geom`, `Transcendence_Geo_Resolution_Journey`, `Transcendence_Geo_Resolution_Run`, `Transcendence_Geo_Resolution_Scene`, `Transcendence_Geo_Spectral_Tower`, `Transcendence_Geo_Topos_AbArrow`, `Transcendence_Geo_Topos_AbQuot`, `Transcendence_Geo_Topos_CxSh`, `Transcendence_Geo_Topos_Linear`, `Transcendence_Geo_Topos_Push`, `Transcendence_Geo_Topos_PushCx`, `Transcendence_Geo_Topos_SiteTower`, `Transcendence_Geo_Topos_SliceBasic`, `Transcendence_Geo_Topos_Step`, `Transcendence_MixedTate_Cell_Basic`, `Transcendence_MixedTate_Cell_CohNat`, `Transcendence_MixedTate_Cell_CohOps`, `Transcendence_MixedTate_Cell_Full`, `Transcendence_MixedTate_Cell_Map`, `Transcendence_MixedTate_Cell_Ops`, `Transcendence_MixedTate_Cell_Peel`, `Transcendence_MumfordTate_Refine_CubeBase`, `Transcendence_MumfordTate_Refine_CubeCell`, `Transcendence_PeriodRelations_TotalSpace`, `Transcendence_PeriodRelations_TotalSpace_Existence`, `Transcendence_Tensor_Diagonal_DSLGrid`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_PhaseBOutput`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Flat_Upgrade`, `Vojta_Geometry_AlgebraicPoint_FieldOfDefinition`, `Vojta_Geometry_AlgebraicPoint_TruncatedInequality`, `Vojta_Geometry_ArithmeticJacobian_ConjugateSequences`, `Vojta_Geometry_ArithmeticJacobian_FunctionField`, `Vojta_Geometry_ArithmeticJacobian_GlobalCost`, `Vojta_Geometry_ArithmeticJacobian_LocalCost`, `Vojta_Geometry_Birational_Hartogs`, `Vojta_Geometry_Boundary_AuxiliaryCoordinates`, `Vojta_Geometry_Boundary_ChartBounds`, `Vojta_Geometry_Boundary_TruncatedCosts`, `Vojta_Geometry_Counting_ContactIndicator`, `Vojta_Geometry_Counting_Model`, `Vojta_Geometry_Counting_Truncation`, `Vojta_Geometry_Height_Archimedean`, `Vojta_Geometry_Height_Center`, `Vojta_Geometry_Height_Formula`, `Vojta_Geometry_Height_HeightAndCounting`, `Vojta_Geometry_Height_Metric`, `Vojta_Geometry_Height_Model`, `Vojta_Geometry_LineBundle_Volume`, `Vojta_Geometry_Logarithmic_Boundary`, `Vojta_Geometry_Numerical_PseudoeffectiveCone`, `Vojta_Geometry_Slope_QuotientSeminorm`.
--
--   **Imports.** It imports the bundles `OAIQ843VT010`, `OAIQ843VT011`, `OAIQ843VT012` and `OAIQ843VT013` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ843VT017` and `OAIQ843VT018`; the statements `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_charge_emits`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.charge_emits_s843`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_fast` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.fast_s843`; the proofs of `OAI_NumberTheory_Transcendence_Tensor_Diagonal_CompressionImpliesPhaseA_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep_s843`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_assemblyStep`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep_s843`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_charge_emits`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.charge_emits_s843`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.fast_s843`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_obtain_stage`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.obtain_stage_s843`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_assemblyStep` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep_s843`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.GroupRingAction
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
import Mathlib.AlgebraicGeometry.Properties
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
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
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
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.WithBotTop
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
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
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
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.UniqueFactorization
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
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_ec.hex_79.Def_OAIQ843VT010
import Definitions.hex_b2.hex_ab.Def_OAIQ843VT011
import Definitions.hex_ee.hex_55.Def_OAIQ843VT012
import Definitions.hex_a2.hex_4b.Def_OAIQ843VT013

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Lisse_Near
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite refinements and products

Refinement lemmas for concrete sites, including working "near" a chart point.
Finite products of sheaves in the concrete model.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace Sheets

variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}

variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*}

instance instAdditiveForallPi {d : ∀ i, Sheets (D i)} [∀ i p, AddCommGroup (D i p)] [∀ i, (d i).Additive] :
    (pi d).Additive where
  zero _ i := (d i).good_zero _
  add _ _ _ h g i := (h i).add (g i)
  neg _ _ h i := (h i).neg

end Sheets

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Actions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar actions on Cx and natural transformations

* `X.Scalar R`, `Cx.ScalarF R P` give module structures on complexes,
  respectively diagrams of complexes. They supply the instance on
  terms and cohomology. When constructing instances take care about
  definitional compatibility with the canonical ℤ-module when R=ℤ.
  The canonical instance `X.scalarInt` can be activated locally;
  `moduleH` is defeq-compatible for this instance. Avoid *assuming*
  an abstract `[X.Scalar ℤ]` (would create a diamond).
* `f.Linear R`, `f.Semilinear σ` each unfold to ∀ i r x, ... .
  Use `rw [h]` or `simp [h.map_smul, h.H_smul]`. Use `f.HLinear h i`
  for the induced linear map.
* `NatX P Q` for mixed-universe natural transformations.

-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {i j : ℤ} {R S T : Type*} [Ring R] [Ring S] [Ring T]

variable {C D : Type*} [Category* C] [Category* D]

variable {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}} {V : C ⥤ Cx.{w}}

namespace NatX

instance instAddCommGroup : AddCommGroup (NatX P Q) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

end NatX

attribute [local instance] scalarInt

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Shift
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree change and shift

`(X.shift n).E i` is definitionally `X.E (i+n)`. However, use `shift.val`,
`shift.mk` rather than quietly exploiting the definitional equality:
that way rewriting and the simplifier know which complex each term belongs to.
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {i j k l : ℤ}
  {R S : Type*} [Ring R] [Ring S]

/-! ## Degree transports -/

/-! ## Shift -/

variable {n : ℤ}

namespace shift

instance instSubsingletonCarrierEOfHAddInt [Subsingleton (X.E (i+n))] : Subsingleton ((X.shift n).E i) :=
  inferInstanceAs (Subsingleton (X.E (i+n)))

end shift

/-! ## Shift of pairings -/

/-! ## Isomorphisms -/

namespace Hom

def toIso {Y : Cx.{u}} (f : X ⟶ₖ Y) (h : ∀ i, Function.Bijective (f.f i)) : X ≅ Y where
  hom := f
  inv := f.inverse h
  hom_inv_id := ext fun _ => inverse_f_apply f h
  inv_hom_id := ext fun _ => f_inverse_apply f h

end Hom

/-! ## Canonical isos of shifts -/

open shift

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Ops
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.shift.instSubsingletonCarrierEOfHAddInt _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HEquiv_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_inverse_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.inverse_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindexH_H _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindex_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_shiftLeft _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.bdry_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cycle_reindex _root_.OAI.NumberTheory.Transcendence.Cx.d_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_inv _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_inv _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_cl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_smul _root_.OAI.NumberTheory.Transcendence.Cx.reindex_d _root_.OAI.NumberTheory.Transcendence.Cx.reindex_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindex_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindex_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindex_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_symm_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.bdry_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.reindexH_HEquiv _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.val_reindex _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic constructions: products, single

* `X.prod Y`: use `prod.fst`, `prod.snd`, `prod.mk`, not `.1` or raw
  pairs. Thus `ext` + `simp` works on the projections.
  `prod.π₁` and `prod.π₂` are the corresponding cochain maps.
* `pi X`: likewise `pi.eval`, `pi.mk`.
* `single n A`: `A` concentrated in degree `n`. Use `single.val`
  (coordinate, defined any degree), `single.mk n` (in degree n).
  `single.lift` for mapping into, `single.desc` for mapping out.

Cohomology computed by `HEquiv` in each namespace (`prod`, `pi`,
`single`).
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {R S : Type*} [Ring R] [Ring S] {i j k : ℤ}

/-! ## Binary product -/

namespace prod

lemma bdry_iff (x : (X.prod Y).E i) :
    (X.prod Y).Bdry x ↔ X.Bdry (fst x) ∧ Y.Bdry (snd x) :=
  ⟨fun h => ⟨h.map (π₁ X Y), h.map (π₂ X Y)⟩, by
    rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    exact ⟨mk y z, ext hy hz⟩⟩

def HEquiv (X : Cx) (Y : Cx) (i : ℤ) : (X.prod Y).H i ≃+ (X.H i × Y.H i) :=
  AddEquiv.ofBijective (((π₁ X Y).H i).prod ((π₂ X Y).H i)) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a
      obtain ⟨x, hx, rfl⟩ := cl_surj a
      simp [hx, Prod.ext_iff, cl_eq_zero hx, bdry_iff,
        cl_eq_zero (cycle_fst hx), cl_eq_zero (cycle_snd hx)]
    · rintro ⟨a,b⟩
      obtain ⟨x, hx, rfl⟩ := cl_surj a
      obtain ⟨y, hy, rfl⟩ := cl_surj b
      exact ⟨(X.prod Y).cl (mk x y), by simp [hx,hy]⟩)

lemma HEquiv_apply (a : (X.prod Y).H i) :
    HEquiv X Y i a = ((π₁ _ _).H i a, (π₂ _ _).H i a) := rfl

instance instSubsingletonCarrierE [Subsingleton (X.E i)] [Subsingleton (Y.E i)] :
    Subsingleton ((X.prod Y).E i) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

end prod

/-! ## Products -/

variable {ι : Type*}

namespace pi

variable {X : ι → Cx.{u}}

instance instSubsingletonCarrierE [∀ a, Subsingleton ((X a).E i)] : Subsingleton ((pi X).E i) :=
  ⟨fun _ _ => ext (fun _ => Subsingleton.elim _ _)⟩

end pi

/-! ## Single -/

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Fiber
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homotopy and fiber

* `Homotopy f g`: sd + ds = f - g.
* `fiber f`: degree i is X^i × Y^(i-1), d(x,y)=(dx,fx-dy).
* `fiber.π`, `fiber.ι`: maps in
  0 → Y[-1] → fiber → X → 0.
* `fiber.δ` has sign minus: y ↦ (0,-y). The LES
  `fiber.les`: ... H fiber → H X → H Y → H fiber ...
  is therefore compatible with the short exact sequence LES for
  an exact sequence 0 → W → X → Y → 0 via the natural quasi-iso
  `ShortExact.toFiber` from W to fiber.
* For a scalar `R`, the fiber has a scalar structure when f is linear.
  Use `letI : Fact (f.Linear R) := ⟨...⟩` to activate.
* `fiber.lift` maps to a fiber given a nullhomotopy.
  `fiber.map` between fibers from a commutative square.
  `fiber.pairingLeft`, `fiber.pairingRight` take compatible pairings
  to pairings on fibers in the target and in one slot.

Use `fiber.fst`, `fiber.snd`, `fiber.mk`. Often `ext <;> simp` works.
For some goals involving reindex try `simp [← Hom.comm]` to normalize
d after maps (thus absorbing reindex).
-/

section
noncomputable section

universe u v w u' v'
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}}
  {i j k : ℤ} {R S : Type*} [Ring R] [Ring S]

-- Further reindexing normalization.

/-! ## Homotopy -/

namespace Homotopy
variable {f g t : X ⟶ₖ Y}

lemma equation (H : Homotopy f g) (h : i+1=j) (x : X.E i) :
    Y.d (sub_add_cancel i 1) (H.s i x) + Y.reindex (by omega) (H.s j (X.d h x))
      = f.f i x - g.f i x := by
  rw [H.s_d, map_sub, reindex_reindex, reindex_refl, reindex_d, add_sub_cancel]

lemma H_eq (H : Homotopy f g) (i : ℤ) : f.H i = g.H i := by
  apply H_ext
  intro x hx
  rw [f.H_cl hx, g.H_cl hx, cl_eq_cl (hx.map f) (hx.map g), ← H.equation rfl, hx.d_zero]
  simp

end Homotopy

/-! ## Fiber of a map -/

namespace fiber

variable {f : X ⟶ₖ Y}

instance instSubsingletonCarrierEOfHSubIntOfNat [Subsingleton (X.E i)] [Subsingleton (Y.E (i-1))] :
    Subsingleton ((fiber f).E i) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-! ## Fiber maps -/

/-! ## Fiber sequence -/

end fiber

/-! ## One-sided pairings -/

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Cart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fiber sequences and homotopy cartesian squares

* `FiberSeq f g H` for a sequence X → Y → Z with nullhomotopy H
  and `fiber.lift` a quasi-isomorphism. Long exact sequence.
* `IsCart t l r b` (top, left, right, bottom): strictly commuting
  square which is homotopy cartesian (row-fibers quasi-isomorphic).
  Flipping, pasting, cubes; Mayer–Vietoris sequence.
* `fiber.triple`: long exact sequence of three fibers.
-/

section
noncomputable section

open Function
universe u v w s u' v' w' s'

namespace OAI.NumberTheory.Transcendence.Cx

variable {A : Cx.{u}} {B : Cx.{v}} {C : Cx.{w}} {D : Cx.{s}}
  {A' : Cx.{u'}} {B' : Cx.{v'}} {C' : Cx.{w'}} {D' : Cx.{s'}}
  {R : Type*} [Ring R] {i j : ℤ}

section
variable {f : A ⟶ₖ B}

lemma Hom.Qiso.acyclic_iff (h : f.Qiso) : A.Acyclic ↔ B.Acyclic :=
  forall_congr' fun i => (Equiv.ofBijective _ (h i)).subsingleton_congr

lemma qiso_iff_square {f' : A' ⟶ₖ B'} {a : A ⟶ₖ A'} {b : B ⟶ₖ B'}
    (sq : f'.comp a = b.comp f) (ha : a.Qiso) (hb : b.Qiso) :
    f.Qiso ↔ f'.Qiso := by
  constructor
  · intro h; apply ha.cancel_right; rw [sq]; exact hb.comp h
  · intro h; apply hb.cancel_left; rw [← sq]; exact h.comp ha

def Hom.Qiso.equiv (hf : f.Qiso) (i : ℤ) : A.H i ≃+ B.H i :=
  AddEquiv.ofBijective _ (hf i)

end

/-! ## Fiber sequences -/

/-- Homotopy fiber sequence. -/
structure FiberSeq (f : A ⟶ₖ B) (g : B ⟶ₖ C) (H : Homotopy (g.comp f) 0) : Prop where
  qiso : (fiber.lift f H).Qiso

/-! ## Cartesian squares -/

/-- A strictly commuting homotopy cartesian square. -/
structure IsCart (t : A ⟶ₖ B) (l : A ⟶ₖ C) (r : B ⟶ₖ D) (b : C ⟶ₖ D) : Prop where
  comm : r.comp t = b.comp l
  qiso : (fiber.map l r comm.symm).Qiso

variable {t : A ⟶ₖ B} {l : A ⟶ₖ C} {r : B ⟶ₖ D} {b : C ⟶ₖ D}

namespace fiber
variable (sq : b.comp l = r.comp t)

/-- Swap iterated fibers. -/
def swap (sq : b.comp l = r.comp t) :
    fiber (map l r sq) ⟶ₖ fiber (map t b sq.symm) where
  f _ := {
    toFun := fun x => mk (mk (fst (fst x)) (fst (snd x))) (mk (snd (fst x)) (-snd (snd x)))
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp; exact add_comm _ _ }
  comm _ _ := by
    ext <;> simp
    abel

@[simp] lemma swap_f_apply (x : (fiber (map l r sq)).E i) :
    (swap sq).f i x =
      mk (mk (fst (fst x)) (fst (snd x))) (mk (snd (fst x)) (-snd (snd x))) := rfl

@[simp] lemma swap_swap : (swap sq.symm).comp (swap sq) = Hom.id _ := by
  ext <;> simp

end fiber

/-! ## Mayer–Vietoris -/

namespace MV

def diff (r : B ⟶ₖ D) (b : C ⟶ₖ D) : B.prod C ⟶ₖ D :=
  r.comp (prod.π₁ _ _) - b.comp (prod.π₂ _ _)

@[simp] lemma diff_f (r : B ⟶ₖ D) (b : C ⟶ₖ D) (x : (B.prod C).E i) :
    (diff r b).f i x = r.f i (prod.fst x) - b.f i (prod.snd x) := rfl

lemma diff_lift : (diff r b).comp (prod.lift t l) = r.comp t - b.comp l := rfl

lemma zero (sq : r.comp t = b.comp l) : (diff r b).comp (prod.lift t l) = 0 := by
  rw [diff_lift, sq, sub_self]

open fiber

def map (sq : r.comp t = b.comp l) : A ⟶ₖ fiber (diff r b) :=
  lift _ (Homotopy.ofEq (zero sq))

@[simp] lemma map_f (sq : r.comp t = b.comp l) (x : A.E i) :
    (map sq).f i x = fiber.mk (prod.mk (t.f i x) (l.f i x)) 0 := rfl

def pivot (sq : r.comp t = b.comp l) :
    fiber (fiber.map l r sq.symm) ⟶ₖ fiber (map sq) where
  f _ := {
    toFun := fun x => fiber.mk (fst (fst x))
      (fiber.mk (prod.mk (snd (fst x)) (fst (snd x))) (-snd (snd x)))
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp; exact add_comm _ _ }
  comm _ _ := by ext <;> simp; abel

lemma bijective_pivot (sq : r.comp t = b.comp l) (i : ℤ) :
    Bijective ((pivot sq).f i) := by
  let g (x : (fiber (map sq)).E i) : (fiber (fiber.map l r sq.symm)).E i :=
    fiber.mk (fiber.mk (fst x) (prod.fst (fst (snd x))))
      (fiber.mk (prod.snd (fst (snd x))) (-snd (snd x)))
  have hl : LeftInverse g ((pivot sq).f i) := by intro; ext <;> simp [pivot, g]
  have hr : RightInverse g ((pivot sq).f i) := by intro; ext <;> simp [pivot, g]
  exact ⟨hl.injective, hr.surjective⟩

end MV

namespace IsCart
open MV

variable (m : IsCart t l r b)

lemma lift_eq (x : A.H i) :
    prod.HEquiv B C i ((prod.lift t l).H i x) = (t.H i x, l.H i x) := by
  rw [prod.HEquiv_apply, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Hom.comp_H, ← Hom.comp_H, prod.π₁_lift, prod.π₂_lift]

end IsCart

/-! ## Squares in fiber sequences -/

/-! ## The long exact sequence of a triple -/

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Cone
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mapping cone

This file is the cofiber analogue of (and closely based on)
`OAI.NumberTheory.Transcendence.Geo.Cx.Fiber`. We use coordinates
`d(y,x) = (dy+fx, -dx)`. In the cone triangle
`X → Y → cone f → X[1]` take the last map to be **minus**
projection, i.e. `-(cone.π f)`. The resulting connecting
homomorphism `cone.δ` agrees with `ShortExact.δ`.

Use `cone.fst`, `cone.snd`, `cone.mk` as for `fiber`.
`cone.ι`, `cone.π`: injection and **positive** projection.
`cone.desc` uses a nullhomotopy of a composition.
`cone.map` uses a commutative square. `cone.les` is the long
exact sequence of cohomology.
-/

section
noncomputable section

universe u v w u' v'
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}}
  {i j k : ℤ} {R S : Type*} [Ring R] [Ring S]

/-- Mapping cone. -/
@[implicit_reducible]
def cone (f : X ⟶ₖ Y) : Cx where
  E i := .of (Y.E i × X.E (i+1))
  d {i j} h := {
    toFun := fun z => (Y.d h z.1 + Y.reindex h (f.f _ z.2), -X.d (by omega) z.2)
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp <;> abel }
  d_d _ _ _ := by ext <;> simp [← Hom.comm]

namespace cone

variable {f : X ⟶ₖ Y}

def fst : (cone f).E i →+ Y.E i := AddMonoidHom.fst _ _
def snd : (cone f).E i →+ X.E (i+1) := AddMonoidHom.snd _ _

def mk (y : Y.E i) (x : X.E (i+1)) : (cone f).E i := (y,x)
@[simp] lemma fst_mk (y : Y.E i) (x : X.E (i+1)) : fst (mk (f := f) y x) = y := rfl
@[simp] lemma snd_mk (y : Y.E i) (x : X.E (i+1)) : snd (mk (f := f) y x) = x := rfl
@[simp] lemma mk_eta (z : (cone f).E i) : mk (fst z) (snd z) = z := rfl

@[ext] lemma ext {x y : (cone f).E i} (h : fst x = fst y) (k : snd x = snd y) : x = y :=
  Prod.ext h k

@[simp] lemma fst_d (h : i+1=j) (z : (cone f).E i) :
    fst ((cone f).d h z) = Y.d h (fst z) + Y.reindex h (f.f _ (snd z)) := rfl
@[simp] lemma snd_d (h : i+1=j) (z : (cone f).E i) :
    snd ((cone f).d h z) = -X.d (by omega) (snd z) := rfl

@[simp] lemma fst_reindex (h : i=j) (z : (cone f).E i) :
    fst ((cone f).reindex h z) = Y.reindex h (fst z) := by subst j; rfl
@[simp] lemma snd_reindex (h : i=j) (z : (cone f).E i) :
    snd ((cone f).reindex h z) = X.reindex (by omega) (snd z) := by subst j; rfl

section
variable [X.Scalar R] [Y.Scalar R] [hf : Fact (f.Linear R)]

instance instScalar : (cone f).Scalar R where
  inst i := inferInstanceAs (Module R (Y.E i × X.E (i+1)))
  d_smul {i j} h r z := by
    apply Prod.ext
    · change Y.d _ (r • fst z) + Y.reindex h (f.f _ (r • snd z)) = _
      rw [d_smul, hf.out, reindex_smul, ← smul_add]
      rfl
    · change -X.d _ (r • snd z) = _
      rw [d_smul, ← smul_neg]
      rfl

@[simp] lemma fst_smul (r : R) (z : (cone f).E i) : fst (r • z) = r • fst z := rfl
@[simp] lemma snd_smul (r : R) (z : (cone f).E i) : snd (r • z) = r • snd z := rfl

end

instance instSubsingletonCarrierEOfHAddIntOfNat [Subsingleton (X.E (i+1))] [Subsingleton (Y.E i)] :
    Subsingleton ((cone f).E i) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

def ι (f : X ⟶ₖ Y) : Y ⟶ₖ cone f where
  f _ := AddMonoidHom.inl _ _
  comm h y := by
    change (cone f).d h (mk y 0) = mk _ 0
    ext <;> simp

@[simp] lemma ι_f_apply (y : Y.E i) : (ι f).f i y = mk y 0 := rfl

def π (f : X ⟶ₖ Y) : cone f ⟶ₖ X.shift 1 where
  f _ := (shift.mk rfl).comp snd
  comm _ _ := by ext; simp

@[simp] lemma π_f_apply (z : (cone f).E i) : (π f).f i z = shift.mk rfl (snd z) := rfl

@[simp] lemma π_ι : (π f).comp (ι f) = 0 := rfl

def homotopy (f : X ⟶ₖ Y) : Homotopy ((ι f).comp f) 0 where
  s i := {
    toFun := fun x => mk 0 (X.reindex (by omega) x)
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp }
  s_d _ _ := by ext <;> simp

@[simp] lemma homotopy_s (x : X.E i) :
    (homotopy f).s i x = mk 0 (X.reindex (by omega) x) := rfl

/-- Universal map out of the cone. -/
def desc (a : Y ⟶ₖ Z) (H : Homotopy (a.comp f) 0) : cone f ⟶ₖ Z where
  f i := (a.f i).comp fst + (Z.reindex (by omega)).comp ((H.s (i+1)).comp snd)
  comm _ _ := by simp [H.s_d]

@[simp] lemma desc_f_apply (a : Y ⟶ₖ Z) (H : Homotopy (a.comp f) 0) (z : (cone f).E i) :
    (desc a H).f i z = a.f i (fst z) + Z.reindex (by omega) (H.s _ (snd z)) := rfl

@[simp] lemma desc_ι (a : Y ⟶ₖ Z) (H : Homotopy (a.comp f) 0) :
    (desc a H).comp (ι f) = a := by ext; simp

section
variable [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)]

@[simp] lemma linear_ι : (ι f).Linear R := by intro i r y; ext <;> simp
@[simp] lemma linear_π : (π f).Linear R := fun _ _ _ => rfl

end

/-! ## Maps of cones -/

variable {g : X' ⟶ₖ Y'}

/-- Map induced by a homotopy-commutative square. -/
def mapHomotopy (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (H : Homotopy (g.comp a) (b.comp f)) :
    cone f ⟶ₖ cone g where
  f i := {
    toFun := fun z => mk (b.f i (fst z) - Y'.reindex (by omega) (H.s _ (snd z))) (a.f _ (snd z))
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp; abel }
  comm _ _ := by ext <;> simp [H.s_d]; abel

section
variable (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (H : Homotopy (g.comp a) (b.comp f))

@[simp] lemma fst_mapHomotopy (z : (cone f).E i) :
    fst ((mapHomotopy a b H).f i z) =
      b.f i (fst z) - Y'.reindex (by omega) (H.s _ (snd z)) := rfl

@[simp] lemma snd_mapHomotopy (z : (cone f).E i) :
    snd ((mapHomotopy a b H).f i z) = a.f _ (snd z) := rfl

@[simp] lemma mapHomotopy_ι :
    (mapHomotopy a b H).comp (ι f) = (ι g).comp b := by ext <;> simp

@[simp] lemma π_mapHomotopy :
    (π g).comp (mapHomotopy a b H) = (a.shift _).comp (π f) := rfl

end

/-- Map induced by a commutative square. -/
def map (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f) :
    cone f ⟶ₖ cone g where
  f i := (b.f i).prodMap (a.f _)
  comm h z := by
    change (cone g).d h (mk (b.f _ (fst z)) (a.f _ (snd z))) =
      mk (b.f _ (fst _)) (a.f _ (snd _))
    have e := congrArg (fun t => t.f _ (snd z)) w
    simp at e
    ext <;> simp [e]

section
variable (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f)

@[simp] lemma fst_map (x : (cone f).E i) :
    fst ((map a b w).f i x) = b.f i (fst x) := rfl
@[simp] lemma snd_map (x : (cone f).E i) :
    snd ((map a b w).f i x) = a.f _ (snd x) := rfl

@[simp] lemma π_map : (π g).comp (map a b w) = (a.shift _).comp (π f) := rfl
@[simp] lemma map_ι : (map a b w).comp (ι f) = (ι g).comp b := by
  ext <;> simp

end

@[simp] lemma map_id : map (f := f) (g := f) (Hom.id _) (Hom.id _) rfl = Hom.id _ := rfl

@[simp] lemma mapHomotopy_ofEq (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f) :
    mapHomotopy a b (.ofEq w) = map a b w := by ext <;> simp

/-! ## Cone sequence -/

end cone

namespace cone
variable {f : X ⟶ₖ Y}

open shift

/-- The cone is the shifted fiber; coordinates `(y,x) ↦ (-x,y)`. -/
def iso (f : X ⟶ₖ Y) : cone f ≅ (fiber f).shift 1 where
  hom := {
    f _ := {
      toFun := fun z => shift.mk rfl (fiber.mk (-snd z) (Y.reindex (by omega) (fst z)))
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp; exact add_comm .. }
    comm _ _ := by ext <;> simp }
  inv := {
    f _ := {
      toFun := fun z => mk (Y.reindex (by omega) (fiber.snd (val z))) (-fiber.fst (val z))
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp; exact add_comm .. }
    comm _ _ := by ext <;> simp; abel }
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

@[simp] lemma iso_hom_f (z : (cone f).E i) :
    (iso f).hom.f i z =
      shift.mk rfl (fiber.mk (-snd z) (Y.reindex (by omega) (fst z))) := rfl

@[simp] lemma iso_inv_f (z : ((fiber f).shift 1).E i) :
    (iso f).inv.f i z =
      mk (Y.reindex (by omega) (fiber.snd (val z))) (-fiber.fst (val z)) := rfl

@[simp] lemma linear_iso_hom [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)] :
    (iso f).hom.Linear R := by intro i r z; ext <;> simp

lemma iso_naturality {g : X' ⟶ₖ Y'} (a : X ⟶ₖ X') (b : Y ⟶ₖ Y')
    (w : g.comp a = b.comp f) :
    (iso g).hom.comp (map a b w) =
      ((fiber.map a b w).shift 1).comp (iso f).hom := by
  ext <;> simp

end cone
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_HomScalar
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instSubsingletonCarrierEOfHSubIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.pi.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.prod.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.shift.instSubsingletonCarrierEOfHAddInt _root_.OAI.NumberTheory.Transcendence.Cx.single.instScalarOfModule _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HEquiv_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_inverse_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.inverse_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.HLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_cl _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.cycle _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.fLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_flip _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindexH_H _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindex_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_shiftLeft _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.flip_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.flip_flip _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.whisker_app _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.bdry_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.cycle_reindex _root_.OAI.NumberTheory.Transcendence.Cx.d_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_inv _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_inv _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_reindex _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_cl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_smul _root_.OAI.NumberTheory.Transcendence.Cx.reindex_d _root_.OAI.NumberTheory.Transcendence.Cx.reindex_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindex_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindex_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindex_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_symm_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.bdry_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.reindexH_HEquiv _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.single.HEquiv_smul _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.desc_f _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar actions and sums on cochain maps

Scalars on the target complex (or diagram of complexes) act on Homs.
Compatible with canonical scalars for ℤ; as in `Geo.Cx.Actions` avoid
*assuming* an abstract ℤ-action. Other nonstandard scalars may also
overlap; e.g. if activating `scalarEnd`, the `Preadditive` action of
endomorphisms agrees definitionally but one may need
`attribute [local implicit_reducible] Hom.comp`.

We provide formulas both for `X ⟶ₖ Y` and `X ⟶ Y`; likewise module
instances on both `NatX P Q` and `P ⟶ Q` from scalars on `Q`.
-/

section
noncomputable section

open CategoryTheory
universe u v w
namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {R : Type*} [Ring R] {ι : Type*}

namespace Hom

section

variable [Y.Scalar R]

instance (priority := low) module : Module R (X ⟶ₖ Y) where
  smul r f := ⟨fun i => r • f.f i, by simp⟩
  smul_add _ _ _ := ext fun _ _ => smul_add ..
  smul_zero _ := ext fun _ _ => smul_zero _
  one_smul _ := ext fun _ _ => one_smul R _
  mul_smul _ _ _ := ext fun _ _ => mul_smul ..
  add_smul _ _ _ := ext fun _ _ => add_smul ..
  zero_smul _ := ext fun _ _ => zero_smul R _

@[simp] lemma smul_f (r : R) (f : X ⟶ₖ Y) (i) :
    (r • f).f i = r • f.f i := rfl

@[simp] lemma smul_H (r : R) (f : X ⟶ₖ Y) (i) :
    (r • f).H i = r • f.H i :=
  comp_H (Y.smulMap r) f i

lemma smul_comp (r : R) (g : X ⟶ₖ Y) (f : Z ⟶ₖ X) :
    (r • g).comp f = r • g.comp f := rfl

lemma Linear.comp_smul [X.Scalar R] {g : X ⟶ₖ Y} (hg : g.Linear R) (r : R) (f : Z ⟶ₖ X) :
    g.comp (r • f) = r • g.comp f :=
  ext fun _ _ => hg.map_smul _ _

end

@[simp] lemma sum_f (s : Finset ι) (f : ι → (X ⟶ₖ Y)) (i) :
    (∑ a ∈ s, f a).f i = ∑ a ∈ s, (f a).f i :=
  map_sum (⟨⟨fun g => g.f i, rfl⟩, fun _ _ => rfl⟩ :
    (X ⟶ₖ Y) →+ (X.E i →+ Y.E i)) f s

@[simp] lemma sum_H (s : Finset ι) (f : ι → (X ⟶ₖ Y)) (i) :
    (∑ a ∈ s, f a).H i = ∑ a ∈ s, (f a).H i :=
  by simpa only [HAdd_apply] using map_sum (HAdd X Y i) f s

end Hom

section
variable {Y Z : Cx.{u}}

instance (priority := low) moduleHom [Y.Scalar R] : Module R (X ⟶ Y) := Hom.module

@[simp] lemma sum_f (s : Finset ι) (f : ι → (X ⟶ Y)) (i) :
    (∑ a ∈ s, f a).f i = ∑ a ∈ s, (f a).f i := Hom.sum_f s f i

@[simp] lemma sum_H (s : Finset ι) (f : ι → (X ⟶ Y)) (i) :
    (∑ a ∈ s, f a).H i = ∑ a ∈ s, (f a).H i := Hom.sum_H s f i

@[simp] lemma smul_f [Y.Scalar R] (r : R) (f : X ⟶ Y) (i) :
    (r • f).f i = r • f.f i := rfl

@[simp] lemma smul_H [Y.Scalar R] (r : R) (f : X ⟶ Y) (i) :
    (r • f).H i = r • f.H i := Hom.smul_H r f i

lemma comp_smul [Z.Scalar R] (f : X ⟶ Y) (r : R) (g : Y ⟶ Z) :
    f ≫ (r • g) = r • (f ≫ g) := rfl

lemma smul_comp [Y.Scalar R] [Z.Scalar R] (r : R) (f : X ⟶ Y) (g : Y ⟶ Z) (hg : g.Linear R) :
    (r • f) ≫ g = r • (f ≫ g) :=
  hg.comp_smul r f

end

/-! ### Natural transformations -/

variable {C : Type*} [Category* C] {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}}

namespace NatX

variable [ScalarF R Q]

instance (priority := low) module : Module R (NatX P Q) where
  smul r α := {
    app i := r • α.app i
    naturality f := by rw [(linear_map Q f).comp_smul, α.naturality, Hom.smul_comp] }
  smul_add _ _ _ := ext fun _ => smul_add ..
  smul_zero _ := ext fun _ => smul_zero _
  one_smul _ := ext fun _ => one_smul R _
  mul_smul _ _ _ := ext fun _ => mul_smul ..
  add_smul _ _ _ := ext fun _ => add_smul ..
  zero_smul _ := ext fun _ => zero_smul R _

@[simp] lemma smul_app (r : R) (α : NatX P Q) (i : C) :
    (r • α).app i = r • α.app i := rfl

end NatX

variable {Q T : C ⥤ Cx.{u}}

instance (priority := low) moduleNat [ScalarF R Q] : Module R (P ⟶ Q) where
  smul r α := {
    app i := r • α.app i
    naturality _ _ f := by rw [comp_smul, α.naturality, smul_comp _ _ _ (linear_map Q f)] }
  smul_add _ _ _ := NatTrans.ext (funext fun _ => smul_add ..)
  smul_zero _ := NatTrans.ext (funext fun _ => smul_zero _)
  one_smul _ := NatTrans.ext (funext fun _ => one_smul R _)
  mul_smul _ _ _ := NatTrans.ext (funext fun _ => mul_smul ..)
  add_smul _ _ _ := NatTrans.ext (funext fun _ => add_smul ..)
  zero_smul _ := NatTrans.ext (funext fun _ => zero_smul R _)

@[simp] lemma smul_app [ScalarF R Q] (r : R) (α : P ⟶ Q) (i : C) :
    (r • α).app i = r • α.app i := rfl

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_ConeF
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pointwise cones, fibers, shifts

For diagrams `P : C ⥤ Cx`, working with natural transformations in
a fixed universe.

Linear actions: `LinearF f R` pointwise; `letI : Fact (LinearF f R) := ...`
for `coneF` or `fiberF`. Locally enabling `factLinearRat` and
`factLinearFRat` can be convenient for rational actions.
-/

section
noncomputable section

open CategoryTheory
universe u

namespace OAI.NumberTheory.Transcendence.Cx

variable {C : Type*} [Category* C]
  {P Q T : C ⥤ Cx.{u}} {a b : C} {i : ℤ} {R : Type*} [Ring R]

lemma naturality_apply (f : P ⟶ Q) (u : a ⟶ b) (x : (P.obj a).E i) :
    (f.app b).f i ((P.map u).f i x) = (Q.map u).f i ((f.app a).f i x) :=
  congrArg (fun g => g.f i x) (f.naturality u)

/-- A homotopy natural in the diagram index. -/
@[ext]
structure HomotopyF (f g : P ⟶ Q) where
  app (a : C) : Homotopy (f.app a) (g.app a)
  naturality {a b : C} (u : a ⟶ b) {i : ℤ} (x : (P.obj a).E i) :
    (app b).s i ((P.map u).f i x) = (Q.map u).f _ ((app a).s i x)

namespace HomotopyF

variable {f g h : P ⟶ Q}

def ofEq (e : f = g) : HomotopyF f g where
  app a := Homotopy.ofEq (congrArg (·.app a) e)
  naturality _ _ := by simp

def symm (H : HomotopyF f g) : HomotopyF g f where
  app a := (H.app a).symm
  naturality _ _ := by simp [H.naturality]

def trans (H : HomotopyF f g) (K : HomotopyF g h) : HomotopyF f h where
  app a := (H.app a).trans (K.app a)
  naturality _ _ := by simp [H.naturality, K.naturality]

def pre (H : HomotopyF f g) (v : T ⟶ P) : HomotopyF (v ≫ f) (v ≫ g) where
  app a := (H.app a).pre (v.app a)
  naturality _ _ := by simp [naturality_apply, H.naturality]

def post (H : HomotopyF f g) (v : Q ⟶ T) : HomotopyF (f ≫ v) (g ≫ v) where
  app a := (H.app a).post (v.app a)
  naturality _ _ := by simp [H.naturality, naturality_apply]

@[simp] lemma ofEq_app (e : f = g) (a : C) :
    (ofEq e).app a = Homotopy.ofEq (congrArg (·.app a) e) := rfl

@[simp] lemma symm_app (H : HomotopyF f g) (a : C) : H.symm.app a = (H.app a).symm := rfl

@[simp] lemma trans_app (H : HomotopyF f g) (K : HomotopyF g h) (a : C) :
    (H.trans K).app a = (H.app a).trans (K.app a) := rfl

@[simp] lemma pre_app (H : HomotopyF f g) (v : T ⟶ P) (a : C) :
    (H.pre v).app a = (H.app a).pre (v.app a) := rfl

@[simp] lemma post_app (H : HomotopyF f g) (v : Q ⟶ T) (a : C) :
    (H.post v).app a = (H.app a).post (v.app a) := rfl

def add (H : HomotopyF f g) {f' g' : P ⟶ Q} (K : HomotopyF f' g') :
    HomotopyF (f + f') (g + g') where
  app a := {
    s i := (H.app a).s i + (K.app a).s i
    s_d _ _ := by simp [(H.app a).s_d, (K.app a).s_d]; rw [sub_add_sub_comm, sub_add_sub_comm] }
  naturality _ _ := by simp [H.naturality, K.naturality]

@[simp] lemma add_app_s (H : HomotopyF f g) {f' g' : P ⟶ Q} (K : HomotopyF f' g') :
    ((H.add K).app a).s i = (H.app a).s i + (K.app a).s i := rfl

def smul [ScalarF R Q] (r : R) (H : HomotopyF f g) : HomotopyF (r • f) (r • g) where
  app a := {
    s i := r • (H.app a).s i
    s_d _ _ := by simp [(H.app a).s_d, smul_sub] }
  naturality u _ := by simp [H.naturality, (linear_map Q u (R := R)).map_smul]

@[simp] lemma smul_app_s [ScalarF R Q] (r : R) (H : HomotopyF f g) :
    ((H.smul r).app a).s i = r • (H.app a).s i := rfl

def sum {I : Type*} (s : Finset I) {f g : I → (P ⟶ Q)} (H : ∀ t, HomotopyF (f t) (g t)) :
    HomotopyF (∑ t ∈ s, f t) (∑ t ∈ s, g t) where
  app a := {
    s i := ∑ t ∈ s, ((H t).app a).s i
    s_d _ _ := by
      simp [AddMonoidHom.finsetSum_apply, Homotopy.s_d, Finset.sum_sub_distrib] }
  naturality _ _ := by simp [AddMonoidHom.finsetSum_apply, HomotopyF.naturality]

@[simp] lemma sum_app_s {I : Type*} (s : Finset I) {f g : I → (P ⟶ Q)}
    (H : ∀ t, HomotopyF (f t) (g t)) :
    ((sum s H).app a).s i = ∑ t ∈ s, ((H t).app a).s i := rfl

end HomotopyF

/-! ## Shifts -/

@[implicit_reducible]
def shiftF (P : C ⥤ Cx) (n : ℤ) : C ⥤ Cx where
  obj a := (P.obj a).shift n
  map u := (P.map u).shift n
  map_id _ := by rw [P.map_id]; rfl
  map_comp _ _ := by rw [P.map_comp]; rfl

@[simp] lemma shiftF_obj (n) : (shiftF P n).obj a = (P.obj a).shift n := rfl
@[simp] lemma shiftF_map (n) (u : a ⟶ b) : (shiftF P n).map u = (P.map u).shift n := rfl

def shiftF.map (f : P ⟶ Q) (n) : shiftF P n ⟶ shiftF Q n where
  app a := (f.app a).shift n
  naturality _ _ u := congrArg (Hom.shift · n) (f.naturality u)

@[simp] lemma shiftF.map_app (f : P ⟶ Q) (n) : (shiftF.map f n).app a = (f.app a).shift n := rfl

/-! ## Cones -/

@[implicit_reducible]
def coneF (f : P ⟶ Q) : C ⥤ Cx where
  obj a := cone (f.app a)
  map u := cone.map (P.map u) (Q.map u) (f.naturality u)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

@[simp] lemma coneF_obj (f : P ⟶ Q) : (coneF f).obj a = cone (f.app a) := rfl

@[simp] lemma coneF_map (f : P ⟶ Q) (u : a ⟶ b) :
    (coneF f).map u = cone.map (P.map u) (Q.map u) (f.naturality u) := rfl

namespace coneF

def ι (f : P ⟶ Q) : Q ⟶ coneF f where
  app a := cone.ι (f.app a)
  naturality _ _ u := (cone.map_ι _ _ (f.naturality u)).symm

def π (f : P ⟶ Q) : coneF f ⟶ shiftF P 1 where
  app a := cone.π (f.app a)
  naturality _ _ _ := rfl

@[simp] lemma ι_app (f : P ⟶ Q) : (ι f).app a = cone.ι (f.app a) := rfl
@[simp] lemma π_app (f : P ⟶ Q) : (π f).app a = cone.π (f.app a) := rfl

variable {f : P ⟶ Q}

def desc (g : Q ⟶ T) (H : HomotopyF (f ≫ g) 0) : coneF f ⟶ T where
  app a := cone.desc (g.app a) (H.app a)
  naturality _ _ _ := by
    ext x
    erw [cone.desc_f_apply]
    simp [H.naturality, naturality_apply]
    erw [cone.desc_f_apply]
    simp [naturality_apply]

@[simp] lemma desc_app (g : Q ⟶ T) (H : HomotopyF (f ≫ g) 0) :
    (desc g H).app a = cone.desc (g.app a) (H.app a) := rfl

@[simp] lemma ι_desc (g : Q ⟶ T) (H : HomotopyF (f ≫ g) 0) : ι f ≫ desc g H = g :=
  NatTrans.ext (funext fun _ => cone.desc_ι _ _)

variable {P' Q' : C ⥤ Cx.{u}} {g : P' ⟶ Q'}

def map (p : P ⟶ P') (q : Q ⟶ Q') (w : p ≫ g = f ≫ q) : coneF f ⟶ coneF g where
  app a := cone.map (p.app a) (q.app a) (congrArg (·.app a) w)
  naturality _ _ _ := by
    apply cat_ext; intros
    apply cone.ext
    · erw [cone.fst_map]
      simp [naturality_apply]
      erw [cone.fst_map]
      all_goals exact congrArg (·.app _) w
    · erw [cone.snd_map]
      simp [naturality_apply]
      erw [cone.snd_map]
      all_goals exact congrArg (·.app _) w

@[simp] lemma map_app (p : P ⟶ P') (q : Q ⟶ Q') (w : p ≫ g = f ≫ q) :
    (map p q w).app a = cone.map (p.app a) (q.app a) (congrArg (·.app a) w) := rfl

end coneF

/-! ## Fibers -/

@[implicit_reducible]
def fiberF (f : P ⟶ Q) : C ⥤ Cx where
  obj a := fiber (f.app a)
  map u := fiber.map (P.map u) (Q.map u) (f.naturality u)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

@[simp] lemma fiberF_obj (f : P ⟶ Q) : (fiberF f).obj a = fiber (f.app a) := rfl

@[simp] lemma fiberF_map (f : P ⟶ Q) (u : a ⟶ b) :
    (fiberF f).map u = fiber.map (P.map u) (Q.map u) (f.naturality u) := rfl

namespace fiberF

def ι (f : P ⟶ Q) : shiftF Q (-1) ⟶ fiberF f where
  app a := fiber.ι (f.app a)
  naturality _ _ u := (fiber.map_ι _ _ (f.naturality u)).symm

def π (f : P ⟶ Q) : fiberF f ⟶ P where
  app a := fiber.π (f.app a)
  naturality _ _ _ := rfl

@[simp] lemma ι_app (f : P ⟶ Q) : (ι f).app a = fiber.ι (f.app a) := rfl
@[simp] lemma π_app (f : P ⟶ Q) : (π f).app a = fiber.π (f.app a) := rfl

variable {f : P ⟶ Q}

def lift (g : T ⟶ P) (H : HomotopyF (g ≫ f) 0) : T ⟶ fiberF f where
  app a := fiber.lift (g.app a) (H.app a)
  naturality _ _ _ := by
    apply cat_ext; intros
    apply fiber.ext
    · erw [fiber.fst_lift]
      simp [naturality_apply]
      rfl
    · erw [fiber.snd_lift]
      simp [H.naturality, naturality_apply]
      rfl

@[simp] lemma lift_app (g : T ⟶ P) (H : HomotopyF (g ≫ f) 0) :
    (lift g H).app a = fiber.lift (g.app a) (H.app a) := rfl

@[simp] lemma lift_π (g : T ⟶ P) (H : HomotopyF (g ≫ f) 0) : lift g H ≫ π f = g :=
  rfl

variable {P' Q' : C ⥤ Cx.{u}} {g : P' ⟶ Q'}

def map (p : P ⟶ P') (q : Q ⟶ Q') (w : p ≫ g = f ≫ q) : fiberF f ⟶ fiberF g where
  app a := fiber.map (p.app a) (q.app a) (congrArg (·.app a) w)
  naturality _ _ _ := by
    apply cat_ext; intros
    apply fiber.ext
    · erw [fiber.fst_map]
      simp [naturality_apply]
      erw [fiber.fst_map]
      all_goals exact congrArg (·.app _) w
    · erw [fiber.snd_map]
      simp [naturality_apply]
      erw [fiber.snd_map]
      all_goals exact congrArg (·.app _) w

@[simp] lemma map_app (p : P ⟶ P') (q : Q ⟶ Q') (w : p ≫ g = f ≫ q) :
    (map p q w).app a = fiber.map (p.app a) (q.app a) (congrArg (·.app a) w) := rfl

end fiberF

/-- Cone-fiber isomorphism for diagrams. -/
def coneF.iso (f : P ⟶ Q) : coneF f ≅ shiftF (fiberF f) 1 :=
  NatIso.ofComponents (fun a => cone.iso (f.app a))
    (fun u => cone.iso_naturality _ _ (f.naturality u))

@[simp] lemma coneF.iso_hom_app (f : P ⟶ Q) :
    (coneF.iso f).hom.app a = (cone.iso (f.app a)).hom := rfl

@[simp] lemma coneF.iso_inv_app (f : P ⟶ Q) :
    (coneF.iso f).inv.app a = (cone.iso (f.app a)).inv := rfl

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_SemiBase
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semicosimplicial combinatorics

* Generators `δ i` and relations for `SemiSimplexCategory`: `Semi.ofFaces`.
* `Semi.front`, `Semi.back`, `Semi.alt`, Leibniz identity `Semi.alt_aw`.
-/

section
noncomputable section

open Simplicial SemiSimplexCategory CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx.Semi

variable {a b c m n p q : ℕ}

/-! ## Constructing semicosimplicial objects -/

variable {C : Type*} [Category* C]

/-! ## Vertices, fronts, backs -/

/-! ## Alternating sums -/

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma alt_last (f : Fin (n+1) → A) :
    alt f = alt (fun i => f i.castSucc) + sign n • f (Fin.last _) := by
  rw [alt, Fin.sum_univ_castSucc]
  simp [alt]

end OAI.NumberTheory.Transcendence.Cx.Semi
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Subcomplex
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subcomplexes

A `Subcomplex` A of X coerces to a family of additive subgroups.
Use `A.cx`, `A.quot`, `A.ι`, `A.π`, `A.shortExact`. Term accessors:
`A.val`, `A.sub` (constructor), and `A.π.f`. For scalar action on X,
`[A.Stable R]` activates scalar on subcomplex and quotient.

`A.lift`, `A.desc`, `f.restrict`, `f.mapQuot`; condition
`f.MapsTo A B` unfolds to ∀ ⦃i⦄ ⦃x⦄, ... .
Images/inverse images: `A.map f`, `B.comap f`; `f.ker`, `f.range`.
`p.restrict` restricts a pairing.
-/

section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.Cx

/-- The usual quotient `G ⧸ N` of abelian groups, via a synonym so
we can choose a group structure with tight ℤ-scalar coherence for
complexes over varying rings. (The natural quotient of rings of scalars
is *not* being taken; these are module quotients.) The group structure
is defeq to that of `G ⧸ N` at default transparency. -/
def QuotAb (G : Type*) [AddCommGroup G] (N : AddSubgroup G) : Type _ :=
  G ⧸ N

namespace QuotAb

variable {G : Type*} [AddCommGroup G] {N : AddSubgroup G}

def act (f : G →+ G) (h : ∀ x ∈ N, f x ∈ N) : QuotAb G N → QuotAb G N :=
  QuotientAddGroup.map _ _ f (fun x => h x)

@[implicit_reducible] def actScalar {S : Type*} [Ring S] [Module S G]
    (h : ∀ r : S, ∀ x ∈ N, r • x ∈ N) (r : S) : QuotAb G N → QuotAb G N :=
  act { toFun := fun x => r • x
        map_add' := smul_add r
        map_zero' := smul_zero r } (h r)

instance instAddCommGroup : AddCommGroup (QuotAb G N) :=
  @HCore.reset _ (inferInstance : AddCommGroup (G ⧸ N))
    (actScalar (fun n _ hx => N.zsmul_mem hx n)) (fun _ _ => rfl)

def mk (N : AddSubgroup G) : G →+ QuotAb G N :=
  QuotientAddGroup.mk' N

lemma surj : Surjective (mk N) := QuotientAddGroup.mk'_surjective _

lemma mk_eq_zero (x : G) : mk N x = 0 ↔ x ∈ N := QuotientAddGroup.eq_zero_iff _

@[implicit_reducible] def module (R : Type*) [Ring R] [Module R G]
    (h : ∀ r : R, ∀ x ∈ N, r • x ∈ N) : Module R (QuotAb G N) :=
  letI : SMul R (QuotAb G N) := ⟨actScalar h⟩
  surj.module R (mk N) (fun _ _ => rfl)

variable {G' : Type*} [AddCommGroup G'] {N' : AddSubgroup G'}

def map (f : G →+ G') (h : ∀ x ∈ N, f x ∈ N') : QuotAb G N →+ QuotAb G' N' :=
  QuotientAddGroup.map _ _ f (fun x => h x)

def lift (f : G →+ G') (h : ∀ x ∈ N, f x = 0) : QuotAb G N →+ G' :=
  QuotientAddGroup.lift _ f (fun x => h x)

@[simp] lemma map_mk (f : G →+ G') (h) (x : G) : map f h (mk N x) = mk N' (f x) := rfl
@[simp] lemma lift_mk (f : G →+ G') (h) (x : G) : lift f h (mk N x) = f x := rfl

end QuotAb

structure Subcomplex (X : Cx) where
  obj (i : ℤ) : AddSubgroup (X.E i)
  d_mem {i j : ℤ} (h : i+1=j) {x : X.E i} : x ∈ obj i → X.d h x ∈ obj j

variable {X : Cx} {Y : Cx} {Z : Cx}
  (A : X.Subcomplex) (B : Y.Subcomplex)
  {i j k : ℤ} {R S : Type*} [Ring R] [Ring S]

namespace Subcomplex

instance instCoeFunForallAddSubgroupCarrierE : CoeFun (X.Subcomplex) (fun _ => ∀ i, AddSubgroup (X.E i)) := ⟨obj⟩

lemma obj_injective : Injective (obj : X.Subcomplex → _) := by rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {A A' : X.Subcomplex} (h : ∀ i x, x ∈ A i ↔ x ∈ A' i) : A = A' :=
  obj_injective (funext fun i => SetLike.ext (h i))

instance instLE : LE (X.Subcomplex) := ⟨fun A B => A.obj ≤ B.obj⟩
instance instLT : LT (X.Subcomplex) := ⟨fun A B => A.obj < B.obj⟩
instance instTop : Top (X.Subcomplex) := ⟨⟨fun _ => ⊤, by simp⟩⟩
instance instBot : Bot (X.Subcomplex) := ⟨⟨fun _ => ⊥, by simp⟩⟩
instance instMin : Min (X.Subcomplex) :=
  ⟨fun A B => ⟨fun i => A i ⊓ B i, fun h _ hx => ⟨A.d_mem h hx.1, B.d_mem h hx.2⟩⟩⟩
instance instMax : Max (X.Subcomplex) :=
  ⟨fun A B => ⟨fun i => A i ⊔ B i, by
    intro i j h z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
    exact AddSubgroup.mem_sup.mpr ⟨_,A.d_mem h hx,_,B.d_mem h hy,(map_add _ _ _).symm⟩⟩⟩
instance instInfSet : InfSet (X.Subcomplex) :=
  ⟨fun s => ⟨fun i => ⨅ A ∈ s, A i, by
    intro i j h x
    simp only [AddSubgroup.mem_iInf]
    exact fun hx A m => A.d_mem h (hx A m)⟩⟩
instance instSupSet : SupSet (X.Subcomplex) :=
  ⟨fun s => ⟨fun i => ⨆ A ∈ s, A i, by
    intro i j h
    have adj : (⨆ A ∈ s, A i) ≤ (⨆ A ∈ s, A j).comap (X.d h) :=
      iSup₂_le fun A m _ hx => by
        rw [AddSubgroup.mem_comap]
        exact (le_iSup₂ (f := fun A (_ : A ∈ s) => A j) A m) (A.d_mem h hx)
    exact fun _ hx => adj hx⟩⟩

@[simp] lemma top_obj (i : ℤ) : (⊤ : X.Subcomplex) i = ⊤ := rfl
@[simp] lemma bot_obj (i : ℤ) : (⊥ : X.Subcomplex) i = ⊥ := rfl
@[simp] lemma inf_obj (A' : X.Subcomplex) (i : ℤ) : (A ⊓ A') i = A i ⊓ A' i := rfl
@[simp] lemma sup_obj (A' : X.Subcomplex) (i : ℤ) : (A ⊔ A') i = A i ⊔ A' i := rfl
lemma sInf_obj (s : Set (X.Subcomplex)) (i : ℤ) : sInf s i = ⨅ A ∈ s, A i := rfl
lemma sSup_obj (s : Set (X.Subcomplex)) (i : ℤ) : sSup s i = ⨆ A ∈ s, A i := rfl

instance instCompleteLattice : CompleteLattice (X.Subcomplex) :=
  obj_injective.completeLattice obj Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro; funext; simp [sSup_obj])
    (by intro; funext; simp [sInf_obj]) rfl rfl

@[simp] lemma iInf_obj {ι : Sort*} (A : ι → X.Subcomplex) (i : ℤ) :
    (⨅ j, A j) i = ⨅ j, A j i := by
  rw [iInf, sInf_obj, iInf_range]

@[simp] lemma iSup_obj {ι : Sort*} (A : ι → X.Subcomplex) (i : ℤ) :
    (⨆ j, A j) i = ⨆ j, A j i := by
  rw [iSup, sSup_obj, iSup_range]

@[simp] lemma reindex_mem (h : i=j) (x : X.E i) :
    X.reindex h x ∈ A j ↔ x ∈ A i := by subst j; rfl

/-! ## Subcomplex -/

@[implicit_reducible] def cx : Cx where
  E i := .of (A i)
  d h := ((X.d h).comp (A _).subtype).codRestrict _ (fun x => A.d_mem h x.2)
  d_d _ _ _ := Subtype.ext (d_d ..)

def val : A.cx.E i →+ X.E i := (A i).subtype

@[simp] lemma val_mem (x : A.cx.E i) : A.val x ∈ A i := x.2

@[ext] lemma val_ext {x y : A.cx.E i} (h : A.val x = A.val y) : x = y := Subtype.ext h

def sub (x : X.E i) (hx : x ∈ A i) : A.cx.E i := ⟨x,hx⟩

@[simp] lemma val_sub (x : X.E i) (hx : x ∈ A i) : A.val (A.sub x hx) = x := rfl
@[simp] lemma sub_val (x : A.cx.E i) : A.sub (A.val x) (A.val_mem x) = x := rfl

@[simp] lemma val_d (h : i+1=j) (x : A.cx.E i) :
    A.val (A.cx.d h x) = X.d h (A.val x) := rfl

@[simp] lemma val_reindex (h : i=j) (x : A.cx.E i) :
    A.val (A.cx.reindex h x) = X.reindex h (A.val x) := by subst j; rfl

def ι : A.cx ⟶ₖ X where
  f _ := A.val
  comm _ _ := rfl

@[simp] lemma ι_f : A.ι.f i = A.val := rfl

def lift (f : Y ⟶ₖ X) (h : ∀ i x, f.f i x ∈ A i) : Y ⟶ₖ A.cx where
  f i := (f.f i).codRestrict _ (h i)
  comm _ _ := A.val_ext (f.comm ..)

@[simp] lemma val_lift (f : Y ⟶ₖ X) (h) (y : Y.E i) :
    A.val ((A.lift f h).f i y) = f.f i y := rfl

@[simp] lemma ι_lift (f : Y ⟶ₖ X) (h) : A.ι.comp (A.lift f h) = f := rfl

/-! ## Quotient -/

@[implicit_reducible] def quot : Cx where
  E i := .of (QuotAb (X.E i) (A i))
  d h := QuotAb.map (X.d h) (fun _ hx => A.d_mem h hx)
  d_d {i j k} h g x := by
    obtain ⟨x,rfl⟩ := QuotAb.surj x
    exact congrArg (QuotAb.mk (A k)) (X.d_d h g x)

def π : X ⟶ₖ A.quot where
  f i := QuotAb.mk (A i)
  comm _ _ := rfl

lemma π_surjective : Surjective (A.π.f i) := QuotAb.surj

@[simp] lemma π_eq_zero (x : X.E i) : A.π.f i x = 0 ↔ x ∈ A i :=
  QuotAb.mk_eq_zero _

@[simp] lemma π_val (x : A.cx.E i) : A.π.f i (A.val x) = 0 := (A.π_eq_zero _).mpr (A.val_mem x)

def desc (f : X ⟶ₖ Y) (h : ∀ i, ∀ x ∈ A i, f.f i x = 0) : A.quot ⟶ₖ Y where
  f i := QuotAb.lift (f.f i) (h i)
  comm _ z := by
    obtain ⟨x,rfl⟩ := A.π_surjective z
    exact f.comm _ x

@[simp] lemma desc_π (f : X ⟶ₖ Y) (h) : (A.desc f h).comp A.π = f := rfl
@[simp] lemma desc_π_apply (f : X ⟶ₖ Y) (h) (x : X.E i) :
    (A.desc f h).f i (A.π.f i x) = f.f i x := rfl

instance instSubsingletonCarrierEQuot [Subsingleton (X.E i)] : Subsingleton (A.quot.E i) := A.π_surjective.subsingleton

/-! ## Scalars -/

class Stable (A : X.Subcomplex) (R : Type*) [Ring R] [X.Scalar R] : Prop where
  smul_mem {i : ℤ} (r : R) {x : X.E i} : x ∈ A i → r • x ∈ A i

section
variable [X.Scalar R] [A.Stable R]

lemma smul_mem (r : R) {x : X.E i} (hx : x ∈ A i) : r • x ∈ A i := Stable.smul_mem r hx

variable (R) in
@[implicit_reducible] def submodule (i : ℤ) : Submodule R (X.E i) where
  __ := A i
  smul_mem' := A.smul_mem

@[simp] lemma mem_submodule (x : X.E i) : x ∈ A.submodule R i ↔ x ∈ A i := Iff.rfl

instance instScalarCx : A.cx.Scalar R where
  inst i := inferInstanceAs (Module R (A.submodule R i))
  d_smul _ _ _ := A.val_ext (d_smul ..)

instance instScalarQuot : A.quot.Scalar R where
  inst i := QuotAb.module R (fun r _ hx => A.smul_mem r hx)
  d_smul h r x := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact congrArg (A.π.f _) (d_smul h r x)

@[simp] lemma val_smul (r : R) (x : A.cx.E i) : A.val (r • x) = r • A.val x := rfl
@[simp] lemma π_smul (r : R) (x : X.E i) : A.π.f i (r • x) = r • A.π.f i x := rfl

@[simp] lemma linear_ι : A.ι.Linear R := fun _ _ _ => rfl
@[simp] lemma linear_π : A.π.Linear R := fun _ _ _ => rfl

variable [X.Scalar S] [A.Stable S]

instance instIsScalarTowerCarrierECx [SMul R S] [IsScalarTower R S (X.E i)] : IsScalarTower R S (A.cx.E i) :=
  ⟨fun _ _ _ => A.val_ext (smul_assoc ..)⟩

instance instIsScalarTowerCarrierEQuot [SMul R S] [IsScalarTower R S (X.E i)] : IsScalarTower R S (A.quot.E i) where
  smul_assoc r s x := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact congrArg (A.π.f _) (smul_assoc r s x)

instance instSMulCommClassCarrierECx [SMulCommClass R S (X.E i)] : SMulCommClass R S (A.cx.E i) :=
  ⟨fun _ _ _ => A.val_ext (smul_comm ..)⟩

instance instSMulCommClassCarrierEQuot [SMulCommClass R S (X.E i)] : SMulCommClass R S (A.quot.E i) where
  smul_comm r s x := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact congrArg (A.π.f _) (smul_comm r s x)

end

section
variable [X.Scalar R]

instance instStableTop : (⊤ : X.Subcomplex).Stable R := ⟨by simp⟩
instance instStableBot : (⊥ : X.Subcomplex).Stable R := ⟨by simp⟩

instance instStableMin (A' : X.Subcomplex) [A.Stable R] [A'.Stable R] : (A ⊓ A').Stable R :=
  ⟨fun r _ hx => ⟨A.smul_mem r hx.1, A'.smul_mem r hx.2⟩⟩

instance instStableMax (A' : X.Subcomplex) [A.Stable R] [A'.Stable R] : (A ⊔ A').Stable R where
  smul_mem r := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
    exact AddSubgroup.mem_sup.mpr ⟨_,A.smul_mem r hx,_,A'.smul_mem r hy,(smul_add ..).symm⟩

instance instStableIInf {ι : Sort*} (A : ι → X.Subcomplex) [∀ j, (A j).Stable R] :
    (⨅ j, A j).Stable R where
  smul_mem r := by
    simp only [iInf_obj, AddSubgroup.mem_iInf]
    exact fun hx j => (A j).smul_mem r (hx j)

instance instStableISup {ι : Sort*} (A : ι → X.Subcomplex) [∀ j, (A j).Stable R] :
    (⨆ j, A j).Stable R where
  smul_mem {i} r := by
    rw [iSup_obj]
    have h : (⨆ j, A j i) ≤ (⨆ j, A j i).comap ((X.smulMap r).f i) :=
      iSup_le fun j _ hx => by
        rw [AddSubgroup.mem_comap]
        exact (le_iSup (fun j => A j i) j) ((A j).smul_mem r hx)
    exact fun _ hx => h hx

end

/-! ## Images and preimages -/

def map (f : X ⟶ₖ Y) : Y.Subcomplex where
  obj i := (A i).map (f.f i)
  d_mem h := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, A.d_mem h hx, (f.comm h x).symm⟩

def comap (f : X ⟶ₖ Y) : X.Subcomplex where
  obj i := (B i).comap (f.f i)
  d_mem h := by
    intro x hx; rw [AddSubgroup.mem_comap, ← f.comm]
    exact B.d_mem h hx

@[simp] lemma mem_map (f : X ⟶ₖ Y) (y : Y.E i) :
    y ∈ A.map f i ↔ ∃ x ∈ A i, f.f i x = y := Iff.rfl

@[simp] lemma mem_comap (f : X ⟶ₖ Y) (x : X.E i) :
    x ∈ B.comap f i ↔ f.f i x ∈ B i := Iff.rfl

end Subcomplex

/-! ## Kernel, range -/

namespace Hom

def ker (f : X ⟶ₖ Y) : X.Subcomplex := (⊥ : Y.Subcomplex).comap f

@[simp] lemma mem_ker (f : X ⟶ₖ Y) (x : X.E i) :
    x ∈ f.ker i ↔ f.f i x = 0 := Iff.rfl

def range (f : X ⟶ₖ Y) : Y.Subcomplex where
  obj i := (f.f i).range
  d_mem h := by rintro _ ⟨x,rfl⟩; exact ⟨_, (f.comm h x).symm⟩

@[simp] lemma mem_range (f : X ⟶ₖ Y) (y : Y.E i) :
    y ∈ f.range i ↔ ∃ x, f.f i x = y := Iff.rfl

variable (f : X ⟶ₖ Y)

@[simp] lemma f_val_ker (x : f.ker.cx.E i) : f.f i (f.ker.val x) = 0 := x.2

@[simp] lemma comp_ker : f.comp f.ker.ι = 0 := by ext; simp

def toFiber : f.ker.cx ⟶ₖ fiber f :=
  fiber.lift f.ker.ι (Homotopy.ofEq f.comp_ker)

@[simp] lemma toFiber_f_apply (x : f.ker.cx.E i) :
    f.toFiber.f i x = fiber.mk (f.ker.val x) 0 := rfl

/-! ## Restriction and descent -/

def MapsTo (f : X ⟶ₖ Y) (A : X.Subcomplex) (B : Y.Subcomplex) : Prop :=
  ∀ ⦃i⦄ ⦃x⦄, x ∈ A i → f.f i x ∈ B i

variable {A B}

def restrict (m : f.MapsTo A B) : A.cx ⟶ₖ B.cx :=
  B.lift (f.comp A.ι) (fun _ x => m (A.val_mem x))

def mapQuot (m : f.MapsTo A B) : A.quot ⟶ₖ B.quot :=
  A.desc (B.π.comp f) (fun _ _ hx => (B.π_eq_zero _).mpr (m hx))

@[simp] lemma val_restrict (m : f.MapsTo A B) (x : A.cx.E i) :
    B.val ((f.restrict m).f i x) = f.f i (A.val x) := rfl

@[simp] lemma mapQuot_π_apply (m : f.MapsTo A B) (x : X.E i) :
    (f.mapQuot m).f i (A.π.f i x) = B.π.f i (f.f i x) := rfl

@[simp] lemma ι_restrict (m : f.MapsTo A B) :
    B.ι.comp (f.restrict m) = f.comp A.ι := rfl

@[simp] lemma mapQuot_π (m : f.MapsTo A B) :
    (f.mapQuot m).comp A.π = B.π.comp f := rfl

variable {f}

@[simp] lemma mapsTo_id {A' : X.Subcomplex} : (id X).MapsTo A A' ↔ A ≤ A' := Iff.rfl

@[simp] lemma restrict_id :
    (id X).restrict (mapsTo_id.mpr (le_refl A)) = id _ := rfl

end Hom

namespace Subcomplex

variable {A} {A' A'' : X.Subcomplex}

def inclusion (h : A ≤ A') : A.cx ⟶ₖ A'.cx :=
  (Hom.id _).restrict (Hom.mapsTo_id.mpr h)

def projection (h : A ≤ A') : A.quot ⟶ₖ A'.quot :=
  (Hom.id _).mapQuot (Hom.mapsTo_id.mpr h)

@[simp] lemma val_inclusion (h : A ≤ A') (x : A.cx.E i) :
    A'.val ((inclusion h).f i x) = A.val x := rfl

@[simp] lemma ι_inclusion (h : A ≤ A') : A'.ι.comp (inclusion h) = A.ι := rfl

@[simp] lemma inclusion_refl : inclusion (le_refl A) = Hom.id _ := rfl

@[simp] lemma inclusion_comp (h : A ≤ A') (h' : A' ≤ A'') :
    (inclusion h').comp (inclusion h) = inclusion (h.trans h') := rfl

@[simp] lemma projection_π_apply (h : A ≤ A') (x : X.E i) :
    (projection h).f i (A.π.f i x) = A'.π.f i x := rfl

@[simp] lemma projection_π (h : A ≤ A') : (projection h).comp A.π = A'.π := rfl

end Subcomplex

namespace Pairing

def MapsTo (p : Pairing X Y Z) (A : X.Subcomplex) (B : Y.Subcomplex) (C : Z.Subcomplex) :
    Prop :=
  ∀ ⦃i j k⦄ (h : i+j=k) ⦃x y⦄, x ∈ A i → y ∈ B j → p.f h x y ∈ C k

variable (p : Pairing X Y Z) {A B} {C : Z.Subcomplex}

def codRestrict (C : Z.Subcomplex)
    (m : ∀ ⦃i j k⦄ (h : i+j=k) x y, p.f h x y ∈ C k) :
    Pairing X Y C.cx where
  f h := biAdd (fun x y => C.sub _ (m h x y))
    (by intros; ext; simp) (by intros; ext; simp)
  leibniz h hi hj hk x y := C.val_ext (p.leibniz h hi hj hk x y)

@[simp] lemma val_codRestrict (m) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    C.val ((p.codRestrict C m).f h x y) = p.f h x y := rfl

def restrict (m : p.MapsTo A B C) : Pairing A.cx B.cx C.cx :=
  (p.pre A.ι B.ι).codRestrict C (fun _ _ _ h x y => m h (A.val_mem x) (B.val_mem y))

@[simp] lemma val_restrict (m : p.MapsTo A B C) (h : i+j=k)
    (x : A.cx.E i) (y : B.cx.E j) :
    C.val ((p.restrict m).f h x y) = p.f h (A.val x) (B.val y) := rfl

def descLeft (A : X.Subcomplex)
    (m : ∀ ⦃i j k⦄ (h : i+j=k), ∀ x ∈ A i, ∀ y, p.f h x y = 0) :
    Pairing A.quot Y Z where
  f h := QuotAb.lift (p.f h) (fun x hx => AddMonoidHom.ext (m h x hx))
  leibniz h hi hj hk x y := by
    obtain ⟨x,rfl⟩ := A.π_surjective x
    exact p.leibniz h hi hj hk x y

@[simp] lemma descLeft_π (m) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (p.descLeft A m).f h (A.π.f i x) y = p.f h x y := rfl

def descRight (B : Y.Subcomplex)
    (m : ∀ ⦃i j k⦄ (h : i+j=k) x, ∀ y ∈ B j, p.f h x y = 0) :
    Pairing X B.quot Z where
  f h := (QuotAb.lift (p.f h).flip (fun y hy => AddMonoidHom.ext fun x => m h x y hy)).flip
  leibniz h hi hj hk x y := by
    obtain ⟨y,rfl⟩ := B.π_surjective y
    exact p.leibniz h hi hj hk x y

@[simp] lemma descRight_π (m) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (p.descRight B m).f h x (B.π.f j y) = p.f h x y := rfl

def mapQuot (l : p.MapsTo A ⊤ C) (r : p.MapsTo ⊤ B C) :
    Pairing A.quot B.quot C.quot :=
  ((p.post C.π).descLeft A (fun _ _ _ h _ hx _ => (C.π_eq_zero _).mpr (l h hx trivial))).descRight
    B (by
      intro i j k h x y hy
      obtain ⟨x,rfl⟩ := A.π_surjective x
      exact (C.π_eq_zero _).mpr (r h trivial hy))

@[simp] lemma mapQuot_π (l : p.MapsTo A ⊤ C) (r : p.MapsTo ⊤ B C)
    (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (p.mapQuot l r).f h (A.π.f i x) (B.π.f j y) = C.π.f k (p.f h x y) := rfl

end Pairing
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Sum
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct sum of complexes

Use `sum.ι X a`, `sum.π X a` for both chains and cohomology.
`sum.ext` detects equality via all projections, and `sum.induction`
reduces a computation to inclusions from summands. Likewise `sum.H_ext`,
`sum.H_induction`. `sum.HEquiv` identifies the cohomology with
the direct sum (DFinsupp) of cohomologies.

`sum.desc`, `sum.map` for cochain maps. `sum.homotopy` for homotopies.
`sumF` is the pointwise construction.
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {I : Type*} {X : I → Cx} {Y : I → Cx} {Z : I → Cx} {T : Cx} {a b : I} {i j : ℤ}
  {R : Type*} [Ring R]

@[implicit_reducible]
def sum (X : I → Cx) : Cx where
  E i := .of (Π₀ a, (X a).E i)
  d h := DFinsupp.mapRange.addMonoidHom (fun a => (X a).d h)
  d_d _ _ _ := DFinsupp.ext fun _ => d_d ..

/-! ## Diagrams -/

open CategoryTheory.Limits

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Tower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal towers and product totalization

`Tower X`: horizontal differential on `X : ℕ → Cx`.
`T.tot`: product total with differential `d_horiz + sign p * d_vert`.
* `X p`, `T.d p`: columns and horizontal differential
* `Tower.eval p`: component at p (vertical degree i-p)
* `Tower.Hom.tot` functoriality; scalar with `[∀ p, (X p).Scalar R] [T.IsLinear R]`
* `T.π` edge projection, `T.aug` from augmentation of row

See `TowerExact` for vanishing, edge sequences, quasi-isomorphisms.
-/

section
noncomputable section

universe u v w

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

namespace Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z₁ : ℕ → Cx.{w}}
  {T : Tower X} {U : Tower Y} {V : Tower Z₁}
  {i j k : ℤ} {p q : ℕ} {R S : Type*} [Ring R] [Ring S]

namespace Hom

attribute [local instance] _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_int
instance instAddCommGroup : AddCommGroup (Hom T U) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

end Hom

/-! ## Total -/

/-! ## Mapping -/

/-! ## Edge -/

/-! ## Fiber -/

end Tower
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_Trunc
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Truncations

`X.truncLE n` the good upper truncation (as a subcomplex). Its
projection `truncLE.proj` to Hⁿ in degree n and adjacent
fiber sequences.
`X.truncGEKer n` the subcomplex whose quotient `X.truncGE n` is
the good lower truncation.
`X.cut n` the subcomplex in degrees ≥ n, and projection
`cut.proj` to term n.
All functorial and compatible with scalars. `Pairing` restricts
to the upper truncation (multiplicatively); likewise to the cuts.
-/

section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx} {Y : Cx} {Z : Cx}
  {i j k n : ℤ} {R : Type*} [Ring R]

def IsHLE (X : Cx) (n : ℤ) := ∀ i, n < i → Subsingleton (X.H i)
def IsHGE (X : Cx) (n : ℤ) := ∀ i, i < n → Subsingleton (X.H i)

def HBoundedAbove (X : Cx) := ∃ n, X.IsHLE n
def HBoundedBelow (X : Cx) := ∃ n, X.IsHGE n

/-! ## Good upper truncation -/

/-! ## Good lower truncation -/

/-! ## Truncation fiber sequences -/

/-! ## Stupid truncations -/

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_CxSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complexes of sheaves and arrows

`CxSh.Hom` = chain map.
`CxSh.Arrow A B` = over a geometric map `base` **from B's site to A's site**;
sends sections of A to sections of B (over pulled-back domains).
`Sh.Piece f U V` = over `f : Geom S T`, a morphism **from V to the
inverse image of U**. Thus an Arrow and a Piece with the same orientations
give a section map from sections of A over U to sections of B over V.

No boundedness conventions in this file.
-/

section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

universe u v
variable {S : Site} {T : Site} {R : Site} {Q : Site}

namespace CxSh

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}

lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Hom

end CxSh

namespace Sh

namespace Piece

variable {f : Geom S T} {g : Geom R S}
variable {U : Sh T} {V : Sh S} {W : Sh R}

def hom (i : Piece f U V) : V.Hom (f.pullSh U) :=
  ⟨i.app, i.map⟩

def pre (i : Piece f U V) {V' : Sh S} (k : V'.Hom V) : Piece f U V' :=
  ofMap (i.hom.comp k)

end Piece

end Sh

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_SiteTower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse systems of sites

`SiteTower.Coherent` is a criterion for continuity of cohomology, proved
in subsequent files. It is flexible enough to cover
* inverse limits of quasi-compact quasi-separated schemes (Zariski or
  étale sites);
* spectral inverse limits;
* comparison between a valuation space and a system of geometric sites.
See the docstrings for details.

"Tower" here does not imply countability: we use (directed) preorders as
index categories, not arbitrary cofiltered categories.

"Coherent" here expresses a property of the whole diagram. It **does not**
assume that any individual site (or morphism of sites) is coherent in the
usual sense.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v w

namespace Sh

variable {S : Site} {T : Site} {R : Site}

/-- All points of a sheaf, over all site points. -/
abbrev Total (U : Sh S) := Σ p, U p

namespace Piece

variable {f : Geom T S} {g : Geom R T} {U : Sh S} {V : Sh T} {W : Sh R}

/-- Total map associated to a piece. This is convenient for stating laws
without transporting between stalks. -/
def total (k : Piece f U V) : V.Total → U.Total :=
  fun x => ⟨_, k.app x.1 x.2⟩

end Piece
end Sh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Spectral_Tower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Towers of topological spaces

Convenient bundling for inverse systems over a directed preorder; parallel to `SiteTower`.
In this file we concentrate on inverse limits of spectral spaces along spectral maps.
Offers the pointwise criterion (compatible points lift, specializations jointly detected)
and results including finite detection of patch emptiness.
Also prove that for spectral limits the tower of sites is coherent.
-/

section
noncomputable section

open Set Filter Topology TopologicalSpace

namespace OAI.NumberTheory.Transcendence
open Spectral

universe u v w

structure TopTower (I : Type w) [Preorder I] where
  obj : I → Type u
  tip : Type v
  [topObj : ∀ i, TopologicalSpace (obj i)]
  [topTip : TopologicalSpace tip]
  step {i j : I} (h : i ≤ j) : C(obj j, obj i)
  proj (i : I) : C(tip, obj i)
  step_refl (i : I) : step (le_refl i) = ContinuousMap.id _
  step_trans {i j k : I} (h : i ≤ j) (h' : j ≤ k) :
    step (h.trans h') = (step h).comp (step h')
  step_proj {i j : I} (h : i ≤ j) : (step h).comp (proj j) = proj i

namespace TopTower

attribute [instance] topObj topTip

variable {I : Type*} [Preorder I] (T : TopTower I) {i j k : I}

@[simp] lemma step_step (h : i ≤ j) (g : j ≤ k) (x : T.obj k) :
    T.step h (T.step g x) = T.step (h.trans g) x := by
  rw [T.step_trans h g]
  rfl

@[simp] lemma step_proj_apply (h : i ≤ j) (x : T.tip) :
    T.step h (T.proj j x) = T.proj i x := by
  exact DFunLike.congr_fun (T.step_proj h) x

/-- Criterion to be a spectral tower with its inverse limit. Gives
the usual universal property (even among all topological spaces). -/
structure IsSpectralLimit : Prop where
  obj : ∀ i, SpectralSpace (T.obj i)
  tip : SpectralSpace T.tip
  step {i j : I} (h : i ≤ j) : IsSpectralMap (T.step h)
  proj (i : I) : IsSpectralMap (T.proj i)
  points (x : ∀ i, T.obj i)
      (hx : ∀ ⦃i j⦄ (h : i ≤ j), T.step h (x j) = x i) :
    ∃ y, ∀ i, T.proj i y = x i
  detect {x y : T.tip} : (∀ i, T.proj i x ⤳ T.proj i y) → x ⤳ y

namespace IsSpectralLimit

variable {T} (L : T.IsSpectralLimit)
include L

variable [IsDirectedOrder I]

/-- If a patch-closed condition at each stage, strengthening along the tower,
has no solutions in the limit, it is already unsatisfiable at some stage. -/
theorem detect_empty {b : I} (A : ∀ j, i ≤ j → Set (T.obj j))
    (hp : ∀ j h, IsPatchClosed (A j h))
    (hm : ∀ ⦃j k⦄ (h : i ≤ j) (e : j ≤ k), MapsTo (T.step e) (A k (h.trans e)) (A j h))
    (hempty : ∀ x, ¬ ∀ j h, T.proj j x ∈ A j h) (hb : i ≤ b) :
    ∃ j, ∃ e : b ≤ j, A j (hb.trans e) = ∅ := by
  classical
  have : Nonempty I := ⟨i⟩
  by_contra! H
  -- choose eventual points
  choose k hb' hk using fun j => exists_ge_ge b j
  choose y hy using fun j => H (k j) (hb' j)
  let f (j l : I) : T.obj j :=
    if h : j ≤ k l then T.step h (y l) else T.step (hk j) (y j)
  let u := Ultrafilter.of (atTop : Filter I)
  have eventually (j : I) : ∀ᶠ l in (u : Filter I), j ≤ k l :=
    Ultrafilter.of_le _ ((eventually_ge_atTop j).mono fun l h => h.trans (hk l))
  have := L.obj
  let x (j : I) := Spectral.lim (u.map (f j))
  have hx {j m} (h : j ≤ m) : T.step h (x m) = x j := by
    dsimp only [x]
    rw [← Spectral.lim_map (L.step h), Ultrafilter.map_map]
    refine congrArg Spectral.lim (Ultrafilter.coe_inj.mp (Filter.map_congr ?_))
    exact (eventually m).mono (fun l hl => by simp [f, hl, h.trans hl])
  obtain ⟨z, hz⟩ := L.points x @hx
  refine hempty z fun j h => ?_
  rw [hz]
  refine isPatchClosed_iff_lim.mp (hp _ _) _ ?_
  change ∀ᶠ l in (u : Filter I), f j l ∈ _
  exact (eventually j).mono fun l hl => by simpa [f, hl] using hm h hl (hy l)

end IsSpectralLimit

/-! ## Intersections in a fixed spectral space -/

end TopTower
end OAI.NumberTheory.Transcendence

/-!
## Spectral limits give coherent site towers

Take compact open bases and neighborhoods under a basic open to be
all compact opens at later stages mapping in to it.
-/
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_Spectral
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Spread.BasicFacts.instSpreadsIsIsoScheme _root_.OAI.NumberTheory.Transcendence.Spread.BasicFacts.instSpreadsMonoScheme _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec _root_.OAI.NumberTheory.Transcendence.Spread.Tower.instGoodGammaOfStagesOfGood _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsDiagonalScheme _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsFormallyUnramifiedOfIsOpenImmersion _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsIsIsoScheme _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsIsSeparatedOfIsClosedImmersion _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsIsomorphismsScheme _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsMonoScheme _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsMonomorphismsScheme _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.spec_map _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.spec_obj _root_.OAI.NumberTheory.Transcendence.Spread.Tower.gamma_map _root_.OAI.NumberTheory.Transcendence.Spread.Tower.gamma_obj
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Points and topology of approximation towers

A good tower is a limit of spectral spaces, hence we can test patch
emptiness on the limit. As an application we show that a jointly
surjective family of fp morphisms spreads to a jointly surjective
family at a finite stage.
-/

section
noncomputable section

open CategoryTheory Limits Filter AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower
open Spectral

universe u

variable {I : Type u} [Preorder I] [OrderTop I] (X : Tower I)


lemma exists_residue {A B : Scheme.{u}} (f : A ⟶ B) (x : A) (y : B)
    (h : f x = y) :
    ∃ a : B.residueField y ⟶ A.residueField x,
      Spec.map a ≫ B.fromSpecResidueField y = A.fromSpecResidueField x ≫ f := by
  subst y
  exact ⟨_, f.SpecMap_residueFieldMap_fromSpecResidueField x⟩

/-- Compatible points of stages lift to the apex. -/
lemma Limiting.points [Stages I] {X : Tower I} (hX : X.Limiting)
    (x : ∀ i : Stage I, X.obj i)
    (hx : ∀ ⦃i j : Stage I⦄ (h : i.val ≤ j.val), X.map h (x j) = x i) :
    ∃ y : X.obj ⊤, ∀ i, X.map le_top y = x i := by
  choose a ha using fun i j h => exists_residue _ _ _ (@hx i j h)
  let b (i : Stage I) := (X.obj i).fromSpecResidueField (x i)
  let F : Stage I ⥤ CommRingCat.{u} := {
    obj i := (X.obj i).residueField (x i)
    map f := a _ _ (leOfHom f)
    map_id i := Spec.map_injective (by rw [← cancel_mono (b i), ha]; simp [b])
    map_comp {i j k} f g := Spec.map_injective (by
      rw [← cancel_mono (b i), ha, Spec.map_comp, Category.assoc, ha,
        ← Category.assoc, ha, Category.assoc, X.map_comp]) }
  have (i : Stage I) : Nontrivial (F.obj i) := inferInstanceAs (Nontrivial ((X.obj i).residueField (x i)))

  have : Nontrivial (colimit F : CommRingCat) :=
    CommRingCat.FilteredColimits.nontrivial (colimit.isColimit F)
  let z : Spec (colimit F) := Classical.ofNonempty
  obtain ⟨f, hf⟩ := hX.exists_lift (fun i => Spec.map (colimit.ι F i) ≫ b i)
    (by
      intro i j h
      rw [← colimit.w F (homOfLE (show i ≤ j from h)), Spec.map_comp,
        Category.assoc, Category.assoc]
      exact congrArg _ (ha i j h).symm)
  refine ⟨f z, fun i => ?_⟩
  rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply (x i) _

abbrev topTower : TopTower (Stage I) where
  obj i := X.obj i
  tip := X.obj ⊤
  step h := ⟨X.map h, (X.map h).continuous⟩
  proj _ := ⟨X.map le_top, (X.map le_top).continuous⟩
  step_refl _ := by ext; simp
  step_trans _ _ := by ext; simp [← Scheme.Hom.comp_apply]
  step_proj _ := by ext; simp [← Scheme.Hom.comp_apply]

variable [Stages I] [X.Good]

lemma spectralLimit : X.topTower.IsSpectralLimit where
  obj i := show SpectralSpace (X.obj i) from .mk
  tip := show SpectralSpace (X.obj ⊤) from .mk
  step h := (X.map h).isSpectralMap
  proj _ := (X.map le_top).isSpectralMap
  points := X.limiting.points
  detect {x y} h := by
    have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
    have B := isBasis_preimage_isAffineOpen X.diagram X.cone X.isLimit
    refine (specializes_iff_subbasis B.eq_generateFrom).mpr ?_
    rintro _ ⟨_, ⟨i, V, -, rfl⟩, rfl⟩
    exact specializes_iff_forall_open.mp (h i.unop) _ V.isOpen

/-- A local-to-global principle for obtaining eventual results on all points.

`P` is a condition on points, open in patch topology and stable under
passage to a later stage. Suppose that for each limit point the condition
holds at its projection at *some* stage. Then it holds globally at all
sufficiently large stages. -/
lemma eventually_forall (P : ∀ i, X.obj i → Prop)
    (hopen : ∀ i, IsPatchClosed {x | ¬P i x})
    (hmono : ∀ ⦃i j⦄ (h : i ≤ j) x, P i (X.map h x) → P j x)
    (h : ∀ y : X.obj ⊤, ∃ i ≠ ⊤, P i (X.map le_top y)) :
    ∀ᶠ i in stages I, ∀ x, P i x := by
  let a := Classical.ofNonempty (α := Stage I)
  obtain ⟨j, -, hj⟩ := X.spectralLimit.detect_empty
    (fun i (_ : a ≤ i) => {x | ¬P i x}) (fun i _ => hopen i)
    (fun _ _ _ e x hx => mt (hmono e x) hx) (by
      intro y hy
      obtain ⟨i, hi, hiy⟩ := h y
      obtain ⟨j, ej, e⟩ := exists_ge_ge a ⟨i,hi⟩
      exact hy j ej (hmono e _ (by
        change P i (X.map e (X.map le_top y))
        rwa [← Scheme.Hom.comp_apply, map_comp]))) le_rfl
  refine (eventually_ge_stages j.property).mono fun i e x => hmono e x ?_
  exact not_not.mp (Set.eq_empty_iff_forall_notMem.mp hj _)

open Topology

lemma patchClosed {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {s : Set A} (hs : IsConstructible s) : IsPatchClosed s := by
  suffices IsPatchClosed s ∧ IsPatchClosed sᶜ from this.1
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact _ ho hr =>
    exact ⟨isPatchClosed_of_isOpen ho hr.isCompact,
      @IsOpen.isClosed_compl A (constructibleTopology A) _
        (hr.isCompact.isOpen_constructibleTopology_of_isOpen ho)⟩
  | union _ _ _ _ ih jh =>
    rw [Set.compl_union]
    exact ⟨ih.1.union jh.1, ih.2.inter jh.2⟩
  | compl _ _ ih =>
    rw [compl_compl]
    exact ih.symm

lemma eventually_forall_cart (P : ∀ i, X.obj i → Prop)
    (hopen : ∀ i, IsPatchClosed {x | ¬P i x})
    (hcart : ∀ ⦃i j⦄ (h : i ≤ j) x, P i (X.map h x) ↔ P j x)
    (h : ∀ y, P ⊤ y) : ∀ᶠ i in stages I, ∀ x, P i x := by
  obtain ⟨i, hi⟩ := exists_stage I
  exact X.eventually_forall P hopen (fun _ _ e x => (hcart e x).mp)
    (fun y => ⟨i,hi,(hcart _ _).mpr (h y)⟩)

variable {X}

lemma eventually_jointly_surjective_of_pullback {α : Sort*}
    {Y : α → I → Scheme.{u}} (f : ∀ a i, Y a i ⟶ X.obj i)
    (hcart : ∀ a ⦃i j⦄ (e : i ≤ j), ∃ u, IsPullback u (f a j) (f a i) (X.map e))
    (hlfp : ∀ a i, LocallyOfFinitePresentation (f a i))
    (hqc : ∀ a i, QuasiCompact (f a i))
    (hc : ∀ x, ∃ a, x ∈ Set.range (f a ⊤)) :
    ∀ᶠ i in stages I, ∀ x, ∃ a, x ∈ Set.range (f a i) := by
  refine X.eventually_forall_cart _ ?_ ?_ hc
  · intro i
    have e : {x | ¬ ∃ a, x ∈ Set.range (f a i)} = ⋂ a, (Set.range (f a i))ᶜ := by ext; simp
    rw [e]
    refine isPatchClosed_iInter fun a => patchClosed ?_
    rw [isConstructible_compl, ← Set.image_univ]
    exact (f a i).isConstructible_image .univ
  · intro i j h x
    refine exists_congr fun a => ?_
    obtain ⟨u, hu⟩ := hcart a h
    have e := Scheme.image_preimage_eq_of_isPullback hu Set.univ
    simp only [Set.preimage_univ, Set.image_univ] at e
    rw [e]; rfl

lemma eventually_jointly_surjective {α : Sort*}
    {Y : α → Tower I} [∀ a, (Y a).Good] (f : ∀ a i, (Y a).obj i ⟶ X.obj i)
    (hcart : ∀ a, (Y a).Cartesian X (f a))
    (hlfp : ∀ a i, LocallyOfFinitePresentation (f a i))
    (hc : ∀ x, ∃ a, x ∈ Set.range (f a ⊤)) :
    ∀ᶠ i in stages I, ∀ x, ∃ a, x ∈ Set.range (f a i) :=
  eventually_jointly_surjective_of_pullback f (fun a _ _ e => ⟨_, hcart a e⟩) hlfp
    (fun _ _ => inferInstance) hc

instance spreads_surjective : Spreads @Surjective where
  eventually := by
    intro _ _ _ _ Y X _ _ f hf hl h
    exact
      (eventually_jointly_surjective (Y := fun _ : Unit => Y)
        (fun _ => f) (fun _ => hf) (fun _ => hl)
        (fun x => ⟨(), (f ⊤).surjective x⟩)).mono fun _ h' =>
          ⟨fun x => (h' x).choose_spec⟩

/-! ## Opens -/

variable (X)

lemma eventually_isAffine (h : IsAffine (X.obj ⊤)) :
    ∀ᶠ i in stages I, IsAffine (X.obj i) := by
  have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
  obtain ⟨i,hi⟩ := Scheme.exists_isAffine_of_isLimit X.diagram X.cone X.isLimit
  change IsAffine (X.obj i.unop) at hi
  exact (eventually_ge_stages i.unop.property).mono fun _ e => isAffine_of_isAffineHom (X.map e)

lemma descends_open (U : (X.obj ⊤).Opens) (h : IsCompact (U : Set (X.obj ⊤))) :
    ∀ᶠ i in stages I, ∃ V : (X.obj i).Opens, IsCompact (V : Set (X.obj i)) ∧
      X.map le_top ⁻¹ᵁ V = U := by
  have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
  obtain ⟨i,V,hV,e⟩ := exists_preimage_eq X.diagram X.cone X.isLimit U h
  exact (eventually_ge_stages i.unop.property).mono fun _ g =>
    ⟨X.map g ⁻¹ᵁ V, QuasiCompact.isCompact_preimage (f := X.map g) _ V.isOpen hV,
      by rw [← Scheme.Hom.comp_preimage, map_comp]; exact e⟩

end OAI.NumberTheory.Transcendence.Spread.Tower
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_Local
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec _root_.OAI.NumberTheory.Transcendence.Spread.Tower.instGoodGammaOfStagesOfGood _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.spec_map _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.spec_obj _root_.OAI.NumberTheory.Transcendence.Spread.Tower.gamma_map _root_.OAI.NumberTheory.Transcendence.Spread.Tower.gamma_obj
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Models and local criteria for spreading

Ad hoc definition `DescendsWith P f`: an fp model exists over a finite
stage, satisfying some property `P`. Comparison with a given descent;
if `P` stable under base-change, it suffices to produce *some* such model.

Applications: open immersions spread; affine morphisms spread;
local criteria for spreading; smooth, étale and closed immersion
properties spread by exhibiting *absolute* fp models on affines
(using Mathlib's results on Noetherian descent of smooth algebras).
-/

section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower

universe u
variable {I : Type u} [Preorder I] [OrderTop I] {X S : Tower I}
  {P Q : MorphismProperty Scheme.{u}} {A : Scheme.{u}} {f : A ⟶ S.obj ⊤}

/-- A finite-presentation model with property `P` exists (at all
sufficiently late stages). -/
def DescendsWith (S : Tower I) (P : MorphismProperty Scheme.{u}) (f : A ⟶ S.obj ⊤) : Prop :=
  ∀ᶠ i in stages I, ∃ (B : Scheme.{u}) (g : B ⟶ S.obj i) (a : A ⟶ B),
    IsFP g ∧ IsPullback a f g (S.map le_top) ∧ P g

lemma DescendsWith.weaken (h : S.DescendsWith P f)
    (hle : ∀ {i} {B} (g : B ⟶ S.obj i), IsFP g → P g → Q g) :
    S.DescendsWith Q f :=
  h.mono fun _ ⟨_, _, _, hfp, sq, hp⟩ => ⟨_, _, _, hfp, sq, hle _ hfp hp⟩

/-- Extend a cartesian square along a factorization. -/
lemma pullback_step {B C D E : Scheme.{u}} {g : B ⟶ E} {c : C ⟶ D} {d : D ⟶ E}
    {f : A ⟶ C} {a : A ⟶ B} (sq : IsPullback a f g (c ≫ d)) :
    ∃ b, IsPullback b f (pullback.snd g d) c := by
  obtain ⟨b, e, e'⟩ := (IsPullback.of_hasPullback g d).exists_lift a (f ≫ c)
    (by rw [sq.w, Category.assoc])
  exact ⟨b, IsPullback.of_right (by rw [e]; exact sq) e' (IsPullback.of_hasPullback g d)⟩

lemma DescendsWith.iff_after [Stages I] {i : I} (hi : i ≠ ⊤) :
    S.DescendsWith P f ↔ (S.after hi).DescendsWith P f := eventually_after hi

section
variable [P.IsStableUnderBaseChange]

lemma familyOfSquare [OrderBot I]
    {B : Scheme.{u}} {g : B ⟶ S.obj ⊥} [IsFP g] {a : A ⟶ B}
    (sq : IsPullback a f g (S.map le_top)) (hp : P g) :
    ∃ (X : Tower I) (u : ∀ i, X.obj i ⟶ S.obj i),
      X.Cartesian S u ∧ (∀ i, IsFP (u i)) ∧ (∀ i, P (u i)) ∧ X.obj ⊤ = A ∧ u ⊤ ≍ f := by
  classical
  let Data (i : I) := {p : Σ W : Scheme.{u}, W ⟶ S.obj i //
    ∃ v : p.1 ⟶ B, IsPullback v p.2 g (S.map bot_le)}
  let defaultData (i) : Data i := ⟨⟨_, _⟩, _, IsPullback.of_hasPullback _ _⟩
  let apexData : Data ⊤ := ⟨⟨A, f⟩, a, sq⟩
  let d := Function.update defaultData ⊤ apexData
  choose v hv using fun i => (d i).property
  refine ⟨_, _, (cartesian_const g).ofPullback S.natural_bot hv, ?_, ?_, ?_⟩
  · exact fun i => MorphismProperty.of_isPullback (P := @IsFP) (hv i) inferInstance
  · exact fun i => P.of_isPullback (hv i) hp
  · exact Sigma.mk.inj (congrArg Subtype.val (show d ⊤ = apexData from Function.update_self ..))

/-- Obtain a cartesian family with prescribed generic fiber. -/
lemma DescendsWith.family (h : S.DescendsWith P f) :
    ∀ᶠ i in stages I, ∀ hi : i ≠ ⊤,
      ∃ (X : Tower (After hi)) (u : ∀ j, X.obj j ⟶ (S.after hi).obj j),
      X.Cartesian (S.after hi) u ∧ (∀ j, IsFP (u j)) ∧ (∀ j, P (u j)) ∧
        X.obj ⊤ = A ∧ u ⊤ ≍ f :=
  h.mono fun _ ⟨_, _, _, _, sq, hp⟩ hi => familyOfSquare (S := S.after hi) sq hp

lemma iso_of_heq {B C : Scheme.{u}} {u : A ⟶ C} {v : B ⟶ C}
    (h : B = A) (e : v ≍ u) : ∃ i : A ⟶ B, IsIso i ∧ i ≫ v = u := by
  cases h
  cases e
  exact ⟨𝟙 _, inferInstance, Category.id_comp _⟩

lemma Cartesian.spread_of_model [Stages I] [X.Good] [S.Good]
    {g : ∀ i, X.obj i ⟶ S.obj i} (hg : X.Cartesian S g)
    (hl : ∀ i, LocallyOfFinitePresentation (g i)) (h : S.DescendsWith P (g ⊤)) :
    ∀ᶠ i in stages I, P (g i) := by
  obtain ⟨i, hi, hi'⟩ := h.family.exists_stage
  obtain ⟨Y, u, hu, hfp, hp, e, e'⟩ := hi' hi
  obtain ⟨b, hb, hb'⟩ := iso_of_heq e e'
  have := hu.good hfp
  rw [eventually_after hi]
  filter_upwards [hu.descends_with (fun _ => inferInstance) (hg.after hi) (fun _ => hl _)
    b hb' (@IsIso Scheme _) hb]
  rintro j ⟨a, eq, -, ha⟩
  have sq : IsPullback a (g j.val) (u j) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [eq, Category.comp_id]⟩
  exact P.of_isPullback sq (hp j)

lemma Cartesian.spread_factorization [Stages I] [X.Good] [S.Good] [Spreads Q]
    {g : ∀ i, X.obj i ⟶ S.obj i} (hg : X.Cartesian S g)
    (hl : ∀ i, LocallyOfFinitePresentation (g i))
    (hf : S.DescendsWith P f) {a : X.obj ⊤ ⟶ A} (ha : Q a) (he : a ≫ f = g ⊤) :
    ∀ᶠ i in stages I, ∃ (B : Scheme.{u}) (u : B ⟶ S.obj i) (b : X.obj i ⟶ B)
      (c : A ⟶ B), b ≫ u = g i ∧ IsFP u ∧ P u ∧ Q b ∧
      IsPullback c f u (S.map le_top) ∧ IsPullback (X.map le_top) a b c := by
  obtain ⟨i, hi, hi'⟩ := hf.family.exists_stage
  obtain ⟨Y, u, hu, hfp, hp, rfl, e⟩ := hi' hi
  cases e
  have := hu.good hfp
  exact (eventually_after hi).mpr ((hu.descends_with (fun _ => inferInstance) (hg.after hi)
    (fun _ => hl _) a he Q ha).mono fun j ⟨b, eq, sq, hb⟩ =>
      ⟨_, _, _, _, eq, hfp _, hp _, hb, hu le_top, sq⟩)

end

/-! ## Open immersions -/

variable [Stages I] [S.Good]

lemma descendsWith_open [CompactSpace A] (f : A ⟶ S.obj ⊤) [IsOpenImmersion f] :
    S.DescendsWith @IsOpenImmersion f := by
  refine (S.descends_open f.opensRange (isCompact_range f.continuous)).mono ?_
  rintro i ⟨U, hU, he⟩
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have hs : Set.range (f ≫ S.map le_top) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change f x ∈ S.map le_top ⁻¹ᵁ U
    rw [he]
    exact ⟨x, rfl⟩
  refine ⟨_, U.ι, IsOpenImmersion.lift _ _ hs, .mk, ?_, inferInstance⟩
  exact IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac ..).symm
    ((congrArg _ U.opensRange_ι).trans he)

instance instSpreadsIsOpenImmersion : Spreads @IsOpenImmersion where
  eventually hf hl _ := hf.spread_of_model hl (descendsWith_open _)

lemma immersion_fp_factorization [CompactSpace A]
    {B : Scheme.{u}} [QuasiSeparatedSpace B] (a : A ⟶ B) [IsImmersion a] :
    ∃ (C : Scheme.{u}) (b : A ⟶ C) (c : C ⟶ B), CompactSpace C ∧
      IsClosedImmersion b ∧ IsOpenImmersion c ∧ b ≫ c = a := by
  obtain ⟨D, d, e, hd, he, rfl⟩ := IsImmersion.isImmersion_iff_exists.mp (inferInstance : IsImmersion a)
  have := quasiSeparatedSpace_of_quasiSeparated e
  obtain ⟨s, hs, ho, h, -⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (isCompact_range d.continuous) isOpen_univ (Set.subset_univ _)
  let U : D.Opens := ⟨s, ho⟩
  have h' : Set.range d ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact h
  let b := IsOpenImmersion.lift _ _ h'
  have eq : b ≫ U.ι = d := IsOpenImmersion.lift_fac ..
  have : IsClosedImmersion (b ≫ U.ι) := eq.symm ▸ hd
  exact ⟨_, b, U.ι ≫ e, isCompact_iff_compactSpace.mp hs, IsClosedImmersion.of_comp _ U.ι,
    inferInstance, by rw [← Category.assoc, eq]⟩

instance instSpreadsIsImmersionOfIsClosedImmersion [Spreads @IsClosedImmersion.{u}] : Spreads @IsImmersion.{u} where
  eventually := by
    intro _ _ _ _ _ _ _ _ f hf hl _
    obtain ⟨C, b, c, _, hb, hc, eq⟩ := immersion_fp_factorization (f ⊤)
    filter_upwards [hf.spread_factorization hl (descendsWith_open c) (Q := @IsClosedImmersion) hb eq]
    rintro i ⟨_, _, _, _, e, _, _, _, _⟩
    rw [← e]
    infer_instance

/-! ## Restriction to opens -/

section
omit [OrderTop I] [Stages I] [S.Good]

/-- Compatible family of opens of a tower. -/
def OpenFamily (S : Tower I) (U : ∀ i, (S.obj i).Opens) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), S.map h ⁻¹ᵁ U i = U j

lemma openFamily_bot [OrderBot I] (S : Tower I) (U : (S.obj ⊥).Opens) :
    S.OpenFamily (fun _ => S.map bot_le ⁻¹ᵁ U) :=
  fun _ _ _ => by rw [← Scheme.Hom.comp_preimage, map_comp]

variable {U : ∀ i, (S.obj i).Opens} {V : ∀ i, (X.obj i).Opens}
  {g : ∀ i, X.obj i ⟶ S.obj i}

namespace OpenFamily
variable (hU : S.OpenFamily U)
include hU

lemma preimage (hg : X.Natural S g) : X.OpenFamily (fun i => g i ⁻¹ᵁ U i) :=
  fun _ _ e => by rw [← Scheme.Hom.comp_preimage, hg e, Scheme.Hom.comp_preimage, hU e]

/-- Restrict tower to open family. -/
@[implicit_reducible] def tower : Tower I where
  obj i := U i
  map h := (S.map h).resLE _ _ (hU h).ge
  map_refl i := by
    rw [← cancel_mono (U i).ι, Scheme.Hom.resLE_comp_ι, map_refl]
    simp
  map_comp {i _ _} _ _ := by
    rw [← cancel_mono (U i).ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
      Category.assoc, map_comp]

lemma cartesian : hU.tower.Cartesian S (fun i => (U i).ι) :=
  fun _ _ h => IsOpenImmersion.isPullback _ _ _ _ (Scheme.Hom.resLE_comp_ι ..).symm
    (by rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, hU h])

end OpenFamily

lemma Cartesian.of_openFamily (hg : X.Cartesian S g)
    (hU : S.OpenFamily U) (hV : X.OpenFamily V) {a : ∀ i, (V i : Scheme) ⟶ (U i : Scheme)}
    (ha : ∀ i, a i ≫ (U i).ι = (V i).ι ≫ g i) :
    hV.tower.Cartesian hU.tower a := by
  refine Natural.cartesian_of_comp_eq ?_ hU.cartesian (hV.cartesian.comp hg) ha
  intro i j h
  rw [← cancel_mono (U i).ι, Category.assoc, ha, hV.cartesian.w_assoc, hg.w,
    Category.assoc, hU.cartesian.w, ← Category.assoc (a j), ha, Category.assoc]

lemma Cartesian.restrict (hg : X.Cartesian S g) (hU : S.OpenFamily U) :
    (hU.preimage hg.natural).tower.Cartesian hU.tower (fun i => g i ∣_ U i) :=
  hg.of_openFamily _ _ fun _ => (isPullback_morphismRestrict ..).w

end

omit [Stages I] in
lemma exists_affine_cover [OrderBot I] :
    ∃ (J : Type u) (_ : Finite J) (U : J → ∀ i, (S.obj i).Opens),
      (∀ j, S.OpenFamily (U j)) ∧ (∀ j i, IsAffineOpen (U j i)) ∧
      (∀ i, ⨆ j, U j i = (⊤ : (S.obj i).Opens)) := by
  let 𝒰 := (S.obj ⊥).affineCover.finiteSubcover
  exact ⟨_, inferInstance, _, fun j => S.openFamily_bot (𝒰.f j).opensRange,
    fun j i => (isAffineOpen_opensRange _).preimage _,
    fun i => by rw [← Scheme.Hom.preimage_iSup, 𝒰.iSup_opensRange]; rfl⟩

lemma OpenFamily.good {U : ∀ i, (S.obj i).Opens} (hU : S.OpenFamily U)
    (hc : ∀ i, IsCompact (U i : Set (S.obj i))) : hU.tower.Good := by
  exact hU.cartesian.good fun i => by
    let : CompactSpace (U i).toScheme := isCompact_iff_compactSpace.mp (hc i)
    let : QuasiCompact (U i).ι := quasiCompact_of_compactSpace _
    exact .mk

/-! ## Local criteria -/

set_option backward.isDefEq.respectTransparency.types false in
/-- For properties local on target we may assume all targets affine. -/
lemma spreads_of_target [IsZariskiLocalAtTarget P]
    (h : ∀ {I : Type u} [Preorder I] [OrderTop I] [Stages I] [OrderBot I]
      {X S : Tower I} [X.Good] [S.Good] {g : ∀ i, X.obj i ⟶ S.obj i},
      X.Cartesian S g → (∀ i, IsFP (g i)) → P (g ⊤) → (∀ i, IsAffine (S.obj i)) →
      ∀ᶠ i in stages I, P (g i)) :
    Spreads P where
  eventually := by
    intro J _ _ _ Y T _ _ g hg hl hp
    obtain ⟨j, hj⟩ := exists_stage J
    obtain ⟨K, _, U, hU, ha, hc⟩ := exists_affine_cover (S := T.after hj)
    have (i : J) : IsFP (g i) := .mk
    rw [eventually_after hj]
    let f (i : After hj) : (Y.after hj).obj i ⟶ (T.after hj).obj i := g i.val
    suffices ∀ᶠ i in stages (After hj), ∀ k, P (f i ∣_ U k i) from
      this.mono fun i => IsZariskiLocalAtTarget.of_iSup_eq_top _ (hc i)
    rw [eventually_all]
    intro k
    have hcart := (hg.after hj).restrict (hU k)
    have hfp (i : After hj) : IsFP (f i ∣_ U k i) :=
      IsZariskiLocalAtTarget.restrict (P := @IsFP) inferInstance _
    have := (hU k).good (fun i => (ha k i).isCompact)
    have := hcart.good hfp
    exact h hcart hfp (IsZariskiLocalAtTarget.restrict hp _) (ha k)

/-- For properties local on both source and target we may assume
both source and target affine. -/
lemma spreads_of_source [IsZariskiLocalAtTarget P] [IsZariskiLocalAtSource P]
    (h : ∀ {I : Type u} [Preorder I] [OrderTop I] [Stages I] [OrderBot I]
      {X S : Tower I} [X.Good] [S.Good] {g : ∀ i, X.obj i ⟶ S.obj i},
      X.Cartesian S g → (∀ i, IsFP (g i)) → P (g ⊤) →
      (∀ i, IsAffine (X.obj i)) → (∀ i, IsAffine (S.obj i)) →
      ∀ᶠ i in stages I, P (g i)) :
    Spreads P := by
  apply spreads_of_target
  intro J _ _ _ _ Y T _ _ g hg hl hp ht
  obtain ⟨K, _, U, hU, ha, hc⟩ := exists_affine_cover (S := Y)
  suffices ∀ᶠ i in stages J, ∀ k, P ((U k i).ι ≫ g i) from
    this.mono fun i => IsZariskiLocalAtSource.of_iSup_eq_top _ (hc i)
  rw [eventually_all]
  intro k
  have (i : J) : IsAffine (U k i) := ha k i
  have (i : J) : IsFP (U k i).ι := .mk
  have := (hU k).good (fun i => (ha k i).isCompact)
  exact h ((hU k).cartesian.comp hg) (fun _ => inferInstance)
    (IsZariskiLocalAtSource.comp hp _) (ha k) ht

set_option backward.isDefEq.respectTransparency.types false in
instance : Spreads @IsAffineHom := spreads_of_target (by
  intro _ _ _ _ _ Y T _ _ g _ _ hp ht
  exact (Y.eventually_isAffine (isAffine_of_isAffineHom (g ⊤))).mono fun _ _ =>
    isAffineHom_of_isAffine _)

/-! ## Fixed models -/

lemma descends_abs {B : Scheme.{u}} [LocallyOfFinitePresentation (terminal.from B)]
    (b : S.obj ⊤ ⟶ B) :
    ∀ᶠ i in stages I, ∃ c : S.obj i ⟶ B, S.map le_top ≫ c = b :=
  let ⟨_, hi⟩ := exists_stage I
  (S.descends_map hi (terminal.from B) (terminal.from _) b (terminal.hom_ext ..)).mono
    fun _ ⟨_, _, hc, _⟩ => ⟨_, hc⟩

lemma DescendsWith.of_fixed [P.IsStableUnderBaseChange]
    {B C : Scheme.{u}} [LocallyOfFinitePresentation (terminal.from C)] {g : B ⟶ C}
    [IsFP g] {a : A ⟶ B} {b : S.obj ⊤ ⟶ C} (sq : IsPullback a f g b) (hp : P g) :
    S.DescendsWith P f := by
  refine (descends_abs b).mono ?_
  rintro i ⟨c, rfl⟩
  obtain ⟨_, hs⟩ := pullback_step sq
  exact ⟨_, _, _, inferInstance, hs, P.pullback_snd _ _ hp⟩

lemma isFP_spec_finiteType (R : Type u) [CommRing R] [Algebra ℤ R] [Algebra.FiniteType ℤ R] :
    IsFP (terminal.from (Spec (.of R))) := by
  let g := (algebraMap ℤ R).comp ULift.ringEquiv.{0, u}.toRingHom
  have hg : g.FinitePresentation :=
    (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)).comp
        (.of_bijective ULift.ringEquiv.bijective)
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom g)) :=
    HasRingHomProperty.Spec_iff.mpr hg
  let hiso := specULiftZIsTerminal.{u}.uniqueUpToIso terminalIsTerminal
  rw [terminal.hom_ext (terminal.from _) (Spec.map (CommRingCat.ofHom g) ≫ hiso.hom)]
  exact .mk

/-- Property of admitting a model over an absolute fp base. -/
def fixedModel (P : MorphismProperty Scheme.{u}) : MorphismProperty Scheme.{u} :=
  fun _ _ f => ∃ (B C : Scheme.{u}) (g : B ⟶ C) (a : _ ⟶ B) (b : _ ⟶ C),
    IsPullback a f g b ∧ IsFP g ∧ IsFP (terminal.from C) ∧ P g

lemma fixedModel_descendsWith [P.IsStableUnderBaseChange] (h : fixedModel P f) :
    S.DescendsWith P f := by
  obtain ⟨_, _, _, _, _, sq, _, _, hp⟩ := h
  exact .of_fixed sq hp

instance instIsStableUnderBaseChangeSchemeFixedModel : (fixedModel P).IsStableUnderBaseChange where
  of_isPullback := by
    rintro _ _ _ _ _ _ _ _ sq ⟨_, _, _, _, _, hs, h⟩
    exact ⟨_, _, _, _, _, sq.paste_horiz hs, h⟩

open scoped TensorProduct
local notation "sp[" R "," B "]" => Spec.map (CommRingCat.ofHom (algebraMap R B))

lemma fixedModel_tensor {R B R₀ B₀ : Type u} [CommRing R] [CommRing B] [CommRing R₀]
    [CommRing B₀] [Algebra R B] [Algebra R₀ B₀] [Algebra R₀ R] [Algebra ℤ R₀] [Algebra.FiniteType ℤ R₀]
    [Algebra.FinitePresentation R₀ B₀] (e : R ⊗[R₀] B₀ ≃ₐ[R] B)
    (hp : P sp[R₀, B₀]) : fixedModel P sp[R, B] := by
  have : LocallyOfFinitePresentation sp[R₀, B₀] :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let g := Spec.map e.toRingEquiv.toCommRingCatIso.hom
  have sq : IsPullback (g ≫ (pullbackSpecIso R₀ R B₀).inv) sp[R, B]
      (pullback.fst _ _) (𝟙 _) := by
    apply IsPullback.of_horiz_isIso
    constructor
    dsimp only [g]
    rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp, Category.comp_id]
    congr 1
    ext r
    exact e.commutes r
  exact ⟨_, _, _, _, _, sq.paste_horiz (.flip (.of_hasPullback _ _)), .mk, isFP_spec_finiteType _, hp⟩

lemma fixedModel_affine [P.IsStableUnderBaseChange]
    (h : ∀ (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
      [Algebra.FinitePresentation R B], P sp[R, B] → fixedModel P sp[R, B])
    {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [LocallyOfFinitePresentation g] (hp : P g) : fixedModel P g := by
  let := g.appTop.hom.toAlgebra
  have : Algebra.FinitePresentation Γ(Y, ⊤) Γ(A, ⊤) :=
    HasRingHomProperty.iff_of_isAffine.mp (inferInstance : LocallyOfFinitePresentation g)
  have sq : IsPullback A.isoSpec.hom g (Spec.map g.appTop) Y.isoSpec.hom :=
    .of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality g⟩
  have sq' : IsPullback A.isoSpec.inv (Spec.map g.appTop) g Y.isoSpec.inv :=
    .of_horiz_isIso ⟨by rw [Iso.inv_comp_eq, ← Category.assoc, sq.w, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]⟩
  exact (fixedModel P).of_isPullback sq
    (h Γ(Y, ⊤) Γ(A, ⊤) (P.of_isPullback sq' hp))

lemma fixedModel_top_affine {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [LocallyOfFinitePresentation g] : fixedModel ⊤ g := by
  refine fixedModel_affine ?_ g trivial
  intro R B _ _ _ _ _
  let p := Algebra.Presentation.ofFinitePresentation R B
  exact fixedModel_tensor (p.tensorModelOfHasCoeffsEquiv p.Core) trivial

lemma fixedModel_smooth_affine {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [Smooth g] : fixedModel @Smooth g := by
  refine fixedModel_affine ?_ g inferInstance
  intro R B _ _ _ _ hp
  have : Algebra.Smooth R B := RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hp)
  obtain ⟨R₀, B₀, _, _, h, _, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ R B
  have : Algebra.FiniteType ℤ R₀ := (R₀.fg_iff_finiteType).mp h
  exact fixedModel_tensor e.symm (HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance))

set_option backward.isDefEq.respectTransparency.types false in
instance : Spreads @Smooth := spreads_of_source (by
  intro _ _ _ _ _ _ _ _ _ _ hg hl hp _ _
  exact hg.spread_of_model (fun _ => inferInstance)
    (fixedModel_descendsWith (fixedModel_smooth_affine _)))

lemma fixedModel_etale_affine {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [Etale g] : fixedModel @Etale g := by
  refine fixedModel_affine ?_ g inferInstance
  intro R B _ _ _ _ hp
  have : Algebra.Etale R B := RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hp)
  obtain ⟨R₀, B₀, _, _, h, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ R B
  have : Algebra.FiniteType ℤ R₀ := (R₀.fg_iff_finiteType).mp h
  exact fixedModel_tensor e.symm (HasRingHomProperty.Spec_iff.mpr
    (RingHom.etale_algebraMap.mpr inferInstance))

set_option backward.isDefEq.respectTransparency.types false in
instance : Spreads @Etale := spreads_of_source (by
  intro _ _ _ _ _ _ _ _ _ _ hg hl hp _ _
  exact hg.spread_of_model (fun _ => inferInstance)
    (fixedModel_descendsWith (fixedModel_etale_affine _)))

lemma fixedModel_spec_closed (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.FinitePresentation R B] (h : Function.Surjective (algebraMap R B)) :
    fixedModel @IsClosedImmersion sp[R, B] := by
  -- Choose a finite presentation with no variables, to ensure
  -- surjectivity also on the model.
  let g := Algebra.Generators.ofSurjectiveAlgebraMap.{0} h
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (g.fg_ker_of_finitePresentation R B)
  let p := Algebra.Presentation.mk g s hs
  refine fixedModel_tensor (p.tensorModelOfHasCoeffsEquiv p.Core)
    (IsClosedImmersion.spec_of_surjective _ ?_)
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, rfl⟩ := MvPolynomial.C_surjective _ y
  exact ⟨a, rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma fixedModel_closed_affine {Y : Scheme.{u}} [IsAffine Y] (g : A ⟶ Y)
    [LocallyOfFinitePresentation g] [IsClosedImmersion g] :
    fixedModel @IsClosedImmersion g := by
  obtain ⟨_, h⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine g
  let := g.appTop.hom.toAlgebra
  have : Algebra.FinitePresentation Γ(Y, ⊤) Γ(A, ⊤) :=
    HasRingHomProperty.iff_of_isAffine.mp (inferInstance : LocallyOfFinitePresentation g)
  exact (fixedModel @IsClosedImmersion).of_isPullback
    (.of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality g⟩) (fixedModel_spec_closed _ _ h)

instance instSpreadsIsClosedImmersion : Spreads @IsClosedImmersion := spreads_of_target (by
  intro _ _ _ _ _ _ _ _ _ _ hg hl hp _
  exact hg.spread_of_model (fun _ => inferInstance)
    (fixedModel_descendsWith (fixedModel_closed_affine _)))

lemma basicFacts_of_approximation [Approximation.{u}] : BasicFacts.{u} := by
  constructor <;> infer_instance

end OAI.NumberTheory.Transcendence.Spread.Tower
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_Approximation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec _root_.OAI.NumberTheory.Transcendence.Spread.Tower.instGoodGammaOfStagesOfGood
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Descent of finitely presented schemes by binary gluing

We record the basic facts on gluing two schemes along an open
subscheme, using Mathlib's gluing theory. Then if `X = Y ∪ Z`
over the apex is fp as are its two opens, and both opens descend to
a finite stage, so does `X`: descend the common open and glue.

This yields descent of every fp scheme, by induction on the size
of an affine cover.
-/

section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

variable {U X Y Z W : Scheme.{u}}

/-- `Z` is covered by two opens with intersection `U`. -/
structure OpenPair (a : U ⟶ X) (b : U ⟶ Y) (j : X ⟶ Z) (k : Y ⟶ Z) : Prop where
  sq : IsPullback a b j k
  left : IsOpenImmersion j
  right : IsOpenImmersion k
  covers (z : Z) : z ∈ Set.range j ∨ z ∈ Set.range k

namespace OpenPair
variable {a : U ⟶ X} {b : U ⟶ Y} {j : X ⟶ Z} {k : Y ⟶ Z} (h : OpenPair a b j k)
include h

lemma flip : OpenPair b a k j :=
  ⟨h.sq.flip, h.right, h.left, fun z => (h.covers z).symm⟩

lemma open_a : IsOpenImmersion a :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.sq.flip h.right

@[implicit_reducible] def cover : Z.OpenCover where
  I₀ := Bool
  X := Bool.rec X Y
  f := Bool.rec j k
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z => (h.covers z).elim (fun hz => ⟨false, hz⟩) (fun hz => ⟨true, hz⟩), ?_⟩
    exact Bool.rec h.left h.right

lemma compatible {f : X ⟶ W} {g : Y ⟶ W} (e : a ≫ f = b ≫ g) :
    pullback.fst j k ≫ f = pullback.snd j k ≫ g := by
  obtain ⟨m, hm, hm'⟩ := h.sq.exists_lift _ _ (pullback.condition (f := j) (g := k))
  rw [← hm, ← hm', Category.assoc, Category.assoc, e]

omit h in
lemma compatible_self (j : X ⟶ Z) (hj : IsOpenImmersion j) (f : X ⟶ W) :
    pullback.fst j j ≫ f = pullback.snd j j ≫ f :=
  congrArg (· ≫ f) ((cancel_mono j).mp pullback.condition)

lemma pushout : IsPushout a b j k := by
  refine .mk' h.sq.w (fun _ _ _ e e' => h.cover.hom_ext _ _ (Bool.rec e e')) ?_
  intro T f g e
  let u : ∀ i, h.cover.X i ⟶ T := Bool.rec f g
  have hu (i i') : pullback.fst (h.cover.f i) (h.cover.f i') ≫ u i =
      pullback.snd _ _ ≫ u i' := by
    cases i <;> cases i'
    · exact compatible_self _ h.left f
    · exact h.compatible e
    · exact h.flip.compatible e.symm
    · exact compatible_self _ h.right g
  exact ⟨_, h.cover.ι_glueMorphisms u hu false, h.cover.ι_glueMorphisms u hu true⟩

lemma qc_left [QuasiCompact b] : QuasiCompact j := by
  have := h.left
  let : IsZariskiLocalAtTarget (@QuasiCompact.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  apply IsZariskiLocalAtTarget.of_openCover (P := @QuasiCompact) h.cover
  intro i; cases i
  · change QuasiCompact (pullback.snd j j)
    infer_instance
  · change QuasiCompact (pullback.snd j k)
    rw [← h.sq.isoPullback_inv_snd]
    infer_instance

lemma isCompact {s : Set Z} (hj : IsCompact (j ⁻¹' s)) (hk : IsCompact (k ⁻¹' s)) :
    IsCompact s := by
  have hu : Set.range j ∪ Set.range k = Set.univ := Set.eq_univ_of_forall h.covers
  have hv := (hj.image j.continuous).union (hk.image k.continuous)
  rwa [Set.image_preimage_eq_inter_range, Set.image_preimage_eq_inter_range,
    ← Set.inter_union_distrib_left, hu, Set.inter_univ] at hv

lemma compactSpace [CompactSpace X] [CompactSpace Y] : CompactSpace Z :=
  ⟨h.isCompact isCompact_univ isCompact_univ⟩

lemma quasiSeparatedSpace [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    [QuasiCompact a] [QuasiCompact b] : QuasiSeparatedSpace Z := by
  have := h.qc_left
  have := h.flip.qc_left
  refine ⟨fun A B ha hca hb hcb => ?_⟩
  have H {T : Scheme.{u}} [QuasiSeparatedSpace T] (u : T ⟶ Z) [QuasiCompact u] :
      IsCompact (u ⁻¹' (A ∩ B)) :=
    (QuasiCompact.isCompact_preimage _ ha hca).inter_of_isOpen
      (QuasiCompact.isCompact_preimage _ hb hcb) (ha.preimage u.continuous) (hb.preimage u.continuous)
  exact h.isCompact (H j) (H k)

lemma isFP [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace U]
    (f : Z ⟶ W) (hj : IsFP (j ≫ f)) (hk : IsFP (k ≫ f)) : IsFP f := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace (j ≫ f)).mp inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (k ≫ f)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (j ≫ f)
  have := quasiSeparatedSpace_of_quasiSeparated (k ≫ f)
  have := h.compactSpace
  have := h.quasiSeparatedSpace
  let : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  have : LocallyOfFinitePresentation f :=
    IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFinitePresentation) h.cover
      (Bool.rec hj.toLocallyOfFinitePresentation hk.toLocallyOfFinitePresentation)
  exact .mk

variable {U' X' Y' Z' W' : Scheme.{u}}
  {a' : U' ⟶ X'} {b' : U' ⟶ Y'} {j' : X' ⟶ Z'} {k' : Y' ⟶ Z'}
  {u : U' ⟶ U} {x : X' ⟶ X} {y : Y' ⟶ Y} {z : Z' ⟶ Z} {s : W' ⟶ W}

lemma pull (hj : IsPullback x j' j z) (hk : IsPullback y k' k z)
    (ha : IsPullback u a' a x) (hb : u ≫ b = b' ≫ y)
    (e : a' ≫ j' = b' ≫ k') :
    OpenPair a' b' j' k' where
  sq := by
    refine (IsPullback.of_right ?_ e.symm hk).flip
    rw [← hb, ← hj.w]
    exact ha.paste_horiz h.sq.flip
  left := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hj h.left
  right := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hk h.right
  covers t := by
    have e₁ := Scheme.image_preimage_eq_of_isPullback hj Set.univ
    have e₂ := Scheme.image_preimage_eq_of_isPullback hk Set.univ
    simp only [Set.preimage_univ, Set.image_univ] at e₁ e₂
    rw [e₁, e₂]
    exact h.covers _

lemma cartesian_glue (h' : OpenPair a' b' j' k') {f : Z ⟶ W} {f' : Z' ⟶ W'}
    (hj : IsPullback x (j' ≫ f') (j ≫ f) s)
    (hk : IsPullback y (k' ≫ f') (k ≫ f) s)
    (ha : IsPullback u a' a x) (hb : u ≫ b = b' ≫ y) :
    ∃ z, IsPullback z f' f s ∧ j' ≫ z = x ≫ j ∧ k' ≫ z = y ≫ k := by
  have sq := IsPullback.of_hasPullback f s
  obtain ⟨ι, ιl, ιr⟩ := sq.exists_lift (x ≫ j) _ ((Category.assoc ..).trans hj.w)
  obtain ⟨κ, κl, κr⟩ := sq.exists_lift (y ≫ k) _ ((Category.assoc ..).trans hk.w)
  have pair : OpenPair a' b' ι κ := by
    refine h.pull (.of_bot ?_ ιl.symm sq) (.of_bot ?_ κl.symm sq) ha hb ?_
    · rw [ιr]
      exact hj
    · rw [κr]
      exact hk
    · apply sq.hom_ext
      · rw [Category.assoc, ιl, Category.assoc, κl,
          ← Category.assoc, ← ha.w, Category.assoc, h.sq.w, ← Category.assoc, hb, Category.assoc]
      · rw [Category.assoc, ιr, Category.assoc, κr, h'.sq.w_assoc]
  let i := IsPushout.isoIsPushout _ _ h'.pushout pair.pushout
  have ej : j' ≫ i.hom = ι := IsPushout.inl_isoIsPushout_hom ..
  have ek : k' ≫ i.hom = κ := IsPushout.inr_isoIsPushout_hom ..
  have hi : IsPullback i.hom f' (pullback.snd f s) (𝟙 _) :=
    .of_horiz_isIso ⟨by
      rw [Category.comp_id]
      apply h'.pushout.hom_ext
      · rw [← Category.assoc, ej, ιr]
      · rw [← Category.assoc, ek, κr]⟩
  have hc := hi.paste_horiz sq
  rw [Category.id_comp] at hc
  exact ⟨_, hc, by rw [← Category.assoc, ej, ιl], by rw [← Category.assoc, ek, κl]⟩

omit h in
lemma of_pushout (a : U ⟶ X) (b : U ⟶ Y) [IsOpenImmersion a] [IsOpenImmersion b] :
    OpenPair a b (pushout.inl a b) (pushout.inr a b) := by
  have hj : IsOpenImmersion (pushout.inl a b) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))
  have hk : IsOpenImmersion (pushout.inr a b) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))
  refine ⟨IsOpenImmersion.isPullback _ _ _ _ pushout.condition.symm ?_, hj, hk, ?_⟩
  · ext y
    change pushout.inr a b y ∈ Set.range (pushout.inl a b) ↔ y ∈ Set.range b
    constructor
    · rintro ⟨x, e⟩
      obtain ⟨k, f, g, t, -, ht⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (span a b) (i := .left) (j := .right)).mp e
      cases g
      · cases f
      · exact ⟨t, ht⟩
    · rintro ⟨t, rfl⟩
      exact ⟨a t, by rw [← Scheme.Hom.comp_apply, pushout.condition, Scheme.Hom.comp_apply]⟩
  · intro z
    obtain ⟨i, t, e⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span a b) z
    rcases i with (_ | (_ | _))
    · rw [← colimit.w _ WalkingSpan.Hom.fst, Scheme.Hom.comp_apply] at e
      exact Or.inl ⟨_, e⟩
    · exact Or.inl ⟨_, e⟩
    · exact Or.inr ⟨_, e⟩

end OpenPair

namespace Tower

variable {I : Type u} [Preorder I] [OrderTop I] [Stages I]
  {S : Tower I} [S.Good]

omit [Stages I] [S.Good] in
lemma DescendsWith.comp_cartesian {T : Tower I} {f : X ⟶ T.obj ⊤} (hf : T.DescendsWith ⊤ f)
    {g : ∀ i, T.obj i ⟶ S.obj i} (hg : T.Cartesian S g) (hl : ∀ i, IsFP (g i)) :
    S.DescendsWith ⊤ (f ≫ g ⊤) :=
  hf.mono fun _ ⟨_, _, _, _, sq, _⟩ => ⟨_, _, _, inferInstance, sq.paste_vert (hg le_top), trivial⟩

lemma DescendsWith.precomp_open {f : Y ⟶ S.obj ⊤} (hf : S.DescendsWith ⊤ f)
    (a : X ⟶ Y) [IsOpenImmersion a] [CompactSpace X] :
    S.DescendsWith ⊤ (a ≫ f) := by
  obtain ⟨i, hi, hi'⟩ := hf.family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr
    (((descendsWith_open a).weaken (fun _ _ _ => trivial)).comp_cartesian hg hl)

lemma descendsWith_glue [CompactSpace U]
    {a : U ⟶ X} {b : U ⟶ Y} {j : X ⟶ Z} {k : Y ⟶ Z} (h : OpenPair a b j k)
    {f : Z ⟶ S.obj ⊤} (hj : S.DescendsWith ⊤ (j ≫ f)) (hk : S.DescendsWith ⊤ (k ≫ f)) :
    S.DescendsWith ⊤ f := by
  -- Descend U to get a cartesian family over a tail.
  have := h.open_a
  obtain ⟨i, hi, hi'⟩ := (hj.precomp_open a).family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e₀⟩ := hi' hi
  have ea : a ≫ j ≫ f = g ⊤ := (eq_of_heq e₀).symm
  have eb : b ≫ k ≫ f = g ⊤ := (h.sq.w_assoc f).symm.trans ea
  have := hg.good hl
  apply (DescendsWith.iff_after hi).mpr
  unfold DescendsWith
  -- Spread the two factorizations separately.
  filter_upwards [hg.spread_factorization (fun _ => inferInstance)
      ((DescendsWith.iff_after hi).mp hj) (Q := @IsOpenImmersion) h.open_a ea,
    hg.spread_factorization (fun _ => inferInstance)
      ((DescendsWith.iff_after hi).mp hk) (Q := @IsOpenImmersion) h.flip.open_a eb]
  rintro m ⟨_, f₁, a₁, x, e₁, hf₁, -, _, sq₁, sqa⟩ ⟨_, f₂, b₁, y, e₂, hf₂, -, _, sq₂, sqb⟩
  -- Glue at stage m by open pushout.
  have pair := OpenPair.of_pushout a₁ b₁
  obtain ⟨f₀, rfl, rfl⟩ := pair.pushout.exists_desc f₁ f₂ (e₁.trans e₂.symm)
  obtain ⟨_, sq, -⟩ := pair.cartesian_glue h sq₁ sq₂ sqa sqb.w
  exact ⟨_, _, _, pair.isFP _ hf₁ hf₂, sq, trivial⟩

omit [S.Good] in
lemma DescendsWith.isFP {P : MorphismProperty Scheme.{u}} {f : X ⟶ S.obj ⊤}
    (hf : S.DescendsWith P f) : IsFP f := by
  obtain ⟨_, _, _, _, _, sq, _⟩ := Filter.Eventually.exists hf
  exact MorphismProperty.of_isPullback (P := @IsFP) sq inferInstance

lemma DescendsWith.compactSpace {P : MorphismProperty Scheme.{u}} {f : X ⟶ S.obj ⊤}
    (hf : S.DescendsWith P f) : CompactSpace X := by
  have := hf.isFP
  exact QuasiCompact.compactSpace_of_compactSpace f

lemma descendsWith_sup [QuasiSeparatedSpace X] (f : X ⟶ S.obj ⊤)
    (V W : X.Opens) (hv : S.DescendsWith ⊤ (V.ι ≫ f)) (hw : S.DescendsWith ⊤ (W.ι ≫ f)) :
    S.DescendsWith ⊤ ((V ⊔ W).ι ≫ f) := by
  have e : V ≤ V ⊔ W := le_sup_left
  have e' : W ≤ V ⊔ W := le_sup_right
  let j := X.homOfLE e
  let k := X.homOfLE e'
  have pair : OpenPair (pullback.fst j k) (pullback.snd j k) (X.homOfLE e) (X.homOfLE e') := by
    refine ⟨.of_hasPullback _ _, inferInstance, inferInstance, ?_⟩
    intro z
    change z ∈ (X.homOfLE e).opensRange ∨ z ∈ (X.homOfLE e').opensRange
    rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
    exact z.2
  have := hv.compactSpace
  have := hw.compactSpace
  have := quasiSeparatedSpace_of_quasiSeparated (V ⊔ W).ι
  have := QuasiCompact.compactSpace_of_compactSpace
    (pullback.fst (X.homOfLE e) (X.homOfLE e'))
  exact descendsWith_glue pair
    (by rw [Scheme.homOfLE_ι_assoc]; exact hv)
    (by rw [Scheme.homOfLE_ι_assoc]; exact hw)

/-- Local criterion using the preimages of affine opens under a map. -/
lemma descendsWith_of_affineCover [QuasiSeparatedSpace X] [CompactSpace W]
    (f : X ⟶ S.obj ⊤) (g : X ⟶ W)
    (h : ∀ V : W.Opens, IsAffineOpen V → S.DescendsWith ⊤ ((g ⁻¹ᵁ V).ι ≫ f)) :
    S.DescendsWith ⊤ f := by
  have claim (V : W.Opens) (hc : IsCompact (V : Set W)) :
      S.DescendsWith ⊤ ((g ⁻¹ᵁ V).ι ≫ f) := by
    refine compact_open_induction_on V hc (h _ (isAffineOpen_bot _)) ?_
    intro U _ A hu
    rw [Scheme.Hom.preimage_sup]
    exact descendsWith_sup _ _ _ hu (h A A.2)
  have ht := claim ⊤ isCompact_univ
  rw [Scheme.Hom.preimage_top] at ht
  -- transfer along iso
  let i := X.topIso.hom
  have := ht.compactSpace
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (inv i)
  exact (IsIso.inv_hom_id_assoc i f) ▸ ht.precomp_open (inv i)

lemma descendsWith_affine_target [IsAffine (S.obj ⊤)]
    (f : X ⟶ S.obj ⊤) [IsFP f] : S.DescendsWith ⊤ f := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  apply descendsWith_of_affineCover f (𝟙 X)
  intro V hv
  have : IsAffine V := hv
  exact fixedModel_descendsWith (fixedModel_top_affine (V.ι ≫ f))

lemma descendsWith_factor [IsAffine Y] (a : X ⟶ Y) [IsFP a]
    {f : Y ⟶ S.obj ⊤} (hf : S.DescendsWith ⊤ f) :
    S.DescendsWith ⊤ (a ≫ f) := by
  obtain ⟨i, hi, hi'⟩ := hf.family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr ((descendsWith_affine_target a).comp_cartesian hg hl)

/-- Any finitely presented morphism up top descends. -/
lemma descendsWith_fp (f : X ⟶ S.obj ⊤) [IsFP f] :
    S.DescendsWith ⊤ f := by
  have := quasiSeparatedSpace_of_quasiSeparated f
  apply descendsWith_of_affineCover f f
  intro V hv
  have : IsAffine V := hv
  have : IsFP (f ∣_ V) := IsZariskiLocalAtTarget.restrict (P := @IsFP) inferInstance _
  rw [← (isPullback_morphismRestrict f V).w]
  exact descendsWith_factor _ ((descendsWith_open _).weaken (fun _ _ _ => trivial))

end Tower

theorem Approximation.assemblyStep : Approximation.{u} where
  descends := by
    intro _ _ _ _ _ _ _ f _
    exact (Tower.descendsWith_fp f).mono fun _ ⟨_, _, _, h, sq, _⟩ => ⟨_, _, _, h, sq⟩

@[instance] theorem BasicFacts.assemblyStep : BasicFacts.{u} :=
  @Tower.basicFacts_of_approximation Approximation.assemblyStep

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_SNC
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spreading out ideal sheaves and SNC

* Boolean logic of compatible constructible predicates on schemes
  in a tower; validity at the apex implies eventual validity.
* Approximation of finite type ideal sheaves, via approximation of
  finitely presented schemes.
* `Cartesian.spread_snc`: spread the relative strict normal crossings
  property by looking at closed strata.
* `SnPairSpread`.
-/

section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry Topology

namespace OAI.NumberTheory.Transcendence.Spread.Tower
universe u
variable {I : Type u} [Preorder I] {X Y : Tower I} {f : ∀ i, X.obj i ⟶ Y.obj i}

/-! ## Constructible logic -/

/-! ## Ideals -/
open Scheme.IdealSheafData

variable [OrderTop I] [Stages I]

lemma descendsWith_of_spreads [X.Good] (P : MorphismProperty Scheme.{u}) [Spreads P]
    {A : Scheme.{u}} {f : A ⟶ X.obj ⊤} [IsFP f] (hp : P f) :
    X.DescendsWith P f := by
  obtain ⟨i, hi, hi'⟩ := (descendsWith_fp f).family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr
    ((hg.spread P (fun _ => inferInstance) hp).mono
      fun _ h => ⟨_, _, _, hl _, hg le_top, h⟩)

/-! ## SNC -/

end OAI.NumberTheory.Transcendence.Spread.Tower

/-! ## Use on scopes -/
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_BC
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The base-change predicate for ringed site modules

A semilinear map exhibits pullback iff it does so on each point.
Here we use this pointwise condition to define `ModSh.Map.IsBC` and
deduce the universal property (`lift`, `liftMap`).

Whenever possible, it's helpful to use this predicate rather than
actual pullbacks. E.g. to base change a map, see `IsBC.baseChange`
or `IsBC.baseChangeMap`; to compare two models, see `IsBC.liftEquiv`.

See also `ModSh.Pull` for existence of pullbacks, `ModSh.Push` for
pushforwards.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh.Map

open Function

variable {X : Site} {Y : Site} {Z : Site}
  {R : RingSh X} {S : RingSh Y} {T : RingSh Z}
  {M : ModSh R} {M' : ModSh R}
  {N : ModSh S} {N' : ModSh S}
  {P : ModSh T}
  {f : Geom X Y} {g : Geom Y Z}
  {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {u : Map φ N M} {v : Map ψ P N}

lemma _root_.OAI.NumberTheory.Transcendence.RingSh.Map.isBC_toMod (φ : RingSh.Map f S R) :
    φ.toMod.IsBC :=
  fun p ↦ OAI.NumberTheory.Transcendence.IsBC.ringHom (φ p)

namespace IsBC

lemma lift_rawMap (hu : u.IsBC) (w : Map φ N M') (s : N.Raw) :
    (hu.lift w).rawMap (u.rawMap s) = w.rawMap s :=
  funext fun p ↦ hu.lift_apply w p _

lemma postcomp_lift (hu : u.IsBC) (w : Map φ N M') :
    u.postcomp (hu.lift w) = w :=
  Map.ext_raw (hu.lift_rawMap w)

lemma iff_lift_bijective (hu : u.IsBC) (w : Map φ N M') :
    w.IsBC ↔ ∀ p, Bijective (hu.lift w p) :=
  forall_congr' fun p ↦ (hu p).iff_lift_bijective _

def homEquiv (hu : u.IsBC) (M' : ModSh R) : M.Hom M' ≃ Map φ N M' where
  toFun := u.postcomp
  invFun := hu.lift
  left_inv w := hu.ext_hom (hu.lift_apply (u.postcomp w))
  right_inv := hu.postcomp_lift

end IsBC

end OAI.NumberTheory.Transcendence.ModSh.Map
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Linear
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constant scalars in the sheaf formalism

AbSh.Scalar, CxSh.Scalar (analogous to Cx.Scalar): action of a ring on the
sheaf, in particular on all sections, induced by stalk actions.

As usual, provide Scalar instances only for canonical actions, and take
care with ℤ. Use `def` with implicit_reducible for noncanonical actions.
In particular if you do provide an instance over a ring of sections,
make sure its action on sections agrees definitionally with the pointwise
one in case both exist (see Sheets.HasSMul in the ModSh library).

This file also handles semilinearity and the induced Cx.Scalar actions on
sections, and Scalar for associated sheaves of complexes with ScalarF.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {R : Site} {S : Site} {T : Site}
variable {K : Type*} {L : Type*} {M : Type*}

namespace Sheets

variable {A : S.pt → Type*}

variable {a : Sheets A} {D : S.pt → Type*} {d : Sheets D}

instance instHasScalarPtPullSheets (f : Geom R S) [∀ p, SMul K (A p)] [a.HasScalar K] :
    (f.pullSheets a).HasScalar K where
  map r := f.pull_map (a.map_scalar r)

end Sheets

namespace AbSh

end AbSh

namespace CxSh

end CxSh


end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct image

For a geometric morphism `f`, `f.pushSheets a` on `f.Push a`.
Elements are represented by sections over inverse images of charts.
We give operations, adjunction, additivity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site}

namespace Geom

universe u v w

variable {S : Site.{u}} {T : Site.{v}} (f : Geom S T)
variable {A : S.pt → Type w} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}

variable {U V : T.Obj} {p : S.pt} {q : T.pt}

lemma pushGerm_eq (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x s = f.pushGerm x t ↔
      ∃ (V : T.Obj) (y : T.ptOver V q) (i : V ⟶ U), T.map i q y = x ∧
        s.comp (f.overHom i) = t.comp (f.overHom i) :=
  T.germ_eq (f.pushSetsPre a) x s t

end Geom

namespace Geom

variable (f : Geom S T)
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {p : S.pt} {q : T.pt}

section

variable [∀ p, AddCommGroup (A p)]

variable [ha : a.Additive]

variable {D : T.pt → Type*} {d : Sheets D}

variable {K : Type*} [Ring K] [∀ p, Module K (A p)] [a.HasScalar K]

instance instHasScalarPushPushSheets : (f.pushSheets a).HasScalar K where
  map r := T.assoc_map (f.pushSetsPre a)
    (fun U (s : (f.over U).Hom a) => f.pushGerm_good (r • s))

end

instance scalarPushAb {K : Type*} [Ring K] (A : AbSh S) [A.Scalar K] :
    (f.pushAb A).Scalar K where
  inst q := (inferInstance : Module K (f.Push A.sheets q))
  map r := (f.pushSheets A.sheets).map_scalar r

def counitAb (A : AbSh S) : (f.pullAb (f.pushAb A)).Hom A where
  app p := f.counitAdd p
  map := (f.counit A.sheets).map

end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_IsPush
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Detecting pushforwards

A map `u : f⁻¹B → A` exhibits `B` as `f_* A` iff its transpose is
bijective on stalks. Tests on chart sections, universal property, and
composition for this condition (`Geom.IsPush`). This file doesn't require
any additive structure; later used also for modules.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {Z : Site}

namespace Sheets.Hom

variable {A : X.pt → Type*} {B : X.pt → Type*} {D : X.pt → Type*}
  {a : Sheets A} {b : Sheets B} (g : a.Hom b)

lemma precomp_bijective (h : ∀ p, Bijective (g p)) (d : Sheets D) :
    Bijective (fun u : b.Hom d ↦ u.comp g) := by
  let e p := Equiv.ofBijective (g p) (h p)
  let k : b.Hom a := ⟨fun p ↦ (e p).symm, fun _ _ hs ↦
    g.map.reflect (fun p ↦ (h p).injective)
      (hs.congr fun p _ ↦ ((e p).apply_symm_apply _).symm)⟩
  exact (show b.Hom d ≃ a.Hom d from {
    toFun u := u.comp g
    invFun u := u.comp k
    left_inv u := by ext p x; exact congrArg (u p) ((e p).apply_symm_apply x)
    right_inv u := by ext p x; exact congrArg (u p) ((e p).symm_apply_apply x)
  }).bijective

end Sheets.Hom

namespace Geom

variable (f : Geom X Y)
  {A : X.pt → Type*} {B : Y.pt → Type*} {C : Z.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
  {D : Y.pt → Type*} {d : Sheets D}

variable {f} {u : (f.pullSheets b).Hom a}

lemma IsPush.bijective_over (hu : f.IsPush u)
    {E : X.pt → Type*} {e : Sheets E}
    (k : e.Hom (f.pullSheets d)) (hk : ∀ p, Bijective (k p)) :
    Bijective (fun v : d.Hom b ↦ u.comp ((f.pullHom v).comp k)) :=
  (k.precomp_bijective hk _).comp (hu.bijective d)

end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_IsPushTop
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stalks of pushforwards along embeddings

For a geometric map `f` between spaces, if `u` exhibits `b` as
the pushforward of `a`, the stalks of `b` vanish (are terminal) outside
the closure of the image, and at a point with pullback neighborhood
basis, `u` induces an isomorphism on stalks.

For closed embeddings these conditions characterize pushforwards.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Geom

open Function Topology TopologicalSpace Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : Geom (TopSite X) (TopSite Y))
  {A : X → Type*} {B : Y → Type*}
  {a : Sheets (S := TopSite X) A} {b : Sheets (S := TopSite Y) B}

abbrev invOpen (V : Opens Y) : Opens X :=
  Opens.comap ⟨f, f.continuous⟩ V

/-- The map induced by `u` on sections over opens of Y. -/
def topSec (u : (f.pullSheets b).Hom a) (V : Opens Y) :
    b.Sec V → a.Sec (f.invOpen V) := fun s ↦
  (u.comp (f.pullSec s)).comp
    ⟨fun _ z ↦ z, fun _ _ _ ↦ TopSite.over_good ..⟩

end OAI.NumberTheory.Transcendence.Geom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_Multi
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_global _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_global _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multilinear operations on sheaves

We define `ModSh.Multi` and `ModSh.Alt` bundling multilinear (resp. alternating)
operations. We also show `Site.G` preserves such operations on pointwise modules;
this enables constructing tensor powers and exterior powers via coactions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {ι : Type*} [Finite ι]

namespace Site.G

variable {A : ι → X.pt → Type*} {p : X.pt}

lemma bundle_update [DecidableEq ι] (x : ∀ i, G (A i) p) (i : ι) (y : G (A i) p) :
    bundle (Function.update x i y) =
      map₂ (fun _ v => Function.update v i) (bundle x) y := by
  rw [← bundle_split (map₂ ..)]
  congr 1
  rw [← split_bundle x, bundle_split]
  induction bundle x, y using inductionOn₂
  funext j
  by_cases e : j = i
  · subst j; simp [split]
  · simp [split, e]

variable {R : X.pt → Type*} [∀ q, Semiring (R q)]
  {C : X.pt → Type*} [∀ q, AddCommMonoid (C q)] [∀ q, Module (R q) (C q)]

section

variable [∀ i q, AddCommMonoid (A i q)] [∀ i q, Module (R q) (A i q)]
  (f : ∀ q, MultilinearMap (R q) (fun i ↦ A i q) (C q))

def mapMulti : MultilinearMap (G R p) (fun i ↦ G (A i) p) (G C p) where
  toFun x := map (fun q ↦ f q) (bundle x)
  map_update_add' x i y z := by
    simp only [bundle_update]
    induction bundle x, y, z using inductionOn₃
    simp [← germ_add, MultilinearMap.map_update_add]
  map_update_smul' x i c y := by
    simp only [bundle_update]
    induction bundle x, c, y using inductionOn₃
    simp [← germ_smul, MultilinearMap.map_update_smul]

end

variable {B : X.pt → Type*} [∀ q, AddCommMonoid (B q)] [∀ q, Module (R q) (B q)]
  (g : ∀ q, B q [⋀^ι]→ₗ[R q] C q)

def mapAlt : G B p [⋀^ι]→ₗ[G R p] G C p where
  toMultilinearMap := mapMulti (A := fun _ ↦ B) (fun q ↦ (g q).toMultilinearMap)
  map_eq_zero_of_eq' x i j h ne := by
    let b := bundle (B := fun _ ↦ B) x
    have e : Pred (fun _ y ↦ y i = y j) b := by
      rw [pred_eq_iff]
      change b.split i = b.split j
      simpa [b]
    have d := (pred_eq_iff (fun q ↦ g q) (fun _ _ ↦ 0) b).mp
      (e.mono fun q y he ↦ (g q).map_eq_zero_of_eq y he ne)
    change map (fun q ↦ g q) b = 0
    rw [d]
    induction b using inductionOn
    simp [germ_zero]

end Site.G

namespace ModSh

open Site (G)

variable {R : RingSh X}

lemma coact_pi (M : ι → ModSh R) (p : X.pt) (x : ∀ i, M i p) :
    (pi M).coact p x = G.bundle fun i ↦ (M i).coact p (x i) := by
  rw [← G.bundle_split ((pi M).coact p x)]
  congr 1
  funext i
  exact ((proj M i).good.coact p x).symm

@[ext] structure Multi (M : ι → ModSh R) (N : ModSh R) where
  stalk (p : X.pt) : MultilinearMap (R p) (fun i ↦ M i p) (N p)
  good : (pi M).sheets.Map N.sheets (fun p ↦ stalk p)

@[ext] structure Alt (M : ModSh R) (N : ModSh R) (ι : Type*) [Finite ι] where
  stalk (p : X.pt) : M p [⋀^ι]→ₗ[R p] N p
  good : (pi (fun _ : ι ↦ M)).sheets.Map N.sheets (fun p ↦ stalk p)

variable {M : ι → ModSh R} {N : ModSh R}

namespace Multi

instance instCoeFunForallMultilinearMapStalkStalk : CoeFun (Multi M N) (fun _ ↦ ∀ p, MultilinearMap (R p) (fun i ↦ M i p) (N p)) :=
  ⟨stalk⟩

variable (f : Multi M N)

variable {M' : ι → ModSh R} {N' : ModSh R}

def precomp (g : ∀ i, (M' i).Hom (M i)) : Multi M' N where
  stalk p := (f p).compLinearMap (fun i ↦ g i p)
  good := f.good.comp (Hom.piMap g).good

def postcomp (g : N.Hom N') : Multi M N' where
  stalk p := (g p).compMultilinearMap (f p)
  good := g.good.comp f.good

@[simp] lemma precomp_stalk (g : ∀ i, (M' i).Hom (M i)) (p : X.pt) :
    f.precomp g p = (f p).compLinearMap (fun i ↦ g i p) := rfl

@[simp] lemma postcomp_stalk (g : N.Hom N') (p : X.pt) :
    f.postcomp g p = (g p).compMultilinearMap (f p) := rfl

section

variable {D : X.pt → Type*} (d : Sheets D)

omit [Finite ι] in
lemma over_update [DecidableEq ι] (s : ∀ i, (M i).Over d) (i : ι) (y : (M i).Over d)
    (p : X.pt) (x : D p) :
    (fun j ↦ Function.update s i y j p x) =
      Function.update (fun j ↦ s j p x) i (y p x) :=
  funext (Function.apply_update (fun j (z : (M j).Over d) ↦ z p x) s i y)
def «over» : MultilinearMap (R.Over d) (fun i ↦ (M i).Over d) (N.Over d) where
  toFun s := ⟨fun p x ↦ f p (fun i ↦ s i p x),
    fun _ _ h ↦ f.good (fun i ↦ (s i).map h)⟩
  map_update_add' s i y z := by
    ext p x
    simp [over_update, MultilinearMap.map_update_add]
  map_update_smul' s i c y := by
    ext p x
    simp [over_update, MultilinearMap.map_update_smul]

def sections : MultilinearMap R.Sections (fun i ↦ (M i).Sections) N.Sections :=
  f.over _

def sec (U : X.Obj) : MultilinearMap (R.Sec U) (fun i ↦ (M i).Sec U) (N.Sec U) :=
  f.over _

@[simp] lemma over_apply (s : ∀ i, (M i).Over d) (p : X.pt) (x : D p) :
    f.over d s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sections_apply (s : ∀ i, (M i).Sections) (p : X.pt) (x : Unit) :
    f.sections s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sec_apply (U : X.Obj) (s : ∀ i, (M i).Sec U) (p : X.pt) (x : X.ptOver U p) :
    f.sec U s p x = f p (fun i ↦ s i p x) := rfl

end

end Multi

namespace Alt

variable {L : ModSh R}

instance instCoeFunForallAlternatingMapStalkStalk : CoeFun (Alt L N ι) (fun _ ↦ ∀ p, L p [⋀^ι]→ₗ[R p] N p) := ⟨stalk⟩

variable (f : Alt L N ι)

def toMulti : Multi (fun _ : ι ↦ L) N where
  stalk p := (f p).toMultilinearMap
  good := f.good

@[simp] lemma toMulti_stalk (p : X.pt) : f.toMulti p = (f p).toMultilinearMap := rfl

variable {L' : ModSh R} {N' : ModSh R}

def precomp (g : L'.Hom L) : Alt L' N ι where
  stalk p := (f p).compLinearMap (g p)
  good := (f.toMulti.precomp (fun _ ↦ g)).good

def postcomp (g : N.Hom N') : Alt L N' ι where
  stalk p := (g p).compAlternatingMap (f p)
  good := g.good.comp f.good

@[simp] lemma precomp_stalk (g : L'.Hom L) (p : X.pt) :
    f.precomp g p = (f p).compLinearMap (g p) := rfl

@[simp] lemma postcomp_stalk (g : N.Hom N') (p : X.pt) :
    f.postcomp g p = (g p).compAlternatingMap (f p) := rfl

variable {D : X.pt → Type*} (d : Sheets D)

def «over» : L.Over d [⋀^ι]→ₗ[R.Over d] N.Over d where
  toMultilinearMap := f.toMulti.over d
  map_eq_zero_of_eq' s i j h ne := by
    ext p x
    exact (f p).map_eq_zero_of_eq (fun k ↦ s k p x) (by rw [h]) ne

def sections : L.Sections [⋀^ι]→ₗ[R.Sections] N.Sections :=
  f.over _

def sec (U : X.Obj) : L.Sec U [⋀^ι]→ₗ[R.Sec U] N.Sec U :=
  f.over _

@[simp] lemma over_apply (s : ι → L.Over d) (p : X.pt) (x : D p) :
    f.over d s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sections_apply (s : ι → L.Sections) (p : X.pt) (x : Unit) :
    f.sections s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sec_apply (U : X.Obj) (s : ι → L.Sec U) (p : X.pt) (x : X.ptOver U p) :
    f.sec U s p x = f p (fun i ↦ s i p x) := rfl

end Alt

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_Pull
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pullback modules

We show existence of `IsBC` maps using the coaction construction.
In fact there is a module sheaf structure on *any* family of
base-changed modules. We get in particular `φ.pullMod N`, with
`φ.unitMod N` the `IsBC` map.

This also gives the converse universal property result: a universal
map is `IsBC`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function Site

universe u v w

namespace RingSh.Map

variable {X : Site} {Y : Site}
  {R : RingSh X} {S : RingSh Y}
  {f : Geom X Y}

variable (φ : Map f S R)

variable {N : ModSh S} {N' : ModSh S}

lemma pullHom_unitMod (u : N.Hom N') (p : X.pt) (x : N (f p)) :
    φ.pullHom u p (φ.unitMod N p x) = φ.unitMod N' p (u (f p) x) :=
  (φ.isBC_unitMod N).baseChange_apply _ _ p x

end RingSh.Map

namespace ModSh.Map

variable {X : Site} {Y : Site} {R : RingSh X} {S : RingSh Y}
  {M : ModSh R} {N : ModSh S} {f : Geom X Y}
  {φ : RingSh.Map f S R}
  (u : Map φ N M)

def fromPull : (φ.pullMod N).Hom M :=
  (φ.isBC_unitMod N).lift u

lemma fromPull_unitMod (p : X.pt) (x : N (f p)) :
    u.fromPull p (φ.unitMod N p x) = u p x :=
  (φ.isBC_unitMod N).lift_apply u p x

lemma isBC_iff_bijective_fromPull :
    u.IsBC ↔ ∀ p, Bijective (u.fromPull p) :=
  (φ.isBC_unitMod N).iff_lift_bijective u

end ModSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_ModSh_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct images of rings and modules

The direct image functor lifts to rings and modules. Rather than
working with a chosen model of direct image, it's often helpful to use
`ModSh.Map.IsPush` or `RingSh.Map.IsPush`, i.e. that the underlying sheaf
map exhibits the direct image. These have the expected universal property;
in particular, this gives the adjunction between pullback and pushforward
of modules along a morphism of ringed sites (pullback treated separately).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {Z : Site}
  {f : Geom X Y} {g : Geom Y Z}
  {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}

namespace ModSh.Map

variable {u : Map φ N M}

variable {N' : ModSh S}

def IsPush.homEquiv (h : u.IsPush) (N' : ModSh S) : N'.Hom N ≃ Map φ N' M where
  toFun := u.precomp
  invFun := h.lift
  left_inv v := h.ext_hom (h.lift_apply (u.precomp v))
  right_inv w := by ext; exact h.lift_apply ..

lemma IsPush.bijective_over (h : u.IsPush)
    {D : Y.pt → Type*} {d : Sheets D} {E : X.pt → Type*} {e : Sheets E}
    (k : e.Hom (f.pullSheets d)) (hk : ∀ p, Bijective (k p)) :
    Bijective (u.over k) :=
  h.toSheets.bijective_over k hk

lemma IsPush.bijective_sections (h : u.IsPush) : Bijective u.sections := by
  apply h.bijective_over
  exact fun _ ↦ bijective_id

end ModSh.Map

/-! ## Construction -/

namespace ModSh.Map

variable (u : Map φ N M)

/-- Adjunct module map. -/
def transpose : N.Hom (φ.pushMod M) :=
  (φ.isPush_counitMod M).lift u

lemma counitMod_transpose (p : X.pt) (x : N (f p)) :
    φ.counitMod M p (u.transpose (f p) x) = u p x :=
  (φ.isPush_counitMod M).lift_apply u p x

end ModSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_LineBC
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.comp_lineMap _root_.AlgebraicGeometry.Scheme.Hom.id_lineMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundle pullback is base change of modules
-/

section

namespace OAI.NumberTheory.Transcendence

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
variable {f : C(X, Y)} (φ : RingSh.Map (TopSite.map f) S R)

theorem RingSh.Map.isBC_mapLine (L : LineBundle S) :
    (φ.mapLine L).IsBC := φ.isBC_toMod

namespace RingSh.Map

variable {L : LineBundle S} {L' : LineBundle R}

@[expose] def mapLineOfEq (h : φ.lineMap L = L') :
    ModSh.Map φ L.toMod L'.toMod where
  stalk := (φ.mapLine L).stalk
  good := by subst h; exact (φ.mapLine L).good

@[simp] theorem mapLineOfEq_stalk_apply (h : φ.lineMap L = L') (x : X) (a : S (f x)) :
    φ.mapLineOfEq h x a = φ x a := rfl

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_LineScheme
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on schemes

Use `L : X.Line`. All the `OAI.NumberTheory.Transcendence.LineBundle` API applies.
In particular, `L.RegAt x s`, `L.RegOn U s`, `L.Reg s` predicate
regularity of `s : X.Raw` as a section of `L`.

* `f.lineMap` is pullback, affine or otherwise; `h.pull` on proofs of regularity.
* `L.Isomorphic M` means `∃ u : X.Rawˣ, X.principalLine u * L = M`;
  multiplication by such a `u` is the isomorphism from `L` to `M`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry

variable {X Y Z : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable (f : X ⟶ Y) {L M : Y.Line} {s : Y.Raw} {U : Set Y}

variable [IsOpenImmersion f]

theorem regAt_pull_iff (x : X) :
    (f.lineMap L).RegAt x (f.rawMap s) ↔ L.RegAt (f x) s := by
  obtain ⟨u, hu⟩ : ∃ u : Y.Rawˣ, L.RegAt (f x) u.val := L.exists_frame (f x)
  have hv : (f.lineMap L).RegAt x (Units.map f.rawMap.toMonoidHom u).val := hu.pull f x
  rw [hv.frame_iff', hu.frame_iff', ← map_inv, ← f.regAt_rawMap_iff, map_mul]
  rfl

theorem reg_pull_iff :
    (f.lineMap L).Reg (f.rawMap s) ↔ L.RegOn (Set.range f) s := by
  simp [Reg, RegOn, regAt_pull_iff]

end

variable {L M : X.Line}

theorem reg_pull_ι {s : X.Raw} (U : X.Opens) :
    (U.ι.lineMap L).Reg (U.ι.rawMap s) ↔ L.RegOn U s := by
  rw [reg_pull_iff, U.range_ι]

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_HFinite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite cohomology of complexes

* `Cx.IsHFinite`, with stability properties including LES over Noetherian rings.
* `Cx.MapDevissage` abstracts stability properties of finiteness or
  base change, for reducing to terms or cohomology sheaves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace Cx

/-- Cohomology finite, with finite support. -/
structure IsHFinite (R : Type*) [CommRing R] (X : Cx) [X.Scalar R] : Prop where
  below : X.HBoundedBelow
  above : X.HBoundedAbove
  finite (i : ℤ) : Module.Finite R (X.H i)

variable {R : Type*} [CommRing R]
variable {X : Cx} {Y : Cx} {Z : Cx} [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

lemma IsHFinite.cofinite (h : X.IsHFinite R) :
    ∀ᶠ i in Filter.cofinite, Subsingleton (X.H i) := by
  obtain ⟨a,ha⟩ := h.below
  obtain ⟨b,hb⟩ := h.above
  apply (Set.finite_Icc a b).subset
  intro i hi
  exact ⟨le_of_not_gt (fun e => hi (ha i e)), le_of_not_gt (fun e => hi (hb i e))⟩

lemma isHFinite_of_cofinite (h : ∀ᶠ i in cofinite, Subsingleton (X.H i))
    (hf : ∀ i, Module.Finite R (X.H i)) : X.IsHFinite R := by
  change Set.Finite {i | ¬Subsingleton (X.H i)} at h
  obtain ⟨a,ha⟩ := h.bddBelow
  obtain ⟨b,hb⟩ := h.bddAbove
  exact ⟨⟨a,fun i hi => of_not_not fun e => hi.not_ge (ha e)⟩,
    ⟨b,fun i hi => of_not_not fun e => hi.not_ge (hb e)⟩,hf⟩

namespace IsHFinite

lemma of_surjective (h : X.IsHFinite R) (j : ℤ → ℤ) (hj : Injective j)
    (f : ∀ i, X.H (j i) →ₗ[R] Y.H i) (hf : ∀ i, Surjective (f i)) :
    Y.IsHFinite R :=
  isHFinite_of_cofinite
    ((hj.tendsto_cofinite.eventually h.cofinite).mono fun i hi =>
      have := hi; (hf i).subsingleton)
    (fun i => have := h.finite (j i); Module.Finite.of_surjective _ (hf i))

end IsHFinite

/-! ### Exact sequences -/

variable [IsNoetherianRing R]

lemma finite_middle {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (ex : Exact f g)
    (hA : Module.Finite R A) (hC : Module.Finite R C) : Module.Finite R B := by
  refine Module.Finite.of_exact (f := f) ?_ g.surjective_rangeRestrict
  intro b
  exact (Subtype.ext_iff).trans (ex b)

end Cx
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Scalar
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actions on sheaves and scalars

* Use `M.ab` for the underlying abelian sheaf of a module. If
  `α : A →+* R.Sections`, do `letI := M.scalar α` for action of `A`
  on `M.ab`. This is for use with the Scalar API for `AbSh` and `CxSh`.
  For just a module structure on `M.Sections` prefer
  `letI := Module.compHom M.Sections α`; it's defeq to the action on
  `M.ab.Sections` via Scalar. Don't expect synthesis of `A`-module structure
  to work through different presentations; for example,
  `letI := M.scalar α` gives one on `M.ab.Sections`, but it might not be
  inferred on `M.Sections`. Likewise `R.Sections` acts on `M.Sections`
  but that action might not be inferred on `M.ab.Sections`.
* Module structure on an abelian sheaf: `F.Action R`. For example, if
  `F` is defeq `M.ab`, use `M.action`. Compatibility with a scalar
  structure: `Compat`. For maps: `IsMap`; for pullbacks: `IsPull`.
* Scalars on schemes: `f.spSections` for `f : X ⟶ Sp A`,
  and `spSec`, `spStalk`, all using `spCoord`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

variable {S T : Site}
variable {R : RingSh S} {P : RingSh T}
variable {A B : Type*} [CommRing A] [CommRing B]

/-! ### Scalars through global sections -/

namespace RingSh

variable {D : S.pt → Type*} {d : Sheets D}

namespace Map
variable {f : Geom T S}

variable {φ : RingSh.Map f R P} {σ : A →+* B} {α : A →+* R.Sections} {β : B →+* P.Sections}

lemma LiesOver.sections (h : φ.LiesOver σ α β) (a : A) :
    φ.sections (α a) = β (σ a) := DFunLike.congr_fun h a

lemma LiesOver.stalk (h : φ.LiesOver σ α β) (p : T.pt) (a : A) :
    φ p (α a (f p) ()) = β (σ a) p () :=
  congrArg (fun s : P.Sections => s p ()) (h.sections a)

end Map
end RingSh

/-! ### Module structure on a given abelian sheaf -/

end OAI.NumberTheory.Transcendence

/-! ### Scalars on schemes -/

open OAI.NumberTheory.Transcendence CategoryTheory
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_SectionsBC
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instTopologicalSpaceTotal _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Base change on sections

* `ModSh.Map.isBC_app_affine`: base change on modules of sections
  over affine opens, for arbitrary base change of affine base.
* `ModSh.Map.isBC_app_flat`, `ModSh.Map.isBC_sections_flat`: flat
  base change for sections of a quasi-coherent module over qcqs.
* `ModSh.FlatOver`, including flatness of sections over affine opens.
* `QC.mv_binary`: induction on a qcqs open.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory AlgebraicGeometry

variable {A B : Type} [CommRing A] [CommRing B]

/-! ### The first part of Mayer–Vietoris -/

lemma Sheets.glue_two {T : Type} [TopologicalSpace T] {F : T → Type*} [∀ x, Zero (F x)]
    {a : TopSheets F} {U V : Opens T} (s : a.Sec U) (t : a.Sec V)
    (h : ∀ x (hx : x ∈ U) (hy : x ∈ V), s x ⟨hx⟩ = t x ⟨hy⟩) :
    ∃ w : a.Sec (U ⊔ V), w.res (homOfLE le_sup_left) = s ∧ w.res (homOfLE le_sup_right) = t := by
  classical
  let r (x : T) := if x ∈ U then s.extend x else t.extend x
  have hs (x : T) (hx : x ∈ U) : r x = s.extend x := ite_eq_left hx
  have ht (x : T) (hx : x ∈ V) : r x = t.extend x := by
    by_cases hx' : x ∈ U
    · rw [hs x hx', s.extend_of_mem hx', t.extend_of_mem hx]; exact h x _ _
    exact ite_eq_right hx'
  have hr : a.RegOn ((U ⊔ V : Opens T) : Set T) r := by
    rintro x (hx | hx)
    · exact (s.regOn_extend hx).congr ((U.isOpen.eventually_mem hx).mono
        fun y hy => (hs y hy).symm)
    · exact (t.regOn_extend hx).congr ((V.isOpen.eventually_mem hx).mono
        fun y hy => (ht y hy).symm)
  refine ⟨a.mkSec _ hr.good, ?_, ?_⟩
  · ext x hx; exact (hs x hx.down).trans (s.extend_of_mem hx.down)
  · ext x hx; exact (ht x hx.down).trans (t.extend_of_mem hx.down)

namespace QC.MV

variable {T : Type} [TopologicalSpace T] (F : AbSh (TopSite T))
variable (A) [F.Scalar A]

def restr {V U : Opens T} (e : V ≤ U) : F.Sec U →ₗ[A] F.Sec V where
  toFun s := s.res (homOfLE e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def glue (U V : Opens T) : F.Sec (U ⊔ V) →ₗ[A] F.Sec U × F.Sec V :=
  (restr A F le_sup_left).prod (restr A F le_sup_right)

def diff (U V : Opens T) : F.Sec U × F.Sec V →ₗ[A] F.Sec (U ⊓ V) :=
  (restr A F inf_le_left).comp (LinearMap.fst ..) -
  (restr A F inf_le_right).comp (LinearMap.snd ..)

/-- Sections on `⊤`. -/
def all : F.Sections ≃ₗ[A] F.Sec ⊤ where
  toFun s := F.sheets.mkSec _ (s.isGlobal _)
  invFun s := F.sheets.mkGlobal (fun x => s x ⟨trivial⟩)
    (Sheets.global_of_regAt fun _ =>
      (s.regOn_extend trivial).congr (Eventually.of_forall fun _ => s.extend_of_mem trivial))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end QC.MV

/-! ### Base change on sections -/

/-! ### Relative flatness -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Geom
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Blowup moves

Produce moves from geometric blowups, at any point over
a smooth point where the center is neat.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData AffineSpace

variable {X Y : Scheme.{0}} {π : X ⟶ Sp k} {p : Y ⟶ X}
  {I : X.IdealSheafData} {y : Y}

omit [CharZero k] in
lemma substitution (b : I.IsBlowup p) (fg : FGAt (p y) I.stalk)
    {ι κ : Type} [Finite ι] [Finite κ] {z : ι → X.Os (p y)} {w : κ → X.Os (p y)}
    (hc : π.Coord (p y) (Sum.elim z w)) (hi : gen z = I.stalk (p y)) :
    ∃ (i : ι) (v : ι → Y.Os y),
      (p ≫ π).Coord y (Sum.elim v (p.mapOs y ∘ w)) ∧
      van (v i) = (I.stalk (p y)).map (p.mapOs y) ∧
      p.mapOs y (z i) = v i ∧
      ∀ j, j ≠ i → p.mapOs y (z j) = v i * v j := by
  let S : Set (ι ⊕ κ) := Set.range Sum.inl
  have eq : Set.range (fun i : S => Sum.elim z w i.val) = Set.range z := by
    change Set.range (Sum.elim z w ∘ (Subtype.val : S → _)) = _
    rw [Set.range_comp, Subtype.range_val]
    exact (Set.range_comp (Sum.elim z w) Sum.inl).symm
  obtain ⟨_, ⟨i, rfl⟩, u, e, hu, ee⟩ := b.exists_coord y fg hc
    (C := S) (by rw [eq, ← hi]; rfl)
  rw [stalk_comap] at ee
  refine ⟨i, u ∘ Sum.inl, ?_, ee.symm, ?_, fun j hj => ?_⟩
  · convert hu using 1
    all_goals try with_reducible_and_instances rfl
    ext (j | j)
    · rfl
    simpa [blowCoords, S] using congrFun e.symm (.inr j)
  · simpa [blowCoords_self] using congrFun e.symm (.inl i)
  · simpa [blowCoords, S, hj] using congrFun e.symm (.inl j)

lemma passive_smooth (b : I.IsBlowup p) (e : I.stalk (p y) = ⊤) : p.SmoothAt y :=
  (b.etaleAt (by rwa [mem_support_iff_stalk_ne_top, not_ne_iff])).smoothAt

def blowMove {π' : Y ⟶ Sp k}
    (hx : π.SmoothAt (p y)) (hy : π'.SmoothAt y) (e : p ≫ π = π')
    (b : I.IsBlowup p) (fg : FGAt (p y) I.stalk)
    (hc : Neat (P := site hx) (I.stalk (p y))) :
    Move (site hx) (site hy) where
  C := I.stalk (p y)
  φ := p.mapOs y
  neat := hc
  scalar := by subst π'; exact site_scalar ..
  passive h _ _ _ hz := by subst π'; exact Hom.Coord.precomp hz (passive_smooth b h)
  isLocal _ := inferInstanceAs (IsLocalHom (p.mapOs y))
  changeCoord _ _ _ _ _ _ _ hz := by subst π'; exact substitution b fg hz

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Scene
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scenes and steps

A scene is a smooth qc scheme over the ground field
equipped with a border, given by wall ideal sheaves.
A step between scenes is a blowup with a center suited
to the border, appending a new label.
It induces moves between places and preserves dimension.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scene k} {A : Finset ℕ} {C : X.X.IdealSheafData}

namespace Scene

variable (X)

variable {X}

variable {Z : Scheme.{0}} {f : Z ⟶ X.X} {π : Z ⟶ Sp k}

def Center.move (h : X.Center A C)
    (b : C.IsBlowup f) (e : f ≫ X.π = π) [Smooth π] (z : Z) :
    Move (X.place (f z)) (site (π.smoothAt z)) :=
  blowMove _ _ e b (C.fg.fgAt _) (h (f z)).neat

end Scene

structure Step (X Y : Scene k) where
  C : X.X.IdealSheafData
  A : Finset ℕ
  center : X.Center A C
  f : Y.X ⟶ X.X
  «over» : f ≫ X.π = Y.π
  blow : C.IsBlowup f
  next : Y.n = X.n + 1
  walls : Y.wall = X.newWall A C f

namespace Step

variable (s : Step X Y)

def move (y : Y.X) : Move (X.place (s.f y)) (Y.place y) :=
  s.center.move s.blow s.over y

instance instIsLocalHomAPlaceCoeContinuousMapCarrierCarrierCommRingCatXHomTopCatBaseFRingHomφMove (y : Y.X) : IsLocalHom (s.move y).φ :=
  inferInstanceAs (IsLocalHom (s.f.mapOs y))

end Step

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Family
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Families of similar problems

On each scene we work with a family, a collection of local problems
at each point. For validity we require similarity, and only a mild
coherence condition: at every point, some problem of the family
extends in a neighborhood. This makes it easy to enlarge families
when passing to auxiliary problems.

Similarity will ensure the centers we choose only depend on the
family and not on the particular local member used to construct them.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

namespace Family

variable (L : Family X m)

def after (s : Step X Y) : Family Y m where
  has y p' := ∃ p, L.has (s.f y) p ∧ p.turn (s.move y) = p'

def Allows (gentle : Prop) (s : Step X Y) : Prop :=
  ∀ x p, L.has x p → p.Permitted (X.border x) gentle (s.C.stalk x)

/-- A finite sequence of allowed steps ending in a good family exists. -/
inductive Solved (gentle : Prop) : {X : Scene k} → Family X m → Prop
  | finish {X : Scene k} {L : Family X m} (h : L.Done gentle) : Solved gentle L
  | step {X Y : Scene k} {L : Family X m} (s : Step X Y)
      (ok : L.Allows gentle s) (rest : Solved gentle (L.after s)) : Solved gentle L

variable {L}

/-- The induction hypothesis for solving problems: d bounds
dimension and c is the subspace codimension. -/
def Goal (k : Type) [Field k] [CharZero k] (d c : ℕ) : Prop :=
  ∀ {X : Scene k} {m : ℕ+} {F : Finset ℕ} {L : Family X m} {gentle : Prop},
    X.DimLE d → L.Valid F c → (gentle → m = 1) → L.Solved gentle

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Run
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principalization and its gentle variant

Existence of a finite sequence of smooth blowups principalizing a
given ideal sheaf compatibly with a border, over any characteristic
zero field. Each step divides the controlled ideal by the exceptional
ideal once; the end condition says that only exceptional factors remain.

In the gentle variant we leave points alone wherever one element of
the ideal would already give a smooth divisor transverse to the border;
at the end this holds everywhere.

The centers have an auxiliary property in either variant. Away
from the border, if the algorithm hits a point where the ideal
already defines a smooth subscheme, the center must agree with
this subscheme there.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scene k} {gentle : Prop} {I : X.X.IdealSheafData}

namespace Step

variable (s : Step X Y)

/-- The exceptional ideal. -/
def exceptional : Y.X.IdealSheafData := s.C.comap s.f

/-- Controlled transform with marking one. -/
def transform (I : X.X.IdealSheafData) : Y.X.IdealSheafData :=
  (I.comap s.f).quotBy s.exceptional

structure Suitable (gentle : Prop) (I : X.X.IdealSheafData) : Prop where
  le : I ≤ s.C
  avoids : ∀ x, X.Good gentle I x → s.C.stalk x = ⊤
  shield : ∀ x, s.C.stalk x ≠ ⊤ → (X.border x).Bare →
    Neat (P := X.place x) (I.stalk x) → s.C.stalk x = I.stalk x

end Step

/-- There is a finite run ending in the good condition everywhere. -/
inductive Run (gentle : Prop) : (X : Scene k) → X.X.IdealSheafData → Prop
  | finish {X : Scene k} {I : X.X.IdealSheafData}
      (h : ∀ x, X.Good gentle I x) : Run gentle X I
  | step {X Y : Scene k} {I : X.X.IdealSheafData}
      (s : Step X Y) (h : s.Suitable gentle I)
      (rest : Run gentle Y (s.transform I)) : Run gentle X I

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Resolution_Journey
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Keeping track of the interior
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

namespace Step

variable (s : Step X Y) {y : Y.X}

/-- The center avoids the image of `j`. -/
def Avoids (j : U ⟶ X.X) : Prop := ∀ u, s.C.stalk (j u) = ⊤

end Step

namespace Journey

variable (T : Journey f V g X) {H : Set ℕ}

structure Follows (s : Step X Y) (T' : Journey f V g Y) : Prop where
  avoids : s.Avoids T.j
  comm : T'.j ≫ s.f = T.j
  p : T'.p = s.f ≫ T.p

end Journey

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_AbArrow
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arrows on abelian sheaves; low-degree Godement cochains

Abelian sheaf maps API patterned on `CxSh`. `AbSh.D0`, `D1`, `D2`
explicit discontinuous cochains in Godement degrees 0,1,2.

`δ0` has sign global minus coaction; `δ1` alternates global minus
duplication plus coaction. The comparison with the actual Godement
total complex is developed separately. Includes naturality, exactness
(vertical), `Hom.Connecting` (connecting cocycle in degree 1, sign +δ).
Also `AbSh.sub` for open subgroups and `AbSh.Hom.kernel`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function Site

variable {S : Site} {T : Site} {R : Site} {Q : Site}

namespace AbSh

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}

lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Hom

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R} {D : AbSh Q}

def hom (u : A.Arrow B) : (u.base.pullAb A).Hom B :=
  ⟨u.app, u.map⟩

end Arrow

end AbSh

namespace AbSh

/-! ## Discontinuous cochains -/

abbrev D2 (A : AbSh S) := ∀ p, G (G (fun q => A.stalk q)) p

def δ0 (A : AbSh S) : A.D0 →+ A.D1 where
  toFun x p := G.global x p - A.sheets.coact p (x p)
  map_zero' := by ext; simp; rfl
  map_add' x y := by
    funext p
    have h : G.global (x+y) p = _ := G.global_add x y p
    rw [h, Pi.add_apply, Pi.add_apply, Sheets.coact_add, add_sub_add_comm]

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

lemma coact (f : A.Hom B) : B.coact.comp f = f.sky.comp A.coact := by
  ext p x
  exact f.map.coact p x

end Hom

def δ1 (A : AbSh S) : A.D1 →+ A.D2 :=
  (show A.D1 →+ A.D2 from A.sky.δ0) + (show A.D1 →+ A.D2 from A.coact.d1)

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R}

def d1 (f : A.Arrow B) : A.D1 →+ B.D1 := f.sky.d0

lemma coact_app (f : A.Arrow B) (p x) :
    B.sheets.coact p (f.app p x) =
      f.base.gOver (fun q => f.app q) (A.sheets.coact _ x) :=
  (f.base.map_pull_iff_coact ..).mp f.map ..

end Arrow

/-! ## Subgroups and kernels -/

namespace Hom

variable {A : AbSh S} {B : AbSh S}

def liftSub (f : A.Hom B) {Q : B.Subgroups} (h : B.IsOpenSub Q)
    (hf : ∀ p x, f.app p x ∈ Q p) :
    A.Hom (B.sub Q h) :=
  ⟨fun p => (f.app p).codRestrict (Q p) (hf p), f.map⟩

def restrict (f : A.Hom B) {P : A.Subgroups} {Q : B.Subgroups}
    (h : A.IsOpenSub P) (k : B.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P p, f.app p x ∈ Q p) :
    (A.sub P h).Hom (B.sub Q k) :=
  (f.comp (A.subtype P h)).liftSub k fun p x => hf p _ x.2

end Hom
end AbSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_AbQuot
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotients of abelian sheaves

`AbSh.quot`: quotient by an open subgroup in stalks. Special case:
cokernel.

As for modules (`ModSh.Sub.quotient`), use the general `Sheets.quotient`;
so we have definitional compatibility on stalks.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S T : Site}

namespace AbSh

variable {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}

section

variable (A) (P : A.Subgroups)
variable (h : A.IsOpenSub P)

include h in
lemma open_mkQ : A.sheets.KernelPairOpen (fun p => QuotientAddGroup.mk' (P p)) := by
  intro _ _ _ hs ht _ x e
  obtain ⟨_, y, i, rfl, hy⟩ := h (hs.sub ht) x (QuotientAddGroup.eq_iff_sub_mem.mp e)
  exact ⟨_, y, i, rfl, fun q z => QuotientAddGroup.eq_iff_sub_mem.mpr (hy q z)⟩

def quotSheets : Sheets (fun p => (A.stalk p) ⧸ (P p)) :=
  A.sheets.quotient _ (open_mkQ A P h) (fun p => QuotientAddGroup.mk'_surjective (P p))

/-- Quotient by an open subgroup family. -/
abbrev quot : AbSh S where
  stalk p := AddCommGrpCat.of ((A.stalk p) ⧸ (P p))
  sheets := A.quotSheets P h
  additive := Sheets.Map.additive_of_surjective (fun p => QuotientAddGroup.mk' (P p))
    (Sheets.map_quotient ..) (fun p => QuotientAddGroup.mk'_surjective (P p))

def mkQ : A.Hom (A.quot P h) :=
  ⟨fun p => QuotientAddGroup.mk' (P p), Sheets.map_quotient ..⟩

lemma mkQ_surjective (p : S.pt) : Function.Surjective ((A.mkQ P h).app p) :=
  QuotientAddGroup.mk'_surjective (P p)

@[simp] lemma mkQ_eq_zero (p : S.pt) (x) :
    (A.mkQ P h).app p x = 0 ↔ x ∈ P p :=
  QuotientAddGroup.eq_zero_iff x

end

section

variable {P : A.Subgroups} {E : AbSh T}

def Hom.liftQ (f : A.Hom B) (h : A.IsOpenSub P)
    (hf : ∀ p, P p ≤ (f.app p).ker) : (A.quot P h).Hom B where
  app p := QuotientAddGroup.lift (P p) (f.app p) (hf p)
  map := (A.mkQ P h).map.of_surjective (A.mkQ_surjective P h) f.map

@[implicit_reducible]
def Arrow.liftQ (f : A.Arrow E) (h : A.IsOpenSub P)
    (hf : ∀ p, P (f.base p) ≤ (f.app p).ker) :
    (A.quot P h).Arrow E where
  base := f.base
  app p := QuotientAddGroup.lift _ _ (hf p)
  map := (f.base.pull_map (A.mkQ P h).map).of_surjective
    (fun p => A.mkQ_surjective _ _ (f.base p)) f.map

def Hom.mapQuot (f : A.Hom B) {Q : B.Subgroups}
    (h : A.IsOpenSub P) (k : B.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P p, f.app p x ∈ Q p) :
    (A.quot P h).Hom (B.quot Q k) :=
  ((B.mkQ Q k).comp f).liftQ h fun p _ hx => (mkQ_eq_zero ..).mpr (hf p _ hx)

@[implicit_reducible]
def Arrow.mapQuot (f : A.Arrow E) {Q : E.Subgroups}
    (h : A.IsOpenSub P) (k : E.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P (f.base p), f.app p x ∈ Q p) :
    (A.quot P h).Arrow (E.quot Q k) :=
  (Arrow.ofHom f.base ((E.mkQ Q k).comp f.hom)).liftQ h
    (fun p _ hx => (mkQ_eq_zero ..).mpr (hf p _ hx))

end

namespace Hom

variable (f : A.Hom B)

lemma range_open : B.IsOpenSub (fun p => (f.app p).range) :=
  f.map.open_range

end Hom

end AbSh

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_PushCx
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instSubsingletonCarrierEOfHSubIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.pi.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.prod.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.shift.instSubsingletonCarrierEOfHAddInt _root_.OAI.NumberTheory.Transcendence.Cx.single.instScalarOfModule _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct image of complexes

`f.pushCx`: Termwise direct image.
`f.counitCx A`: the arrow from that to A over f.
`f.pushSection A U`: identifies sections of push with sections of A.
The counit is universal, also in the fibered sense
(`f.intoPush`, `f.intoPush_ext`).
This gives the strictly functorial `Arrow.push` over a commuting square.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace Geom

variable (f : Geom S T)

section
variable (A : CxSh S)

variable {U V : T.Obj} {p : S.pt} {q : T.pt}

lemma pushCxGerm_res (g : V ⟶ U) (y : T.ptOver V q) (i s) :
    (f.pushCxGerm A y).f i ((A.res (f.overHom g)).f i s) =
      (f.pushCxGerm A (T.map g q y)).f i s :=
  f.pushGerm_res (a := A.sheets i) g y s

lemma pushCxGerm_eq (x : T.ptOver U q) (i s t) :
    (f.pushCxGerm A x).f i s = (f.pushCxGerm A x).f i t ↔
      ∃ (V : T.Obj) (y : T.ptOver V q) (g : V ⟶ U), T.map g q y = x ∧
        (A.res (f.overHom g)).f i s = (A.res (f.overHom g)).f i t :=
  f.pushGerm_eq (a := A.sheets i) x s t

variable [A.Scalar K]

instance instScalarPushCx : (f.pushCx A).Scalar K where
  scalar q := {
    inst i := (inferInstance : Module K (f.Push (A.sheets i) q))
    d_smul h r t := by
      obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A _ t
      change (f.pushCxGerm A x).f _ ((A.sectionCx _).d h (r • s)) =
        (f.pushCxGerm A x).f _ (r • (A.sectionCx _).d h s)
      rw [Cx.d_smul] }
  map i r := (f.pushSheets (A.sheets i)).map_scalar r

end

end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_SliceBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A slice criterion

Given a piece `k` over a geometric morphism f : S → T (so a map
V → f*U), we give a sufficient criterion `IsSlice` for it to behave
like an iso on the corresponding slices *including* their points:

* bijection on total points;
* common refinements: for any sub-piece (commutative square with
  k) between charts and any point of the source chart, there's a
  smaller piece between charts, still containing the point, with
  bijective total map.

By taking stalks, a morphism over f which induces bijections on
sections over all these smaller pieces induces bijections on stalks
at points of V. This applies automatically for skyscrapers (with
values matching over V). Thus germs of discontinuous data are
identified too, which shows that section maps over k are bijective
whenever we have such stalk isos.
-/

section

noncomputable section
open Function CategoryTheory

namespace OAI.NumberTheory.Transcendence.Sh.Piece

open Site (G)
variable {S : Site} {T : Site} {f : Geom S T} {U : Sh T} {V : Sh S}
variable {P : Sh T} {Q : Sh S} {P' : Sh T} {Q' : Sh S}
variable {k : Piece f U V}
variable {A : T.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}

/-- A sub-piece (refining `k`). -/
def Subpiece (k : Piece f U V) (l : Piece f P Q) : Prop :=
  ∃ (i : P.Hom U) (j : Q.Hom V), ∀ p x, k.app p (j p x) = i _ (l.app p x)

lemma Subpiece.trans {l : Piece f P Q} {m : Piece f P' Q'}
    (h : k.Subpiece l) (g : l.Subpiece m) : k.Subpiece m := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨s,t,g⟩ := g
  exact ⟨i.comp s, j.comp t, fun p x =>
    (h _ _).trans (congrArg (i _) (g p x))⟩

/-- The slice criterion. -/
structure IsSlice (k : Piece f U V) : Prop where
  bijective : Bijective k.total
  refine (X : T.Obj) (l : (T.yon X).Hom U)
    (J : S.Obj) (m : (S.yon J).Hom V)
    (a : Piece f (T.yon X) (S.yon J))
    (comm : ∀ p j, k.app p (m p j) = l _ (a.app p j))
    (p : S.pt) (j : S.ptOver J p) :
    ∃ (Y : T.Obj) (W : S.Obj)
      (s : (T.yon Y).Hom (T.yon X)) (t : (S.yon W).Hom (S.yon J))
      (b : Piece f (T.yon Y) (S.yon W)) (w : S.ptOver W p),
      Bijective b.total ∧ t p w = j ∧ ∀ q z, a.app q (t q z) = s _ (b.app q z)

/-- Action on arbitrary stalk data. -/
def act (k : Piece f U V) (u : ∀ p, A (f p) → B p)
    (s : ∀ p, U p → A p) : ∀ p, V p → B p :=
  fun p x => u p (s _ (k.app p x))

variable {u : ∀ p, A (f p) → B p}

lemma total_surj_forall (hk : Surjective k.total)
    {D : ∀ p, U p → Prop}
    (d : ∀ q z, D (f q) (k.app q z)) (p x) : D p x := by
  obtain ⟨⟨q,z⟩,h⟩ := hk ⟨p,x⟩
  cases h
  exact d q z

lemma injective_act (hk : Surjective k.total)
    (hi : ∀ p, V p → Injective (u p)) : Injective (act (A := A) k u) := by
  intro s t e
  funext p x
  refine total_surj_forall (D := fun p x => s p x = t p x) hk ?_ p x
  exact fun q z => hi q z (congrFun (congrFun e q) z)

lemma surjective_act (hk : Bijective k.total)
    (hs : ∀ p, V p → Surjective (u p)) : Surjective (act (A := A) k u) := by
  intro t
  choose s e using fun (p) (x : V p) => hs p x (t p x)
  obtain ⟨s',rfl'⟩ := (Equiv.piCongrLeft (fun z : U.Total => A z.1)
    (Equiv.ofBijective k.total hk)).symm.surjective (fun z => s z.1 z.2)
  refine ⟨fun p x => s' ⟨p,x⟩, funext fun p => funext fun x => ?_⟩
  change u p (s' (k.total ⟨p,x⟩)) = _
  exact (congrArg (u p) (congrFun rfl' ⟨p,x⟩)).trans (e p x)

lemma bijective_act (hk : Bijective k.total)
    (hu : ∀ p, V p → Bijective (u p)) : Bijective (act (A := A) k u) :=
  ⟨injective_act hk.2 (fun p x => (hu p x).1),
   surjective_act hk (fun p x => (hu p x).2)⟩

def actHom (k : Piece f U V) (hu : (f.pullSheets a).Map b u) (s : U.sheets.Hom a) :
    V.sheets.Hom b :=
  ⟨k.act u s, (hu.comp (f.pull_map s.map)).comp k.map⟩

/-- Find a square through given germs y, x, also dominated by a
prescribed pointed chart on S. -/
lemma square_at (k : Piece f U V)
    {p : S.pt} (x : V p) (i : P.Hom U) (y : P (f p)) (e : k.app p x = i _ y)
    {W : S.Obj} (w : S.ptOver W p) :
    ∃ (J : S.Obj) (z : S.ptOver J p)
      (j : (S.yon J).Hom V) (l : Piece f P (S.yon J)) (t : J ⟶ W),
      (∀ q z', k.app q (j q z') = i _ (l.app q z')) ∧
      j p z = x ∧ l.app p z = y ∧ S.map t p z = w := by
  obtain ⟨J,z,t,rfl,_,hj,rfl⟩ := V.sheets.exists_good_over w x
  obtain ⟨D,d,m,rfl,_,hl,rfl⟩ := (f.pullSheets P.sheets).exists_good_over z y
  obtain ⟨J',z',n,rfl,g⟩ := (f.pullSheets U.sheets).local_eq
    (k.map (hj.res m)) (f.pull_map i.map hl) d e
  exact ⟨J',z', V.sheets.mkSec _ ((hj.res m).res n),
    .ofMap ((f.pullSheets P.sheets).mkSec _ (hl.res n)), n ≫ m ≫ t,
    g,rfl,rfl,by simp⟩

lemma IsSlice.surjective_of_sections (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (h : ∀ (X : T.Obj) (J : S.Obj) (l : Piece f (T.yon X) (S.yon J)),
      k.Subpiece l → Bijective l.total → Surjective (l.actHom hu))
    (p : S.pt) (x : V p) : Surjective (u p) := by
  intro c
  obtain ⟨D,d,r,hr,rfl⟩ := b.exists_good c
  obtain ⟨X,y,i,hi,e⟩ := U.sheets.exists_good (k.app p x)
  obtain ⟨J,z,j,l,g,e,_,_,rfl⟩ :=
    k.square_at (P := T.yon X) x (U.sheets.mkSec i hi) y e.symm d
  obtain ⟨Y,W,s,t,l',w,bij,rfl,e'⟩ := hk.refine X (U.sheets.mkSec i hi) J j l e p z
  obtain ⟨v,hv⟩ := h Y W l'
    (Subpiece.trans (m := l') (l := l) ⟨U.sheets.mkSec i hi,j,e⟩ ⟨s,t,e'⟩) bij
    ((b.mkSec _ (hr.res g)).comp t)
  exact ⟨v _ (l'.app p w), congrArg (fun r => Sheets.Hom.app r p w) hv⟩

lemma anchor_pair (a : Sheets A) {q : T.pt} (x : U q) (r s : A q) :
    ∃ (X : T.Obj) (y : T.ptOver X q) (i : (T.yon X).Hom U)
      (r' s' : a.Sec X), i q y = x ∧ r' q y = r ∧ s' q y = s := by
  obtain ⟨_,z,_,hi,rfl⟩ := U.sheets.exists_good x
  obtain ⟨_,z',m,rfl,_,hr,rfl⟩ := a.exists_good_over z r
  obtain ⟨X,y,n,rfl,_,hs,rfl⟩ := a.exists_good_over z' s
  exact ⟨X,y,U.sheets.mkSec _ ((hi.res m).res n),
    a.mkSec _ (hr.res n),a.mkSec _ hs,rfl,rfl,rfl⟩

lemma IsSlice.injective_of_sections (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (h : ∀ (X : T.Obj) (J : S.Obj) (l : Piece f (T.yon X) (S.yon J)),
      k.Subpiece l → Bijective l.total → Injective (l.actHom hu))
    (p : S.pt) (x : V p) : Injective (u p) := by
  intro c d hcd
  obtain ⟨X,y,i,r,s,e,rfl,rfl⟩ := anchor_pair a (U := U) (k.app p x) c d
  obtain ⟨_,⟨w⟩⟩ := S.inhabited p
  obtain ⟨J,z,j,l,_,g,_,rfl,_⟩ := k.square_at x i y e.symm w
  obtain ⟨D,z',m,rfl,h'⟩ := b.local_eq
    ((l.actHom hu r).map (S.chart_good_id J)) ((l.actHom hu s).map (S.chart_good_id J)) z hcd
  obtain ⟨Y,W,n,t,l',w',bij,rfl,e'⟩ := hk.refine X i D
    (j.comp (S.yonMap m)) (l.pre (S.yonMap m)) (fun q _ => g q _) p z'
  change ∀ q z, l.app q (S.map m q (t q z)) = n _ (l'.app q z) at e'
  have eq : r.comp n = s.comp n := by
    apply h Y W l'
      (Subpiece.trans (l := l) ⟨i,j,g⟩ ⟨n,(S.yonMap m).comp t,e'⟩) bij
    refine Sheets.Hom.ext (funext fun q => funext fun z => ?_)
    change u q (r _ (n _ (l'.app q z))) = u q (s _ (n _ (l'.app q z)))
    rw [← e']
    exact h' q _
  erw [e']
  exact congrArg (fun r => Sheets.Hom.app r _ (l'.app p w')) eq

lemma actHom_gOver (k : Piece f U V) (u : ∀ p, A (f p) → B p) :
    k.actHom (f.sheets_gOver (A := A) u) =
      (G.skyEquiv V.sheets B).symm ∘ k.act u ∘ G.skyEquiv U.sheets A := by
  funext s
  apply (G.skyEquiv V.sheets B).injective
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  funext p x
  exact f.extract_gOver (A := A) u _

lemma IsSlice.injective_gOver (hk : k.IsSlice)
    (hi : ∀ p, V p → Injective (u p)) (p : S.pt) (x : V p) :
    Injective (f.gOver (A := A) (p := p) u) := by
  refine hk.injective_of_sections (f.sheets_gOver _) ?_ p x
  rintro _ _ _ ⟨_,j,_⟩ bij
  rw [actHom_gOver]
  exact (Equiv.injective _).comp
    ((injective_act bij.2 (fun q z => hi q (j q z))).comp (Equiv.injective _))

lemma IsSlice.surjective_gOver (hk : k.IsSlice)
    (hs : ∀ p, V p → Surjective (u p)) (p : S.pt) (x : V p) :
    Surjective (f.gOver (A := A) (p := p) u) := by
  refine hk.surjective_of_sections (f.sheets_gOver _) ?_ p x
  rintro _ _ _ ⟨_,j,_⟩ bij
  rw [actHom_gOver]
  exact (Equiv.surjective _).comp
    ((surjective_act bij (fun q z => hs q (j q z))).comp (Equiv.surjective _))

lemma IsSlice.bijective_gOver (hk : k.IsSlice)
    (hb : ∀ p, V p → Bijective (u p)) (p : S.pt) (x : V p) :
    Bijective (f.gOver (A := A) (p := p) u) :=
  ⟨hk.injective_gOver (fun q z => (hb q z).1) p x,
   hk.surjective_gOver (fun q z => (hb q z).2) p x⟩

end OAI.NumberTheory.Transcendence.Sh.Piece
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Step
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instSubsingletonCarrierEOfHSubIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Cx.shift.instSubsingletonCarrierEOfHAddInt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated skies

For `A : CxSh S`, write `A.step n` for the (n+1)-fold iterate of the
skyscraper monad (`A.sky` at n=0).

More generally applied to a family `X` of stalk complexes it's called
`CxSh.stage X n`. The first one is `coind X` (coinduction). This file
also gives cofaces.

Note: as elsewhere constant-ring scalar instances (`Scalar`) are
intended for ordinary rings like the base field. If using types of germs,
sections etc. as scalars, be careful not to confuse with the pointwise
action.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

open Site (G GIter)

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace CxSh

variable {A : CxSh S}
variable {X : S.pt → Cx} {Y : S.pt → Cx} {Z : S.pt → Cx}

lemma extract_stageArrow {Y : T.pt → Cx} (f : Geom T S)
    (m : ∀ p, X (f p) ⟶ₖ Y p) (p : T.pt) :
    (extract Y p).comp ((stageArrow 0 f m).app p) = (m p).comp (extract X (f p)) :=
  Cx.Hom.ext fun i x => f.extract_gOver (A := fun q => (X q).E i) (fun q => (m q).f i) x

lemma Arrow.extract_sky {B : CxSh T} (u : A.Arrow B) (p : T.pt) :
    (extract B.stalk p).comp (u.sky.app p) = (u.app p).comp (extract A.stalk (u.base p)) :=
  extract_stageArrow u.base u.app p

end CxSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MixedTate_Cell_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instSubsingletonCarrierEOfHSubIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.pi.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.prod.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.shift.instSubsingletonCarrierEOfHAddInt _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HEquiv_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_inverse_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.inverse_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindexH_H _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindex_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_shiftLeft _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.bdry_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.cycle_reindex _root_.OAI.NumberTheory.Transcendence.Cx.d_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_inv _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_inv _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_reindex _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_cl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_smul _root_.OAI.NumberTheory.Transcendence.Cx.reindex_d _root_.OAI.NumberTheory.Transcendence.Cx.reindex_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindex_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindex_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindex_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_symm_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.bdry_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.reindexH_HEquiv _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.desc_f _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cell complexes

Here a `Cell C` is a formal finite complex of objects of a category
`C`. These formal complexes are our basic objects for many constructions:
* Cohomology (of varieties, pairs, etc.) and period comparisons by
  means of diagram-level zigzags;
* The category of geometric motives, essentially a localization on
  these formal complexes.

Concretely this is a strictly finite complex in the additive envelope of
`C`. For ease of use we keep a single index type and a degree function;
Mathlib's `Mat_` or similar constructions degree-by-degree tend to introduce
dependent types. Also this permits finite data (algorithmic use).

Grading convention: `deg` is the **chain** degree, so that a single
`X` in degree one corresponds in cohomological conventions to
the complex concentrated in degree −1, or `X[1]`. Consequently in
**cochains** `A.coh P`, the total (cohomological) degree is
`A.deg i + (internal degree)`. Total differential convention:
horizontal = cell direction (pull back by matrix entries),
vertical sign `(-1)^(A.deg i)`.

API:
* Notation `X ⟶ℤ Y` = `FreeAbelianGroup (X ⟶ Y)`, generators
  `FreeAbelianGroup.of`; `ZArrow.comp` for composition. No
  preadditive structure on `C` needed.
* `Cell C` is a preadditive category. Objects `A : Cell C`, matrix
  maps `f : A ⟶ B`; entries `f.f i j : A.X i ⟶ℤ B.X j`.
  `Cell.comp_f` expands a composite.
* `A.coh P` is a `Cx` for a presheaf complex `P : Cᵒᵖ ⥤ Cx`;
  use syntax `x : (A.coh P).E n` for cochains consistently
  (rather than definitionally equal `A.Cochain P n` syntax).
  Term `x.val i q` in degree `q` of `P(A.X i)`, zero unless
  `A.deg i + q = n` (`x.supp i q h`). Expand the differential
  with `Cell.val_d` (auto (q-1)) or `Cell.val_d'`.
* `Cell.pull P f : B.coh P ⟶ A.coh P`; `Cell.val_pull` to expand.

Tip: spell out the universes of `Cx` explicitly while proving
theorems if `simp` unexpectedly doesn't simplify, due to universe
metavariables.
-/

section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

universe v u w
variable {C : Type u} [Category.{v} C]

namespace ZArrow

open FreeAbelianGroup

variable {W X Y Z : C}

/-- Composition, bundled. -/
def compAdd : (X ⟶ℤ Y) →+ (Y ⟶ℤ Z) →+ (X ⟶ℤ Z) :=
  lift (fun f => map (fun g => f ≫ g))

/-- Composition. -/
def comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) : X ⟶ℤ Z :=
  compAdd f g

@[simp] lemma of_comp_of (f : X ⟶ Y) (g : Y ⟶ Z) :
    comp (of f) (of g) = of (f ≫ g) := by simp [comp, compAdd, map_of_apply]

@[simp] lemma zero_comp (g : Y ⟶ℤ Z) :
    comp (0 : X ⟶ℤ Y) g = 0 := map_zero ((compAdd (X := X) (Y := Y) (Z := Z)).flip g)

@[simp] lemma comp_zero (g : X ⟶ℤ Y) :
    comp g (0 : Y ⟶ℤ Z) = 0 := map_zero (compAdd g)

@[simp] lemma add_comp (f f' : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (f + f') g = comp f g + comp f' g :=
  map_add ((compAdd (X := X) (Y := Y) (Z := Z)).flip g) f f'

@[simp] lemma sub_comp (f f' : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (f - f') g = comp f g - comp f' g :=
  map_sub ((compAdd (X := X) (Y := Y) (Z := Z)).flip g) f f'

@[simp] lemma neg_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (-f) g = -comp f g :=
  map_neg ((compAdd (X := X) (Y := Y) (Z := Z)).flip g) f

@[simp] lemma nsmul_comp (n : ℕ) (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (n • f) g = n • comp f g :=
  map_nsmul ((compAdd (X := X) (Y := Y) (Z := Z)).flip g) n f

@[simp] lemma zsmul_comp (n : ℤ) (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (n • f) g = n • comp f g :=
  map_zsmul ((compAdd (X := X) (Y := Y) (Z := Z)).flip g) n f

lemma sum_comp {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ℤ Y)) (g : Y ⟶ℤ Z) :
    comp (∑ i ∈ s, f i) g = ∑ i ∈ s, comp (f i) g :=
  map_sum ((compAdd (X := X) (Y := Y) (Z := Z)).flip g) f s

@[simp] lemma comp_add (g : X ⟶ℤ Y) (f f' : Y ⟶ℤ Z) :
    comp g (f + f') = comp g f + comp g f' :=
  map_add (compAdd g) f f'

@[simp] lemma comp_sub (g : X ⟶ℤ Y) (f f' : Y ⟶ℤ Z) :
    comp g (f - f') = comp g f - comp g f' :=
  map_sub (compAdd g) f f'

@[simp] lemma comp_neg (g : X ⟶ℤ Y) (f : Y ⟶ℤ Z) :
    comp g (-f) = -comp g f :=
  map_neg (compAdd g) f

@[simp] lemma comp_nsmul (n : ℕ) (g : X ⟶ℤ Y) (f : Y ⟶ℤ Z) :
    comp g (n • f) = n • comp g f :=
  map_nsmul (compAdd g) n f

@[simp] lemma comp_zsmul (n : ℤ) (g : X ⟶ℤ Y) (f : Y ⟶ℤ Z) :
    comp g (n • f) = n • comp g f :=
  map_zsmul (compAdd g) n f

lemma comp_sum {ι : Type*} (s : Finset ι) (g : X ⟶ℤ Y) (f : ι → (Y ⟶ℤ Z)) :
    comp g (∑ i ∈ s, f i) = ∑ i ∈ s, comp g (f i) :=
  map_sum (compAdd g) f s

@[simp] lemma id_comp (f : X ⟶ℤ Y) : comp (of (𝟙 X)) f = f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

@[simp] lemma comp_id (f : X ⟶ℤ Y) : comp f (of (𝟙 Y)) = f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma assoc (f : W ⟶ℤ X) (g : X ⟶ℤ Y) (h : Y ⟶ℤ Z) :
    comp (comp f g) h = comp f (comp g h) := by
  induction f using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction g using FreeAbelianGroup.induction_on <;> try solve | simp [-of_comp_of, *]
  rw [of_comp_of]
  induction h using FreeAbelianGroup.induction_on <;> simp_all

lemma massoc {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → C} {Y : κ → C}
    (f : ∀ i, W ⟶ℤ X i) (g : ∀ i j, X i ⟶ℤ Y j) (h : ∀ j, Y j ⟶ℤ Z) :
    ∑ j, comp (∑ i, comp (f i) (g i j)) (h j) =
      ∑ i, comp (f i) (∑ j, comp (g i j) (h j)) := by
  simp only [sum_comp, comp_sum, assoc]
  rw [Finset.sum_comm]

section diag
variable {ι : Type*} (X : ι → C)
open scoped Classical in
/-- Kronecker delta. -/
def delta (i j : ι) : X i ⟶ℤ X j :=
  if h : i = j then of (eqToHom (congrArg X h)) else 0

@[simp] lemma delta_self (i : ι) : delta X i i = of (𝟙 (X i)) := by simp [delta]

@[simp] lemma delta_of_ne {i j : ι} (h : i ≠ j) : delta X i j = 0 := by simp [delta, h]

variable [Fintype ι]

@[simp] lemma delta_comp (f : ∀ i, X i ⟶ℤ Y) (i : ι) :
    ∑ j, comp (delta X i j) (f j) = f i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h.symm])]
  simp

@[simp] lemma comp_delta (f : ∀ i, W ⟶ℤ X i) (i : ι) :
    ∑ j, comp (f j) (delta X j i) = f i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h])]
  simp

end diag
end ZArrow
open ZArrow

/-- A finite formal complex. -/
structure Cell (C : Type u) [Category.{v} C] where
  ι : Type
  [fintype : Fintype ι]
  deg : ι → ℤ
  X : ι → C
  d (i j : ι) : X i ⟶ℤ X j
  d_deg (i j : ι) : deg i ≠ deg j + 1 → d i j = 0
  dd (i k : ι) : ∑ j, comp (d i j) (d j k) = 0

namespace Cell

attribute [instance] fintype
attribute [simp] dd

variable {A B D : Cell C}

structure Hom (A B : Cell C) where
  f (i : A.ι) (j : B.ι) : A.X i ⟶ℤ B.X j
  f_deg (i j) : A.deg i ≠ B.deg j → f i j = 0
  comm (i k) : ∑ j, comp (f i j) (B.d j k) = ∑ j, comp (A.d i j) (f j k)

lemma Hom.f_injective : Function.Injective (f : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance instCategory : Category.{v} (Cell C) where
  Hom := Hom
  id A :=
    { f := delta A.X
      f_deg := fun _ _ h => delta_of_ne _ (ne_of_apply_ne _ h)
      comm := by intros; rw [delta_comp, comp_delta] }
  comp {A B D} f g :=
    { f := fun i k => ∑ j, comp (f.f i j) (g.f j k)
      f_deg := by
        intro i k h
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h' : A.deg i = B.deg j
        · rw [h'] at h
          simp [g.f_deg _ _ h]
        · simp [f.f_deg _ _ h']
      comm := by
        intro i k
        rw [massoc]
        simp_rw [g.comm]
        rw [← massoc]
        simp_rw [f.comm]
        rw [massoc] }
  id_comp f := Hom.f_injective <| funext fun _ => funext fun _ => delta_comp ..
  comp_id f := Hom.f_injective <| funext fun _ => funext fun _ => comp_delta ..
  assoc _ _ _ := Hom.f_injective <| funext fun _ => funext fun _ => massoc ..

@[ext] lemma Hom.ext {f g : A ⟶ B} (h : ∀ i j, f.f i j = g.f i j) : f = g :=
  Hom.f_injective (funext fun i => funext (h i))

@[simp] lemma id_f (i j : A.ι) : (𝟙 A : A ⟶ A).f i j = delta A.X i j := rfl

lemma comp_f (f : A ⟶ B) (g : B ⟶ D) (i k) :
    (f ≫ g).f i k = ∑ j, comp (f.f i j) (g.f j k) := rfl

-- Additive operations as local instances until bundled into Preadditive.
section
local instance instZeroHom : Zero (A ⟶ B) := ⟨⟨0, fun _ _ _ => rfl, by simp⟩⟩
local instance instAddHom : Add (A ⟶ B) := ⟨fun f g => ⟨f.f + g.f,
  fun i j h => by simp [f.f_deg i j h, g.f_deg i j h],
  by simp [Finset.sum_add_distrib, f.comm, g.comm]⟩⟩
local instance instSubHom : Sub (A ⟶ B) := ⟨fun f g => ⟨f.f - g.f,
  fun i j h => by simp [f.f_deg i j h, g.f_deg i j h],
  by simp [Finset.sum_sub_distrib, f.comm, g.comm]⟩⟩
local instance instNegHom : Neg (A ⟶ B) := ⟨fun f => ⟨-f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [f.comm]⟩⟩
local instance instSMulNatHom : SMul ℕ (A ⟶ B) := ⟨fun n f => ⟨n • f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [← Finset.smul_sum, f.comm]⟩⟩
local instance instSMulIntHom : SMul ℤ (A ⟶ B) := ⟨fun n f => ⟨n • f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [← Finset.smul_sum, f.comm]⟩⟩

instance instPreadditive : Preadditive (Cell C) where
  homGroup A B := Function.Injective.addCommGroup (Hom.f : (A ⟶ B) → _) Hom.f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp A B D f g h := Hom.ext fun i k =>
    show ∑ j, comp (f.f i j + g.f i j) (h.f j k) = _ from
    (by simp only [ZArrow.add_comp, Finset.sum_add_distrib]; rfl)
  comp_add A B D f g h := Hom.ext fun i k =>
    show ∑ j, comp (f.f i j) (g.f j k + h.f j k) = _ from
    (by simp only [ZArrow.comp_add, Finset.sum_add_distrib]; rfl)
end

@[simp] lemma zero_f (i j) : (0 : A ⟶ B).f i j = 0 := rfl
@[simp] lemma add_f (f g : A ⟶ B) (i j) : (f + g).f i j = f.f i j + g.f i j := rfl
@[simp] lemma sub_f (f g : A ⟶ B) (i j) : (f - g).f i j = f.f i j - g.f i j := rfl
@[simp] lemma neg_f (f : A ⟶ B) (i j) : (-f).f i j = -f.f i j := rfl
@[simp] lemma nsmul_f (n : ℕ) (f : A ⟶ B) (i j) : (n • f).f i j = n • f.f i j := rfl
@[simp] lemma zsmul_f (n : ℤ) (f : A ⟶ B) (i j) : (n • f).f i j = n • f.f i j := rfl

def entry (i : A.ι) (j : B.ι) : (A ⟶ B) →+ (A.X i ⟶ℤ B.X j) where
  toFun f := f.f i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma entry_apply (i : A.ι) (j : B.ι) (f : A ⟶ B) : entry i j f = f.f i j := rfl

@[simp] lemma sum_f {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) (i j) :
    (∑ a ∈ s, f a).f i j = ∑ a ∈ s, (f a).f i j := map_sum (entry i j) f s

end Cell
open Opposite

namespace ZArrow
open FreeAbelianGroup

-- Evaluation of formal arrows on contravariant cochains
variable (P : Cᵒᵖ ⥤ Cx) {X Y Z : C}

def act : (X ⟶ℤ Y) →+ (P.obj (op Y) ⟶ P.obj (op X)) :=
  lift (fun f => P.map f.op)

@[simp] lemma act_of (f : X ⟶ Y) : act P (of f) = P.map f.op :=
  lift_apply_of _ _

@[simp] lemma act_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    act P (comp f g) = act P g ≫ act P f := by
  induction f using FreeAbelianGroup.induction_on <;> try solve
    | simp [*, Preadditive.comp_add]
  induction g using FreeAbelianGroup.induction_on <;> simp_all [Preadditive.add_comp]

lemma act_comp_apply (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) (q : ℤ) (x : (P.obj (op Z)).E q) :
    (act P (comp f g)).f q x = (act P f).f q ((act P g).f q x) := by simp

lemma act_sum_apply {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ℤ Y))
    (q : ℤ) (x : (P.obj (op Y)).E q) :
    (act P (∑ i ∈ s, f i)).f q x = ∑ i ∈ s, (act P (f i)).f q x := by
  let ev : (P.obj (op Y) ⟶ P.obj (op X)) →+ (P.obj (op X)).E q :=
    ⟨⟨fun g => g.f q x, rfl⟩, fun _ _ => rfl⟩
  exact map_sum (ev.comp (act P)) f s

/-- Matrix evaluation identity. -/
lemma act_mat {ι κ : Type*} [Fintype ι] [Fintype κ] {Y : ι → C} {Z : κ → C}
    (f : ∀ i, X ⟶ℤ Y i) (g : ∀ i j, Y i ⟶ℤ Z j)
    (q : ℤ) (x : ∀ j, (P.obj (op (Z j))).E q) :
    ∑ j, (act P (∑ i, comp (f i) (g i j))).f q (x j) =
      ∑ i, (act P (f i)).f q (∑ j, (act P (g i j)).f q (x j)) := by
  simp_rw [act_sum_apply, act_comp_apply, map_sum]
  rw [Finset.sum_comm]

@[simp] lemma act_delta {ι : Type*} [Fintype ι] (X : ι → C) (i : ι)
    (q : ℤ) (x : ∀ j, (P.obj (op (X j))).E q) :
    ∑ j, (act P (delta X i j)).f q (x j) = x i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h.symm])]
  simp

end ZArrow

namespace Cell

/-- A total cochain with components indexed by both cell and internal
degree; forced zero outside the correct degree. This reduces the
dependent-type overhead of working with totals. -/
structure Cochain (A : Cell C) (P : Cᵒᵖ ⥤ Cx) (n : ℤ) where
  val (i : A.ι) (q : ℤ) : (P.obj (op (A.X i))).E q
  supp (i : A.ι) (q : ℤ) : A.deg i + q ≠ n → val i q = 0

variable {A B D : Cell C} {P : Cᵒᵖ ⥤ Cx.{w}} {l m n : ℤ}

namespace Cochain

lemma val_injective : Function.Injective (val : A.Cochain P n → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {x y : A.Cochain P n} (h : ∀ i q, x.val i q = y.val i q) : x = y :=
  val_injective (funext fun i => funext (h i))

instance instZero : Zero (A.Cochain P n) := ⟨⟨0, by simp⟩⟩
instance instNeg : Neg (A.Cochain P n) := ⟨fun x => ⟨-x.val, fun i q h => by simp [x.supp i q h]⟩⟩
instance instAdd : Add (A.Cochain P n) := ⟨fun x y => ⟨x.val + y.val,
  fun i q h => by simp [x.supp i q h, y.supp i q h]⟩⟩
instance instSub : Sub (A.Cochain P n) := ⟨fun x y => ⟨x.val - y.val,
  fun i q h => by simp [x.supp i q h, y.supp i q h]⟩⟩
instance instSMulNat : SMul ℕ (A.Cochain P n) := ⟨fun a x => ⟨a • x.val,
  fun i q h => by simp [x.supp i q h]⟩⟩
instance instSMulInt : SMul ℤ (A.Cochain P n) := ⟨fun a x => ⟨a • x.val,
  fun i q h => by simp [x.supp i q h]⟩⟩
instance instAddCommGroup : AddCommGroup (A.Cochain P n) :=
  Function.Injective.addCommGroup val val_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma val_zero (i q) : (0 : A.Cochain P n).val i q = 0 := rfl
@[simp] lemma val_add (x y : A.Cochain P n) (i q) :
    (x + y).val i q = x.val i q + y.val i q := rfl
@[simp] lemma val_neg (x : A.Cochain P n) (i q) :
    (-x).val i q = -x.val i q := rfl
@[simp] lemma val_sub (x y : A.Cochain P n) (i q) :
    (x - y).val i q = x.val i q - y.val i q := rfl
@[simp] lemma val_nsmul (a : ℕ) (x : A.Cochain P n) (i q) :
    (a • x).val i q = a • x.val i q := rfl
@[simp] lemma val_zsmul (a : ℤ) (x : A.Cochain P n) (i q) :
    (a • x).val i q = a • x.val i q := rfl

/-- Matrix action, with degree supplied by a support condition. -/
def mat (f : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0) :
    B.Cochain P m →+ A.Cochain P n where
  toFun x := ⟨fun i q => ∑ j, (act P (f i j)).f q (x.val j q), fun i q hi =>
    Finset.sum_eq_zero fun j _ => by
      by_cases hj : B.deg j + q = m
      · simp [h i j (by omega)]
      · simp [x.supp j q hj]⟩
  map_zero' := ext (by simp)
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

@[simp] lemma val_mat (f : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0)
    (x : B.Cochain P m) (i q) :
    (mat f h x).val i q = ∑ j, (act P (f i j)).f q (x.val j q) := rfl

/-- Vertical differential. -/
def vert (h : m + 1 = n) : A.Cochain P m →+ A.Cochain P n where
  toFun x := ⟨fun i q => Cx.sign (A.deg i) •
    (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q - 1)),
    fun i q hn => by simp [x.supp i (q - 1) (by omega)]⟩
  map_zero' := ext (by simp)
  map_add' := by intros; ext; simp [smul_add]

@[simp] lemma val_vert (h : m + 1 = n) (x : A.Cochain P m) (i q) :
    (vert h x).val i q = Cx.sign (A.deg i) •
      (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q - 1)) := rfl

lemma vert_vert (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    vert g (vert h x) = 0 := by ext; simp

lemma vert_mat {m' n' : ℤ} (hm : m + 1 = m') (hn : n + 1 = n')
    (f : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0)
    (h' : ∀ i j, A.deg i - B.deg j ≠ n' - m' → f i j = 0)
    (x : B.Cochain P m) :
    vert hn (mat f h x) = Cx.sign (n - m) • mat f h' (vert hm x) := by
  ext i q
  simp only [val_vert, val_mat, val_zsmul, map_zsmul, map_sum,
    Cx.Hom.comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : A.deg i - B.deg j = n - m
  · rw [← mul_smul, ← Cx.sign_add, (by omega : n - m + B.deg j = A.deg i)]
  · simp [h i j hj]

def horiz (h : m + 1 = n) : A.Cochain P m →+ A.Cochain P n :=
  mat A.d (fun _ _ _ => A.d_deg _ _ (by omega))

lemma horiz_horiz (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    horiz g (horiz h x) = 0 := by
  ext
  simp only [horiz, val_mat]
  rw [← act_mat]
  simp

lemma vert_horiz (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    vert g (horiz h x) = -horiz g (vert h x) := by
  unfold horiz
  convert vert_mat h g A.d (fun _ _ _ => A.d_deg _ _ (by omega))
    (fun _ _ _ => A.d_deg _ _ (by omega)) x using 1
  all_goals try with_reducible_and_instances rfl
  rw [show m - l = 1 by omega, Cx.sign_one, neg_one_smul]

end Cochain
open Cochain

/-- Total cochains on a cell for a presheaf complex. -/
@[implicit_reducible] def coh (A : Cell C) (P : Cᵒᵖ ⥤ Cx) : Cx where
  E n := .of (A.Cochain P n)
  d h := show A.Cochain P _ →+ A.Cochain P _ from horiz h + vert h
  d_d {i j k} h g x := by
    change A.Cochain P i at x
    simp [vert_vert, horiz_horiz, vert_horiz]

@[ext] lemma coh_ext {x y : (A.coh P).E n} (h : ∀ i q, x.val i q = y.val i q) : x = y :=
  Cochain.ext h

@[simp] lemma val_zero (i q) : (0 : (A.coh P).E n).val i q = 0 := rfl
@[simp] lemma val_add (x y : (A.coh P).E n) (i q) :
    (x + y).val i q = x.val i q + y.val i q := rfl
@[simp] lemma val_neg (x : (A.coh P).E n) (i q) :
    (-x).val i q = -x.val i q := rfl
@[simp] lemma val_sub (x y : (A.coh P).E n) (i q) :
    (x - y).val i q = x.val i q - y.val i q := rfl
@[simp] lemma val_nsmul (a : ℕ) (x : (A.coh P).E n) (i q) :
    (a • x).val i q = a • x.val i q := rfl
@[simp] lemma val_zsmul (a : ℤ) (x : (A.coh P).E n) (i q) :
    (a • x).val i q = a • x.val i q := rfl

def ev (A : Cell C) (P : Cᵒᵖ ⥤ Cx) (n : ℤ) (i : A.ι) (q : ℤ) :
    (A.coh P).E n →+ (P.obj (op (A.X i))).E q where
  toFun x := x.val i q
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma ev_apply (x : (A.coh P).E n) (i q) : A.ev P n i q x = x.val i q := rfl

@[simp] lemma val_sum {ι : Type*} (s : Finset ι) (x : ι → (A.coh P).E n) (i q) :
    (∑ a ∈ s, x a).val i q = ∑ a ∈ s, (x a).val i q := map_sum (A.ev P n i q) x s

lemma val_d (h : m + 1 = n) (x : (A.coh P).E m) (i q) :
    ((A.coh P).d h x).val i q =
      ∑ j, (act P (A.d i j)).f q (x.val j q) +
      Cx.sign (A.deg i) • (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q-1)) :=
  rfl

lemma val_d' (h : m + 1 = n) (x : (A.coh P).E m) (i) {q q' : ℤ} (hq : q + 1 = q') :
    ((A.coh P).d h x).val i q' =
      ∑ j, (act P (A.d i j)).f q' (x.val j q') +
      Cx.sign (A.deg i) • (P.obj (op (A.X i))).d hq (x.val i q) := by
  obtain rfl : q = q' - 1 := by omega
  rfl

variable (P)

def Cochain.pull (f : A ⟶ B) (n : ℤ) : B.Cochain P n →+ A.Cochain P n :=
  mat f.f (fun _ _ _ => f.f_deg _ _ (by omega))

lemma Cochain.vert_pull (f : A ⟶ B) (h : m + 1 = n) (x : B.Cochain P m) :
    vert h (pull P f m x) = pull P f n (vert h x) := by
  unfold pull
  convert vert_mat h h f.f (fun _ _ _ => f.f_deg _ _ (by omega))
    (fun _ _ _ => f.f_deg _ _ (by omega)) x using 1
  all_goals try with_reducible_and_instances rfl
  rw [sub_self, Cx.sign_zero, one_smul]

lemma Cochain.horiz_pull (f : A ⟶ B) (h : m + 1 = n) (x : B.Cochain P m) :
    horiz h (pull P f m x) = pull P f n (horiz h x) := by
  ext
  simp only [horiz, pull, val_mat]
  rw [← act_mat, ← act_mat]
  simp_rw [f.comm]

/-- Pullback of cochains. -/
def pull (f : A ⟶ B) : B.coh P ⟶ A.coh P where
  f n := Cochain.pull P f n
  comm h x :=
    show horiz h (Cochain.pull P f _ x) + vert h (Cochain.pull P f _ x) =
      Cochain.pull P f _ (horiz h x + vert h x) from
    by rw [map_add, horiz_pull, vert_pull]

lemma val_pull (f : A ⟶ B) (x : (B.coh P).E n) (i q) :
    ((Cell.pull P f).f n x).val i q = ∑ j, (act P (f.f i j)).f q (x.val j q) := rfl

@[simp] lemma pull_id (A : Cell C) : pull P (𝟙 A) = 𝟙 _ := by
  ext; simp [val_pull]

@[simp] lemma pull_comp (f : A ⟶ B) (g : B ⟶ D) :
    pull P (f ≫ g) = pull P g ≫ pull P f := by
  ext
  simp only [val_pull, comp_f, Cx.comp_f, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [act_mat]

@[simp] lemma pull_zero : pull P (0 : A ⟶ B) = 0 := by
  ext; simp [val_pull]

@[simp] lemma pull_add (f g : A ⟶ B) :
    pull P (f + g) = pull P f + pull P g := by
  ext; simp [val_pull, Finset.sum_add_distrib]

def pullAdd : (A ⟶ B) →+ (B.coh P ⟶ A.coh P) where
  toFun := pull P
  map_zero' := pull_zero P
  map_add' := pull_add P

@[simp] lemma pullAdd_apply (f : A ⟶ B) : pullAdd P f = pull P f := rfl

@[simp] lemma pull_neg (f : A ⟶ B) : pull P (-f) = -pull P f :=
  map_neg (pullAdd P) f

@[simp] lemma pull_sub (f g : A ⟶ B) : pull P (f - g) = pull P f - pull P g :=
  map_sub (pullAdd P) f g

@[simp] lemma pull_nsmul (n : ℕ) (f : A ⟶ B) : pull P (n • f) = n • pull P f :=
  map_nsmul (pullAdd P) n f

@[simp] lemma pull_zsmul (n : ℤ) (f : A ⟶ B) : pull P (n • f) = n • pull P f :=
  map_zsmul (pullAdd P) n f

def cohFunctor : (Cell C)ᵒᵖ ⥤ Cx where
  obj A := A.unop.coh P
  map f := pull P f.unop
  map_id _ := pull_id P _
  map_comp _ _ := pull_comp P _ _

def pullIso (e : A ≅ B) : B.coh P ≅ A.coh P where
  hom := pull P e.hom
  inv := pull P e.inv
  hom_inv_id := by rw [← pull_comp, e.inv_hom_id, pull_id]
  inv_hom_id := by rw [← pull_comp, e.hom_inv_id, pull_id]

@[simp] lemma pullIso_hom (e : A ≅ B) : (pullIso P e).hom = pull P e.hom := rfl
@[simp] lemma pullIso_inv (e : A ≅ B) : (pullIso P e).inv = pull P e.inv := rfl

instance instIsIsoCxPull (f : A ⟶ B) [IsIso f] : IsIso (pull P f) := (pullIso P (asIso f)).isIso_hom

end Cell
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MixedTate_Cell_Ops
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instSubsingletonCarrierEOfHSubIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.pi.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.prod.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.shift.instSubsingletonCarrierEOfHAddInt _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HEquiv_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_inverse_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.inverse_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindexH_H _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindex_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_shiftLeft _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.bdry_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.cycle_reindex _root_.OAI.NumberTheory.Transcendence.Cx.d_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_inv _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_inv _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_reindex _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_cl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_smul _root_.OAI.NumberTheory.Transcendence.Cx.reindex_d _root_.OAI.NumberTheory.Transcendence.Cx.reindex_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindex_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindex_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindex_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_symm_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.bdry_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.reindexH_HEquiv _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.desc_f _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operations on cells

Basic constructions `empty`, `single`, `shift`, `cone`.
Also permuting the indices: `Cell.diag` constructs a morphism,
`Cell.diagIso` constructs an isomorphism.

Constructions of *cells* (not necessarily their morphisms) usually have
`@[implicit_reducible]` + `simp` projection rules for `ι`, `deg`, `X`.
This is useful e.g. for rewriting sums indexed by the cells of a cone.

Tips:
* Try `ext (i|i) (k|k) <;> simp [Cell.comp_f, Fintype.sum_sum_type]`
  for morphism identities between cones.
* When `rw [h]` for e.g. a sum lemma seems to miss an obvious match, try
  `rw (transparency := .instances) [h]`, or apply as term.
* When creating new `simp` lemmas on entries of a morphism from/to
  `Cell.cone` (cases inl/inr), it's helpful to replace `Sum.inl` in
  the LHS by `@Sum.inl (no_index _) (no_index _)`; similarly `inr`.
  This is only to help simp when later using these in the presence of
  nested cones and similar operations, since the types will have
  simplified. Or use `rw`.
* Avoid clash with other namespaces called `Hom`,
  `Functor`, `cone`, etc. In particular
  `comp` in this file refers to `OAI.NumberTheory.Transcendence.ZArrow.comp`.
-/

section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cell
open ZArrow

universe v u w
variable {C : Type u} [Category.{v} C] {A B D : Cell C}

section diag

/-- The row of `f` at `i` has only one possibly nonzero entry `a`, at column `j`. -/
structure Hom.Row (f : A ⟶ B) (i : A.ι) (j : B.ι) (a : A.X i ⟶ℤ B.X j) : Prop where
  eq : f.f i j = a
  off (k : B.ι) : k ≠ j → f.f i k = 0

namespace Hom.Row

variable {f : A ⟶ B} {i : A.ι} {j : B.ι} {a : A.X i ⟶ℤ B.X j}

lemma entry (h : f.Row i j a) (k : B.ι) :
    f.f i k = _root_.OAI.NumberTheory.Transcendence.ZArrow.comp a (delta B.X j k) := by
  obtain rfl | ne := eq_or_ne j k
  · simp [h.eq]
  · simp [ne, h.off _ (Ne.symm ne)]

lemma unique {g : A ⟶ B} (h : f.Row i j a) (h' : g.Row i j a) (k : B.ι) :
    f.f i k = g.f i k := by rw [h.entry, h'.entry]

lemma comp_entry (h : f.Row i j a) (g : B ⟶ D) (k : D.ι) :
    (f ≫ g).f i k = _root_.OAI.NumberTheory.Transcendence.ZArrow.comp a (g.f j k) := by
  rw [comp_f, Fintype.sum_eq_single j (fun l hl => by simp [h.off _ hl]), h.eq]

lemma id (i : A.ι) : Hom.Row (𝟙 A) i i (of (𝟙 _)) := by
  exact ⟨by simp, fun _ h => by simp [Ne.symm h]⟩

lemma comp {g : B ⟶ D} {k : D.ι} {b : B.X j ⟶ℤ D.X k}
    (h : f.Row i j a) (h' : g.Row j k b) :
    (f ≫ g).Row i k (comp a b) where
  eq := by rw [h.comp_entry, h'.eq]
  off _ hk := by rw [h.comp_entry, h'.off _ hk, comp_zero]

lemma val_pull (h : f.Row i j a) {P : Cᵒᵖ ⥤ Cx.{w}} {n : ℤ} (x : (B.coh P).E n) (q : ℤ) :
    ((pull P f).f n x).val i q = (act P a).f q (x.val j q) := by
  rw [Cell.val_pull, Fintype.sum_eq_single j (fun l hl => by simp [h.off _ hl]), h.eq]

end Hom.Row

/-- Diagonal morphism along an index equivalence. -/
def diag (e : A.ι ≃ B.ι) (a : ∀ i, A.X i ⟶ℤ B.X (e i))
    (deg : ∀ i, A.deg i = B.deg (e i))
    (comm : ∀ i j, comp (a i) (B.d (e i) (e j)) = comp (A.d i j) (a j)) :
    A ⟶ B where
  f i k := comp (a i) (delta B.X (e i) k)
  f_deg i k h := by
    rw [deg] at h
    simp [ne_of_apply_ne _ h]
  comm i k := by
    obtain ⟨j, rfl⟩ := e.surjective k
    rw [Fintype.sum_eq_single (e i) (fun k hk => by simp [Ne.symm hk]),
      Fintype.sum_eq_single j (fun l hl => by simp [e.injective.ne hl])]
    simpa using comm i j

lemma diag_f (e : A.ι ≃ B.ι) (a : ∀ i, A.X i ⟶ℤ B.X (e i)) (deg comm) (i j) :
    (diag e a deg comm).f i j = comp (a i) (delta B.X (e i) j) := rfl

lemma diag_row (e : A.ι ≃ B.ι) (a : ∀ i, A.X i ⟶ℤ B.X (e i)) (deg comm) (i) :
    (diag e a deg comm).Row i (e i) (a i) :=
  ⟨by simp [diag_f], fun _ h => by simp [diag_f, Ne.symm h]⟩

variable (e : A.ι ≃ B.ι) (a : ∀ i, A.X i ⟶ℤ B.X (e i)) (b : ∀ i, B.X (e i) ⟶ℤ A.X i)
  (deg : ∀ i, A.deg i = B.deg (e i))
  (comm : ∀ i j, comp (a i) (B.d (e i) (e j)) = comp (A.d i j) (a j))
  (ab : ∀ i, comp (a i) (b i) = of (𝟙 _)) (ba : ∀ i, comp (b i) (a i) = of (𝟙 _))

/-- Diagonal morphism along the inverse equivalence. -/
def diagBack (comm' : ∀ i j, comp (b i) (A.d i j) = comp (B.d (e i) (e j)) (b j)) :
    B ⟶ A where
  f k j := comp (delta B.X k (e j)) (b j)
  f_deg k j h := by
    rw [deg] at h
    simp [ne_of_apply_ne _ h]
  comm k j := by
    obtain ⟨i, rfl⟩ := e.surjective k
    rw [Fintype.sum_eq_single i (fun l hl => by simp [e.injective.ne (Ne.symm hl)]),
      Fintype.sum_eq_single (e j) (fun _ h => by simp [h])]
    simpa using comm' i j

lemma diagBack_row (hc) (i) :
    (diagBack e b deg hc).Row (e i) i (b i) :=
  ⟨by simp [diagBack], fun _ h => by simp [diagBack, e.injective.ne (Ne.symm h)]⟩

/-- Diagonal isomorphism along an index equivalence. -/
def diagIso : A ≅ B where
  hom := diag e a deg comm
  inv := diagBack e b deg (fun i j => by
    rw [← comp_id (A.d i j), ← ab j, ← assoc (A.d i j), ← comm,
      ← assoc, ← assoc, ba, id_comp])
  hom_inv_id := Hom.ext fun i _ =>
    ((diag_row e a deg comm i).comp (diagBack_row ..)).unique
      (by rw [ab]; exact Hom.Row.id _) _
  inv_hom_id := by
    ext k l
    obtain ⟨i, rfl⟩ := e.surjective k
    exact ((diagBack_row ..).comp (diag_row e a deg comm i)).unique
      (by rw [ba]; exact Hom.Row.id _) _

end diag

/-- Empty cell. -/
@[implicit_reducible] def empty (C : Type u) [Category.{v} C] : Cell C where
  ι := Empty
  deg i := Empty.elim i
  X i := Empty.elim i
  d i := Empty.elim i
  d_deg i := Empty.elim i
  dd i := Empty.elim i

@[simp] lemma empty_ι : (empty C).ι = Empty := rfl

instance instSubsingletonHomEmpty : Subsingleton (empty C ⟶ A) := ⟨fun _ _ => by ext i; cases i⟩
instance instSubsingletonHomEmpty_1 : Subsingleton (A ⟶ empty C) := ⟨fun _ _ => by ext i j; cases j⟩

instance instSubsingletonCarrierECohEmpty (P : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    Subsingleton (((empty C).coh P).E n) := ⟨fun _ _ => by ext i; cases i⟩

/-- Single cell (degree zero). -/
@[implicit_reducible] def single (X : C) : Cell C where
  ι := Unit
  deg _ := 0
  X _ := X
  d _ _ := 0
  d_deg _ _ _ := rfl
  dd := by simp

@[simp] lemma single_ι (X : C) : (single X).ι = Unit := rfl
@[simp] lemma single_deg (X : C) (i : Unit) : (single X).deg i = 0 := rfl
@[simp] lemma single_X (X : C) (i : Unit) : (single X).X i = X := rfl
@[simp] lemma single_d (X : C) (i j : Unit) : (single X).d i j = 0 := rfl

section single
variable {X Y Z : C}

/-- Single-cell arrow from a formal sum. -/
def singleZ (f : X ⟶ℤ Y) : single X ⟶ single Y where
  f _ _ := f
  f_deg _ _ h := (h rfl).elim
  comm := by simp

@[simp] lemma singleZ_f (f : X ⟶ℤ Y) (i j : Unit) : (singleZ f).f i j = f := rfl

@[simp] lemma singleZ_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    singleZ (comp f g) = singleZ f ≫ singleZ g := by ext; simp [comp_f]

def singleEquiv : (X ⟶ℤ Y) ≃+ (single X ⟶ single Y) where
  toFun := singleZ
  map_add' _ _ := rfl
  invFun f := f.f () ()
  left_inv _ := rfl
  right_inv _ := by ext; rfl

@[simp] lemma singleEquiv_apply (f : X ⟶ℤ Y) : singleEquiv f = singleZ f := rfl

def singleMap (f : X ⟶ Y) : single X ⟶ single Y := singleZ (of f)

@[simp] lemma singleMap_f (f : X ⟶ Y) (i j : Unit) : (singleMap f).f i j = of f := rfl

@[simp] lemma singleMap_id (X : C) : singleMap (𝟙 X) = 𝟙 _ := by
  ext ⟨⟩ ⟨⟩
  simp

@[simp] lemma singleZ_of (f : X ⟶ Y) : singleZ (of f) = singleMap f := rfl

@[simp] lemma singleMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    singleMap (f ≫ g) = singleMap f ≫ singleMap g := by
  simpa using singleZ_comp (of f) (of g)

@[simp] lemma singleZ_zero : singleZ (0 : X ⟶ℤ Y) = 0 := rfl
@[simp] lemma singleZ_add (f g : X ⟶ℤ Y) : singleZ (f + g) = singleZ f + singleZ g := rfl
@[simp] lemma singleZ_sub (f g : X ⟶ℤ Y) : singleZ (f - g) = singleZ f - singleZ g := rfl
@[simp] lemma singleZ_neg (f : X ⟶ℤ Y) : singleZ (-f) = -singleZ f := rfl
@[simp] lemma singleZ_nsmul (f : X ⟶ℤ Y) (n : ℕ) : singleZ (n • f) = n • singleZ f := rfl
@[simp] lemma singleZ_zsmul (f : X ⟶ℤ Y) (n : ℤ) : singleZ (n • f) = n • singleZ f := rfl

@[implicit_reducible]
def singleFunctor (C : Type u) [Category.{v} C] : C ⥤ Cell C where
  obj := single
  map := singleMap
  map_id := singleMap_id
  map_comp := singleMap_comp

@[simp] lemma singleFunctor_obj (X : C) : (singleFunctor C).obj X = single X := rfl
@[simp] lemma singleFunctor_map (f : X ⟶ Y) : (singleFunctor C).map f = singleMap f := rfl

instance instIsIsoSingleMap (f : X ⟶ Y) [IsIso f] : IsIso (singleMap f) :=
  inferInstanceAs (IsIso ((singleFunctor C).map f))

def singleIso (e : X ≅ Y) : single X ≅ single Y := (singleFunctor C).mapIso e

@[simp] lemma singleIso_hom (e : X ≅ Y) : (singleIso e).hom = singleMap e.hom := rfl
@[simp] lemma singleIso_inv (e : X ≅ Y) : (singleIso e).inv = singleMap e.inv := rfl

end single

/-! ## Shifts -/

/-- Positive shift increases cell degrees. -/
@[implicit_reducible]
def shift (A : Cell C) (n : ℤ) : Cell C where
  ι := A.ι
  deg i := A.deg i + n
  X := A.X
  d i j := Cx.sign n • A.d i j
  d_deg i j h := by simp [A.d_deg i j (by omega)]
  dd := by simp

section shift
variable (A) (n : ℤ)
@[simp] lemma shift_ι : (A.shift n).ι = A.ι := rfl
@[simp] lemma shift_deg (i : A.ι) : (A.shift n).deg i = A.deg i + n := rfl
@[simp] lemma shift_X : (A.shift n).X = A.X := rfl
@[simp] lemma shift_d (i j : A.ι) : (A.shift n).d i j = Cx.sign n • A.d i j := rfl

variable {A}

def shiftMap (f : A ⟶ B) (n : ℤ) : A.shift n ⟶ B.shift n where
  f := f.f
  f_deg i j h := f.f_deg i j (by simpa using h)
  comm := by simp [← Finset.smul_sum, f.comm]

@[simp] lemma shiftMap_f (f : A ⟶ B) : (shiftMap f n).f = f.f := rfl
@[simp] lemma shiftMap_id (A : Cell C) : shiftMap (𝟙 A) n = 𝟙 _ := rfl
@[simp] lemma shiftMap_comp (f : A ⟶ B) (g : B ⟶ D) :
    shiftMap (f ≫ g) n = shiftMap f n ≫ shiftMap g n := rfl
@[simp] lemma shiftMap_zero : shiftMap (0 : A ⟶ B) n = 0 := rfl
@[simp] lemma shiftMap_add (f g : A ⟶ B) : shiftMap (f + g) n = shiftMap f n + shiftMap g n := rfl
@[simp] lemma shiftMap_neg (f : A ⟶ B) : shiftMap (-f) n = -shiftMap f n := rfl
@[simp] lemma shiftMap_sub (f g : A ⟶ B) : shiftMap (f - g) n = shiftMap f n - shiftMap g n := rfl
@[simp] lemma shiftMap_nsmul (f : A ⟶ B) (m : ℕ) : shiftMap (m • f) n = m • shiftMap f n := rfl
@[simp] lemma shiftMap_zsmul (f : A ⟶ B) (m : ℤ) : shiftMap (m • f) n = m • shiftMap f n := rfl

@[implicit_reducible] def shifting (C : Type u) [Category.{v} C] (n : ℤ) : Cell C ⥤ Cell C where
  obj A := A.shift n
  map f := shiftMap f n
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma shifting_obj : (shifting C n).obj A = A.shift n := rfl
@[simp] lemma shifting_map (f : A ⟶ B) : (shifting C n).map f = shiftMap f n := rfl

def shiftIso (e : A ≅ B) (n : ℤ) : A.shift n ≅ B.shift n := (shifting C n).mapIso e

@[simp] lemma shiftIso_hom (e : A ≅ B) : (shiftIso e n).hom = shiftMap e.hom n := rfl
@[simp] lemma shiftIso_inv (e : A ≅ B) : (shiftIso e n).inv = shiftMap e.inv n := rfl

instance instIsIsoShiftMap (f : A ⟶ B) [IsIso f] : IsIso (shiftMap f n) :=
  inferInstanceAs (IsIso ((shifting C n).map f))

/-- Identity matrix is an isomorphism when degrees and differentials
agree. This helper is useful when cells definitionally share the same
indices and underlying objects, and it avoids transport. -/
def sameIso (A : Cell C) {deg : A.ι → ℤ}
    {d : ∀ i j, A.X i ⟶ℤ A.X j} {dg dd}
    (h : ∀ i, A.deg i = deg i) (g : ∀ i j, A.d i j = d i j) :
    A ≅ Cell.mk A.ι deg A.X d dg dd where
  hom := {
    f := delta A.X
    f_deg := by simp [h]; exact fun _ _ hij => delta_of_ne _ (ne_of_apply_ne _ hij)
    comm := by intro i k; simp [g]
  }
  inv := {
    f := delta A.X
    f_deg := by simp [h]; exact fun _ _ hij => delta_of_ne _ (ne_of_apply_ne _ hij)
    comm := by intro i k; simp [g]
  }
  hom_inv_id := Hom.ext fun _ _ => delta_comp ..
  inv_hom_id := Hom.ext fun _ _ => delta_comp ..

def shiftZeroIso (A : Cell C) : A.shift 0 ≅ A :=
  sameIso _ (by simp) (by simp)

def shiftAddIso (A : Cell C) (m n : ℤ) :
    A.shift (m + n) ≅ (A.shift m).shift n :=
  sameIso _ (by simp [add_assoc]) (by simp [Cx.sign_add, ← mul_smul, mul_comm])

@[simp] lemma shiftZeroIso_hom_f : A.shiftZeroIso.hom.f = delta A.X := rfl
@[simp] lemma shiftZeroIso_inv_f : A.shiftZeroIso.inv.f = delta A.X := rfl
@[simp] lemma shiftAddIso_hom_f (m n : ℤ) : (A.shiftAddIso m n).hom.f = delta A.X := rfl
@[simp] lemma shiftAddIso_inv_f (m n : ℤ) : (A.shiftAddIso m n).inv.f = delta A.X := rfl

/-- Moving a shift across Hom. Both directions are identity matrices
on entries. -/
def slide (m n : ℤ) (h : m + n = 0) :
    (A.shift m ⟶ B) ≃+ (A ⟶ B.shift n) where
  toFun f :=
    { f := f.f
      f_deg := fun i j hij => f.f_deg _ _ (by simp at hij ⊢; omega)
      comm := by
        intro i k
        simp only [shift_d, comp_zsmul, ← Finset.smul_sum]
        erw [f.comm i k]
        simp [show m = -n by omega, ← Finset.smul_sum] }
  invFun f :=
    { f := f.f
      f_deg := fun i j hij => f.f_deg _ _ (by simp at hij ⊢; omega)
      comm := by
        intro i k
        simp only [shift_d, zsmul_comp, ← Finset.smul_sum]
        erw [← f.comm i k]
        simp [show m = -n by omega, ← Finset.smul_sum] }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma slide_f (m n) (h) (f : A.shift m ⟶ B) : (slide m n h f).f = f.f := rfl
@[simp] lemma slide_symm_f (m n) (h) (f : A ⟶ B.shift n) :
    ((slide m n h).symm f).f = f.f := rfl

end shift

/-! ## Mapping cone -/
open Sum (inl inr)

-- Hide the type arguments from discrimination tree indexing; they
-- change when simplifying e.g. `(cone f).ι` to a sum type.
local notation "inl₀" => @Sum.inl (no_index _) (no_index _)
local notation "inr₀" => @Sum.inr (no_index _) (no_index _)

/-- Mapping cone; domain cells indexed by inl. Differential blocks
(redirection notation): LL `-d`, LR `f`, RL `0`, RR `d`. -/
@[implicit_reducible]
def cone (f : A ⟶ B) : Cell C where
  ι := A.ι ⊕ B.ι
  deg := Sum.rec (fun i => A.deg i + 1) B.deg
  X := Sum.rec A.X B.X
  d := Sum.rec
    (fun i => Sum.rec (fun j => -A.d i j) (f.f i))
    (fun i => Sum.rec (fun _ => 0) (B.d i))
  d_deg := by
    rintro (i|i) (j|j) h
    · simp at h
      simp [A.d_deg i j h]
    · simp at h
      exact f.f_deg i j h
    · rfl
    · exact B.d_deg i j h
  dd := by
    rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type, f.comm]

section cone
variable (f : A ⟶ B)
@[simp] lemma cone_ι : (cone f).ι = (A.ι ⊕ B.ι) := rfl
@[simp] lemma cone_deg_inl (i) : (cone f).deg (inl₀ i) = A.deg i + 1 := rfl
@[simp] lemma cone_deg_inr (i) : (cone f).deg (inr₀ i) = B.deg i := rfl
@[simp] lemma cone_X_inl (i) : (cone f).X (inl₀ i) = A.X i := rfl
@[simp] lemma cone_X_inr (i) : (cone f).X (inr₀ i) = B.X i := rfl
@[simp] lemma cone_d_inl_inl (i j) : (cone f).d (inl₀ i) (inl₀ j) = -A.d i j := rfl
@[simp] lemma cone_d_inl_inr (i j) : (cone f).d (inl₀ i) (inr₀ j) = f.f i j := rfl
@[simp] lemma cone_d_inr_inl (i j) : (cone f).d (inr₀ i) (inl₀ j) = 0 := rfl
@[simp] lemma cone_d_inr_inr (i j) : (cone f).d (inr₀ i) (inr₀ j) = B.d i j := rfl


@[simp] lemma cone_delta_inl (i j) :
    delta (ι := no_index (_)) (cone f).X (inl i) (inl j) = delta A.X i j := by
  obtain rfl | ne := eq_or_ne i j <;> simp_all
@[simp] lemma cone_delta_inr (i j) :
    delta (ι := no_index (_)) (cone f).X (inr i) (inr j) = delta B.X i j := by
  obtain rfl | ne := eq_or_ne i j <;> simp_all

/-- Inclusion into mapping cone. -/
def inCone : B ⟶ cone f where
  f i := Sum.rec (fun _ => 0) (delta B.X i)
  f_deg := by
    rintro i (j|j) h
    · rfl
    · simp at h
      simp [ne_of_apply_ne _ h]
  comm := by
    rintro i (k|k) <;> simp [Fintype.sum_sum_type]

/-- Projection from mapping cone, positive sign. -/
def πCone : cone f ⟶ A.shift 1 where
  f := Sum.rec (delta A.X) (fun _ _ => 0)
  f_deg := by
    rintro (i|i) j h
    · simp at h
      simp [ne_of_apply_ne _ h]
    · rfl
  comm := by
    rintro (i|i) k <;> simp [Fintype.sum_sum_type]

@[simp] lemma inCone_f_inl (i j) : (inCone f).f i (inl₀ j) = 0 := rfl
@[simp] lemma inCone_f_inr (i j) : (inCone f).f i (inr₀ j) = delta B.X i j := rfl
@[simp] lemma πCone_f_inl (i j) : (πCone f).f (inl₀ i) j = delta A.X i j := rfl
@[simp] lemma πCone_f_inr (i j) : (πCone f).f (inr₀ i) j = 0 := rfl

@[reassoc (attr := simp)] lemma inCone_πCone : inCone f ≫ πCone f = 0 := by
  ext; simp [comp_f, Fintype.sum_sum_type]

/-- Canonical descent through a cone when the composite is zero. -/
def coneDesc (g : B ⟶ D) (h : f ≫ g = 0) : cone f ⟶ D where
  f := Sum.rec (fun _ _ => 0) g.f
  f_deg := by
    rintro (i|i) j e
    · rfl
    · exact g.f_deg i j e
  comm := by
    rintro (i|i) k <;> simp [Fintype.sum_sum_type]
    · exact (congrArg (fun u => u.f i k) h).symm
    · exact g.comm i k

@[simp] lemma coneDesc_f_inl (g : B ⟶ D) (h) (i j) :
    (coneDesc f g h).f (inl₀ i) j = 0 := rfl
@[simp] lemma coneDesc_f_inr (g : B ⟶ D) (h) (i j) :
    (coneDesc f g h).f (inr₀ i) j = g.f i j := rfl

def coneLift (g : D ⟶ A.shift 1) (h : g ≫ shiftMap f 1 = 0) : D ⟶ cone f where
  f i := Sum.rec (g.f i) (fun _ => 0)
  f_deg := by
    rintro i (j|j) e
    · exact g.f_deg i j e
    · rfl
  comm := by
    rintro i (k|k) <;> simp [Fintype.sum_sum_type]
    · simpa using g.comm i k
    · exact congrArg (fun u => u.f i k) h

@[simp] lemma coneLift_f_inl (g : D ⟶ A.shift 1) (h) (i j) :
    (coneLift f g h).f i (inl₀ j) = g.f i j := rfl
@[simp] lemma coneLift_f_inr (g : D ⟶ A.shift 1) (h) (i j) :
    (coneLift f g h).f i (inr₀ j) = 0 := rfl

variable {A' B' : Cell C} (f' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
    (h : a ≫ f' = f ≫ b)

/-- Morphism between cones from a strict square. -/
def coneMap (h : a ≫ f' = f ≫ b) : cone f ⟶ cone f' where
  f := Sum.rec (fun i => Sum.rec (a.f i) (fun _ => 0))
    (fun i => Sum.rec (fun _ => 0) (b.f i))
  f_deg := by
    rintro (i|i) (j|j) e
    · exact a.f_deg i j (by simpa using e)
    · rfl
    · rfl
    · exact b.f_deg i j e
  comm := by
    rintro (i|i) (k|k) <;> simp [Fintype.sum_sum_type]
    · exact a.comm i k
    · exact congrArg (fun u => u.f i k) h
    · exact b.comm i k

@[simp] lemma coneMap_f_inl_inl (i j) :
    (coneMap f f' a b h).f (inl₀ i) (inl₀ j) = a.f i j := rfl
@[simp] lemma coneMap_f_inl_inr (i j) :
    (coneMap f f' a b h).f (inl₀ i) (inr₀ j) = 0 := rfl
@[simp] lemma coneMap_f_inr_inl (i j) :
    (coneMap f f' a b h).f (inr₀ i) (inl₀ j) = 0 := rfl
@[simp] lemma coneMap_f_inr_inr (i j) :
    (coneMap f f' a b h).f (inr₀ i) (inr₀ j) = b.f i j := rfl

@[simp] lemma coneMap_id (h0) :
    coneMap f f (𝟙 _) (𝟙 _) h0 = 𝟙 _ := by
  ext (i|i) (j|j) <;> simp

end cone

/-- Cell of a pair `(X, Y)` (argument the map `Y ⟶ X`). -/
abbrev pair {X Y : C} (f : Y ⟶ X) : Cell C := cone (singleMap f)

end OAI.NumberTheory.Transcendence.Cell
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MixedTate_Cell_Map
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applying functors to cells

* `ZArrow.mapZ`.
* `A.map F`, `Cell.mapMap F f`, `A.mapTrans τ`, `A.mapCompIso F G`.
* `mapSingleIso`, `mapConeIso`, `mapPairIso`, `mapShiftIso`.

Also API `Cell.Hom.Spot` asserting a matrix has given `ij`
entry, isolated in both row and column. This composes and is
preserved by many operations. Handy for coherence checks: reduce
to comparing entries by `ext`, then compute composite `Spot`s
and use `.compare`, `.post`, `.pre`. See e.g. `mapTrans_naturality`.

Tip: when composing spot facts, give the morphism and index
explicitly in the `*_spot` facts (so elaboration doesn't try
inferring a morphism from reduced entries). For coherence
related to map composition, consider
`attribute [local implicit_reducible] CategoryTheory.Functor.comp CategoryTheory.Functor.id`
`attribute [local simp] Cell.functor_comp_obj Cell.functor_id_obj`.
-/

section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence

universe v u v' u' v'' u''
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]


/-- Version of `Functor.comp_obj` for dsimp, to use with
`attribute [local implicit_reducible] CategoryTheory.Functor.comp`. -/
lemma Cell.functor_comp_obj (F : C ⥤ D) (G : D ⥤ E) (X : C) :
    (F ⋙ G).obj X = G.obj (F.obj X) := rfl
lemma Cell.functor_id_obj (X : C) : (𝟭 C).obj X = X := rfl
attribute [local simp] Cell.functor_comp_obj Cell.functor_id_obj

namespace ZArrow
variable (F : C ⥤ D) {X Y Z : C}

def mapZAdd : (X ⟶ℤ Y) →+ (F.obj X ⟶ℤ F.obj Y) := FreeAbelianGroup.map F.map

/-- Applying a functor to formal sums. -/
def mapZ (f : X ⟶ℤ Y) : F.obj X ⟶ℤ F.obj Y := mapZAdd F f

@[simp] lemma mapZAdd_apply (f : X ⟶ℤ Y) : mapZAdd F f = mapZ F f := rfl

@[simp] lemma mapZ_zero : mapZ F (0 : X ⟶ℤ Y) = 0 := map_zero (mapZAdd F)
@[simp] lemma mapZ_add (f g : X ⟶ℤ Y) : mapZ F (f + g) = mapZ F f + mapZ F g :=
  map_add (mapZAdd F) f g
@[simp] lemma mapZ_sub (f g : X ⟶ℤ Y) : mapZ F (f - g) = mapZ F f - mapZ F g :=
  map_sub (mapZAdd F) f g
@[simp] lemma mapZ_neg (f : X ⟶ℤ Y) : mapZ F (-f) = -mapZ F f := map_neg (mapZAdd F) f
@[simp] lemma mapZ_nsmul (n : ℕ) (f : X ⟶ℤ Y) : mapZ F (n • f) = n • mapZ F f :=
  map_nsmul (mapZAdd F) n f
@[simp] lemma mapZ_zsmul (n : ℤ) (f : X ⟶ℤ Y) : mapZ F (n • f) = n • mapZ F f :=
  map_zsmul (mapZAdd F) n f

@[simp] lemma mapZ_of (f : X ⟶ Y) : mapZ F (of f) = of (F.map f) :=
  FreeAbelianGroup.map_of_apply _

@[simp] lemma mapZ_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    mapZ F (comp f g) = comp (mapZ F f) (mapZ F g) := by
  induction f using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction g using FreeAbelianGroup.induction_on <;> simp_all

@[simp] lemma mapZ_delta {ι : Type*} (X : ι → C) (i j : ι) :
    mapZ F (delta X i j) = delta (fun i => F.obj (X i)) i j := by
  obtain rfl | ne := eq_or_ne i j <;> simp_all

@[simp] lemma id_mapZ (f : X ⟶ℤ Y) : mapZ (𝟭 C) f = f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

@[simp] lemma comp_mapZ (G : D ⥤ E) (f : X ⟶ℤ Y) :
    mapZ (F ⋙ G) f = mapZ G (mapZ F f) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma naturality {F G : C ⥤ D} (τ : F ⟶ G) (f : X ⟶ℤ Y) :
    comp (mapZ F f) (of (τ.app Y)) = comp (of (τ.app X)) (mapZ G f) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma mapZ_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ℤ Y)) :
    mapZ F (∑ i ∈ s, f i) = ∑ i ∈ s, mapZ F (f i) :=
  map_sum (mapZAdd F) f s

end ZArrow

namespace Cell
open ZArrow

variable {A B L : Cell C}

/-- An entry isolated in both row and column. -/
structure Hom.Spot (f : A ⟶ B) (i : A.ι) (j : B.ι) (a : A.X i ⟶ℤ B.X j) : Prop
    extends Hom.Row f i j a where
  off' (k : A.ι) : k ≠ i → f.f k j = 0

section diag
variable (e : A.ι ≃ B.ι) (a : ∀ i, A.X i ⟶ℤ B.X (e i)) (b : ∀ i, B.X (e i) ⟶ℤ A.X i)

lemma diag_spot (deg comm) (i) : (diag e a deg comm).Spot i (e i) (a i) :=
  ⟨diag_row .., fun _ hk => by simp [diag_f, e.injective.ne hk]⟩

end diag

/-- Apply a functor. -/
@[implicit_reducible] def map (A : Cell C) (F : C ⥤ D) : Cell D where
  ι := A.ι
  deg := A.deg
  X i := F.obj (A.X i)
  d i j := mapZ F (A.d i j)
  d_deg i j h := by rw [A.d_deg i j h, mapZ_zero]
  dd := by simp [← mapZ_comp, ← mapZ_sum]

variable (F : C ⥤ D)

@[simp] lemma map_ι : (A.map F).ι = A.ι := rfl
@[simp] lemma map_deg : (A.map F).deg = A.deg := rfl
@[simp] lemma map_X : (A.map F).X = fun i => F.obj (A.X i) := rfl
@[simp] lemma map_d (i j) : (A.map F).d i j = mapZ F (A.d i j) := rfl

def mapMap (f : A ⟶ B) : A.map F ⟶ B.map F where
  f i j := mapZ F (f.f i j)
  f_deg i j h := by rw [f.f_deg i j h, mapZ_zero]
  comm := by simp [← mapZ_comp, ← mapZ_sum, f.comm]

@[simp] lemma mapMap_f (f : A ⟶ B) (i j) : (mapMap F f).f i j = mapZ F (f.f i j) := rfl
@[simp] lemma mapMap_id (A : Cell C) : mapMap F (𝟙 A) = 𝟙 _ := by ext; simp
@[simp] lemma mapMap_comp (f : A ⟶ B) (g : B ⟶ L) :
    mapMap F (f ≫ g) = mapMap F f ≫ mapMap F g := by
  ext; simp [comp_f, mapZ_sum]

@[simp] lemma mapMap_zero : mapMap F (0 : A ⟶ B) = 0 := by ext; simp
@[simp] lemma mapMap_add (f g : A ⟶ B) : mapMap F (f + g) = mapMap F f + mapMap F g := by
  ext; simp
@[simp] lemma mapMap_sub (f g : A ⟶ B) : mapMap F (f - g) = mapMap F f - mapMap F g := by
  ext; simp
@[simp] lemma mapMap_neg (f : A ⟶ B) : mapMap F (-f) = -mapMap F f := by ext; simp
@[simp] lemma mapMap_nsmul (n : ℕ) (f : A ⟶ B) :
    mapMap F (n • f) = n • mapMap F f := by ext; simp
@[simp] lemma mapMap_zsmul (n : ℤ) (f : A ⟶ B) :
    mapMap F (n • f) = n • mapMap F f := by ext; simp

@[implicit_reducible] def mapFunctor : Cell C ⥤ Cell D where
  obj A := A.map F
  map := mapMap F
  map_id := mapMap_id F
  map_comp := mapMap_comp F

@[simp] lemma mapFunctor_obj : (mapFunctor F).obj A = A.map F := rfl
@[simp] lemma mapFunctor_map (f : A ⟶ B) : (mapFunctor F).map f = mapMap F f := rfl

def mapIso (e : A ≅ B) : A.map F ≅ B.map F := (mapFunctor F).mapIso e

@[simp] lemma mapIso_hom (e : A ≅ B) : (mapIso F e).hom = mapMap F e.hom := rfl
@[simp] lemma mapIso_inv (e : A ≅ B) : (mapIso F e).inv = mapMap F e.inv := rfl

instance instIsIsoMapMap (f : A ⟶ B) [IsIso f] : IsIso (mapMap F f) :=
  (mapIso F (asIso f)).isIso_hom

section nat
variable (A) {F} {G H : C ⥤ D}

def mapTrans (τ : F ⟶ G) : A.map F ⟶ A.map G :=
  diag (Equiv.refl _) (fun i => of (τ.app (A.X i)))
    (fun _ => rfl) (fun i j => (naturality τ (A.d i j)).symm)

lemma mapTrans_spot (τ : F ⟶ G) (i) :
    (A.mapTrans τ).Spot i i (of (τ.app (A.X i))) := by
  unfold mapTrans
  exact diag_spot ..

end nat

/-! ## Comparison isomorphisms -/

def mapIdIso (A : Cell C) : A.map (𝟭 C) ≅ A :=
  sameIso _ (fun _ => rfl) (fun _ _ => id_mapZ _)

def mapCompIso (A : Cell C) (F : C ⥤ D) (G : D ⥤ E) :
    A.map (F ⋙ G) ≅ (A.map F).map G :=
  sameIso _ (fun _ => rfl) (fun _ _ => comp_mapZ _ _ _)

def mapShiftIso (A : Cell C) (F : C ⥤ D) (n : ℤ) :
    (A.shift n).map F ≅ (A.map F).shift n :=
  sameIso _ (fun _ => rfl) (fun _ _ => mapZ_zsmul _ _ _)

section
variable (A) (G : D ⥤ E) (n : ℤ)

@[simp] lemma mapIdIso_hom_f : (mapIdIso A).hom.f = delta A.X := rfl

@[simp] lemma mapIdIso_inv_f : (mapIdIso A).inv.f = delta A.X := rfl

@[simp] lemma mapCompIso_hom_f : (mapCompIso A F G).hom.f = delta ((A.map F).map G).X := rfl

@[simp] lemma mapCompIso_inv_f : (mapCompIso A F G).inv.f = delta ((A.map F).map G).X := rfl

@[simp] lemma mapShiftIso_hom_f : (mapShiftIso A F n).hom.f = delta (A.map F).X := rfl

@[simp] lemma mapShiftIso_inv_f : (mapShiftIso A F n).inv.f = delta (A.map F).X := rfl

variable {A}

@[reassoc] lemma mapIdIso_naturality (f : A ⟶ B) :
    mapMap (𝟭 C) f ≫ B.mapIdIso.hom = A.mapIdIso.hom ≫ f := by
  ext; simp [comp_f]

@[reassoc] lemma mapCompIso_naturality (f : A ⟶ B) :
    mapMap (F ⋙ G) f ≫ (B.mapCompIso F G).hom =
      (A.mapCompIso F G).hom ≫ mapMap G (mapMap F f) := by
  ext; simp [comp_f]

@[reassoc] lemma mapShiftIso_naturality (f : A ⟶ B) :
    mapMap F (shiftMap f n) ≫ (B.mapShiftIso F n).hom =
      (A.mapShiftIso F n).hom ≫ shiftMap (mapMap F f) n := by
  ext; simp [comp_f]

end

open Sum (inl inr)
local notation "inl₀" => @Sum.inl (no_index _) (no_index _)
local notation "inr₀" => @Sum.inr (no_index _) (no_index _)

section cone
variable (f : A ⟶ B)

def mapConeIso : (cone f).map F ≅ cone (mapMap F f) where
  hom :=
    { f := Sum.rec (fun i => Sum.rec (delta (A.map F).X i) (fun _ => 0))
        (fun i => Sum.rec (fun _ => 0) (delta (B.map F).X i))
      f_deg := by
        rintro (i|i) (j|j) h <;> simp at h ⊢ <;> simp [ne_of_apply_ne _ h]
      comm := by
        rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type] }
  inv :=
    { f := Sum.rec (fun i => Sum.rec (delta (A.map F).X i) (fun _ => 0))
        (fun i => Sum.rec (fun _ => 0) (delta (B.map F).X i))
      f_deg := by
        rintro (i|i) (j|j) h <;> simp at h ⊢ <;> simp [ne_of_apply_ne _ h]
      comm := by
        rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type] }
  hom_inv_id := by
    ext (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type] <;>
      obtain rfl | ne := eq_or_ne i j <;> simp_all
  inv_hom_id := by
    ext (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type]

@[simp] lemma mapConeIso_hom_f_inl_inl (i j) :
    (mapConeIso F f).hom.f (inl₀ i) (inl₀ j) = delta (A.map F).X i j := rfl
@[simp] lemma mapConeIso_hom_f_inl_inr (i j) :
    (mapConeIso F f).hom.f (inl₀ i) (inr₀ j) = 0 := rfl

@[simp] lemma mapConeIso_hom_f_inr_inl (i j) :
    (mapConeIso F f).hom.f (inr₀ i) (inl₀ j) = 0 := rfl
@[simp] lemma mapConeIso_hom_f_inr_inr (i j) :
    (mapConeIso F f).hom.f (inr₀ i) (inr₀ j) = delta (B.map F).X i j := rfl

@[simp] lemma mapConeIso_inv_f_inl_inl (i j) :
    (mapConeIso F f).inv.f (inl₀ i) (inl₀ j) = delta (A.map F).X i j := rfl
@[simp] lemma mapConeIso_inv_f_inl_inr (i j) :
    (mapConeIso F f).inv.f (inl₀ i) (inr₀ j) = 0 := rfl

@[simp] lemma mapConeIso_inv_f_inr_inl (i j) :
    (mapConeIso F f).inv.f (inr₀ i) (inl₀ j) = 0 := rfl
@[simp] lemma mapConeIso_inv_f_inr_inr (i j) :
    (mapConeIso F f).inv.f (inr₀ i) (inr₀ j) = delta (B.map F).X i j := rfl

@[reassoc] lemma map_inCone :
    mapMap F (inCone f) ≫ (mapConeIso F f).hom = inCone _ := by
  ext i (j|j) <;> simp [comp_f, Fintype.sum_sum_type]

@[reassoc] lemma map_πCone :
    mapMap F (πCone f) ≫ (A.mapShiftIso F 1).hom =
      (mapConeIso F f).hom ≫ πCone _ := by
  ext (i|i) j <;> simp [comp_f, Fintype.sum_sum_type]

@[reassoc] lemma mapConeIso_naturality {A' B' : Cell C}
    (f' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B') (h) :
    mapMap F (coneMap f f' a b h) ≫ (mapConeIso F f').hom =
      (mapConeIso F f).hom ≫ coneMap _ _ (mapMap F a) (mapMap F b)
        (by rw [← mapMap_comp, h, mapMap_comp]) := by
  ext (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type]

end cone

end Cell
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MixedTate_Cell_CohNat
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instSubsingletonCarrierEOfHSubIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.pi.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.prod.instSubsingletonCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.shift.instSubsingletonCarrierEOfHAddInt _root_.OAI.NumberTheory.Transcendence.Cx.single.instScalarOfModule _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HEquiv_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_inverse_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.inverse_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindexH_H _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindex_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_shiftLeft _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.bdry_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.cycle_reindex _root_.OAI.NumberTheory.Transcendence.Cx.d_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_inv _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_inv _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_reindex _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_cl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_smul _root_.OAI.NumberTheory.Transcendence.Cx.reindex_d _root_.OAI.NumberTheory.Transcendence.Cx.reindex_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindex_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindex_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindex_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.HEquiv_symm_cl _root_.OAI.NumberTheory.Transcendence.Cx.shift.bdry_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.cycle_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.reindexH_HEquiv _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.HEquiv_cl _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.desc_f _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Naturality of cell cochains, and scalars

* `A.cohNat (α : NatX P Q)` the induced map `A.coh P ⟶ₖ A.coh Q`.
  `A.cohTrans` categorical spelling (same universe).
* `A.cohMapIso F Q : (A.map F).coh Q ≅ A.coh (F.op ⋙ Q)`.
* `A.cohAlong F (α : NatX P (F.op ⋙ Q))` the map
  `A.coh P ⟶ₖ (A.map F).coh Q`.
* Scalar action instance `[ScalarF R P] → (A.coh P).Scalar R`.
-/

section
noncomputable section
open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence
open Cx (NatX ScalarF)

attribute [local simp] Cell.functor_comp_obj

universe v u v' u' v'' u'' w z t
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]
variable {P : Cᵒᵖ ⥤ Cx.{w}} {Q : Cᵒᵖ ⥤ Cx.{z}} {n : ℤ}

lemma Cell.functor_op_obj_op (F : C ⥤ D) (X : C) :
    F.op.obj (op X) = op (F.obj X) := rfl

attribute [local simp] Cell.functor_op_obj_op

/-- Like `ScalarF.comp`, avoiding instance wrappers.
To use effectively:
```
attribute [local simp] Cell.functor_comp_obj
attribute [local instance] ScalarF.comp'
```
-/
@[implicit_reducible]
def Cx.ScalarF.comp' (R : Type*) [Ring R] (F : D ⥤ C) (P : C ⥤ Cx) [ScalarF R P] :
    ScalarF R (F ⋙ P) where
  scalar i := (inferInstance : (P.obj (F.obj i)).Scalar R)
  linear f := ScalarF.linear (F.map f)

attribute [local instance] ScalarF.comp'

-- The syntactic shape of (P.obj _) changes after simp.
local notation "app₀" => @DFunLike.coe (no_index _) _ _ _

namespace ZArrow
variable {X Y : C}

@[simp] lemma act_of' (P : Cᵒᵖ ⥤ Cx) (f : X ⟶ Y) :
    app₀ (act P) (FreeAbelianGroup.of f) = P.map f.op := act_of P f

@[simp] lemma act_comp' (P : Cᵒᵖ ⥤ Cx) {Z : C} (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    app₀ (act P) (comp f g) = act P g ≫ act P f := act_comp P f g

lemma act_nat_apply (α : NatX P Q) (f : X ⟶ℤ Y) (x : (P.obj (op Y)).E n) :
    (act Q f).f n ((α.app _).f n x) = (α.app _).f n ((act P f).f n x) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*, α.naturality_apply]

lemma act_mapZ (Q : Dᵒᵖ ⥤ Cx.{z}) (F : C ⥤ D) (f : X ⟶ℤ Y) :
    app₀ (act Q) (mapZ F f) = act (F.op ⋙ Q) f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma act_linear (P : Cᵒᵖ ⥤ Cx.{w}) (R : Type*) [Ring R] [ScalarF R P] (f : X ⟶ℤ Y) :
    (act P f).Linear R := by
  induction f using FreeAbelianGroup.induction_on
  · rw [map_zero]; exact Cx.Hom.linear_zero
  · rw [act_of]; exact Cx.linear_map P _
  · rw [map_neg]; exact Cx.Hom.Linear.neg ‹_›
  · rw [map_add]; exact Cx.Hom.Linear.add ‹_› ‹_›

end ZArrow

namespace Cell
open ZArrow
variable (A : Cell C) {B : Cell C}

/-- Applying a natural transformation to cell cochains. -/
def cohNat (α : NatX P Q) : A.coh P ⟶ₖ A.coh Q where
  f n :=
    { toFun x :=
        ⟨fun i q => (α.app _).f q (x.val i q),
          fun i q h => by simp [x.supp i q h]⟩
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  comm h x := by ext; simp [val_d, act_nat_apply]

@[simp] lemma val_cohNat (α : NatX P Q) (x : (A.coh P).E n) (i q) :
    ((A.cohNat α).f n x).val i q = (α.app _).f q (x.val i q) := rfl

@[simp] lemma cohNat_id (P : Cᵒᵖ ⥤ Cx) :
    A.cohNat (.id P) = Cx.Hom.id _ := rfl

@[simp] lemma cohNat_comp {R : Cᵒᵖ ⥤ Cx} (β : NatX Q R) (α : NatX P Q) :
    A.cohNat (β.comp α) = (A.cohNat β).comp (A.cohNat α) := rfl

@[simp] lemma cohNat_zero : A.cohNat (0 : NatX P Q) = 0 := rfl
@[simp] lemma cohNat_add (α β : NatX P Q) : A.cohNat (α + β) = A.cohNat α + A.cohNat β := rfl
@[simp] lemma cohNat_sub (α β : NatX P Q) : A.cohNat (α - β) = A.cohNat α - A.cohNat β := rfl
@[simp] lemma cohNat_neg (α : NatX P Q) : A.cohNat (-α) = -A.cohNat α := rfl
@[simp] lemma cohNat_nsmul (k : ℕ) (α : NatX P Q) :
    A.cohNat (k • α) = k • A.cohNat α := rfl
@[simp] lemma cohNat_zsmul (k : ℤ) (α : NatX P Q) :
    A.cohNat (k • α) = k • A.cohNat α := rfl

lemma cohNat_naturality {A : Cell C} (α : NatX P Q) (f : A ⟶ B) :
    (pull Q f).comp (B.cohNat α) = (A.cohNat α).comp (pull P f) := by
  ext; simp [val_pull, act_nat_apply]

section
variable {Q R : Cᵒᵖ ⥤ Cx.{w}}

/-- Categorical version of `cohNat`. -/
def cohTrans (τ : P ⟶ Q) : A.coh P ⟶ A.coh Q := A.cohNat (.ofNatTrans τ)

@[simp] lemma cohTrans_toNatTrans (α : NatX P Q) :
    A.cohTrans α.toNatTrans = A.cohNat α := rfl

@[simp] lemma cohNat_ofNatTrans (τ : P ⟶ Q) :
    A.cohNat (.ofNatTrans τ) = A.cohTrans τ := rfl

@[simp] lemma val_cohTrans (τ : P ⟶ Q) (x : (A.coh P).E n) (i q) :
    ((A.cohTrans τ).f n x).val i q = (τ.app _).f q (x.val i q) := rfl

@[simp] lemma cohTrans_id : A.cohTrans (𝟙 P) = 𝟙 _ := rfl
@[simp] lemma cohTrans_comp (τ : P ⟶ Q) (υ : Q ⟶ R) :
    A.cohTrans (τ ≫ υ) = A.cohTrans τ ≫ A.cohTrans υ := rfl

@[reassoc] lemma cohTrans_naturality {A : Cell C} (τ : P ⟶ Q) (f : A ⟶ B) :
    pull P f ≫ A.cohTrans τ = B.cohTrans τ ≫ pull Q f :=
  (cohNat_naturality (.ofNatTrans τ) f).symm

@[implicit_reducible] def cohTransFunctor : (Cᵒᵖ ⥤ Cx.{w}) ⥤ Cx where
  obj := A.coh
  map := A.cohTrans
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma cohTransFunctor_obj : A.cohTransFunctor.obj P = A.coh P := rfl
@[simp] lemma cohTransFunctor_map (τ : P ⟶ Q) :
    A.cohTransFunctor.map τ = A.cohTrans τ := rfl

instance instIsIsoCxCohTransOfFunctorOpposite (τ : P ⟶ Q) [IsIso τ] : IsIso (A.cohTrans τ) :=
  inferInstanceAs (IsIso (A.cohTransFunctor.map τ))

def cohNatIso (e : P ≅ Q) : A.coh P ≅ A.coh Q := A.cohTransFunctor.mapIso e

@[simp] lemma cohNatIso_hom (e : P ≅ Q) : (A.cohNatIso e).hom = A.cohTrans e.hom := rfl
@[simp] lemma cohNatIso_inv (e : P ≅ Q) : (A.cohNatIso e).inv = A.cohTrans e.inv := rfl

end

/-! ## Comparing cochains on mapped cells -/

variable (F : C ⥤ D)

section
variable (Q : Dᵒᵖ ⥤ Cx.{z})

/-- Cochains on a mapped cell; identity on all entries. -/
def cohMapIso : (A.map F).coh Q ≅ A.coh (F.op ⋙ Q) where
  hom :=
    { f _ := ⟨⟨fun x => ⟨x.val, x.supp⟩, rfl⟩, fun _ _ => rfl⟩
      comm := by
        intro a b h z
        ext i q
        change (((A.coh (F.op ⋙ Q)).d h) (⟨z.val, z.supp⟩ : (A.coh (F.op ⋙ Q)).E a)).val i q =
          ((((A.map F).coh Q).d h) z).val i q
        rw [val_d, val_d]
        simp [act_mapZ] }
  inv :=
    { f _ := ⟨⟨fun x => ⟨x.val, x.supp⟩, rfl⟩, fun _ _ => rfl⟩
      comm := by
        intro a b h z
        ext i q
        change ((((A.map F).coh Q).d h) (⟨z.val, z.supp⟩ : ((A.map F).coh Q).E a)).val i q =
          (((A.coh (F.op ⋙ Q)).d h) z).val i q
        rw [val_d, val_d]
        simp [act_mapZ] }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] lemma val_cohMapIso_hom (x : ((A.map F).coh Q).E n) (i q) :
    ((A.cohMapIso F Q).hom.f n x).val i q = x.val i q := rfl
@[simp] lemma val_cohMapIso_inv (x : (A.coh (F.op ⋙ Q)).E n) (i q) :
    ((A.cohMapIso F Q).inv.f n x).val i q = x.val i q := rfl

variable {A}

@[reassoc] lemma cohMapIso_naturality (f : A ⟶ B) :
    pull Q (mapMap F f) ≫ (A.cohMapIso F Q).hom =
      (B.cohMapIso F Q).hom ≫ pull (F.op ⋙ Q) f := by
  ext; simp [val_pull, act_mapZ]

variable {F} {G : C ⥤ D}

@[simp] lemma val_pull_mapTrans (τ : F ⟶ G)
    (x : ((A.map G).coh Q).E n) (i q) :
    ((pull Q (A.mapTrans τ)).f n x).val i q =
      (Q.map (τ.app (A.X i)).op).f q (x.val i q) := by
  rw [(A.mapTrans_spot τ i).toRow.val_pull, act_of]

@[reassoc] lemma cohMapIso_trans (τ : F ⟶ G) :
    pull Q (A.mapTrans τ) ≫ (A.cohMapIso F Q).hom =
      (A.cohMapIso G Q).hom ≫ A.cohTrans (Functor.whiskerRight (NatTrans.op τ) Q) := by
  ext; simp

end

section
variable {A} (G : D ⥤ E) (R : Eᵒᵖ ⥤ Cx.{z})
attribute [local simp] Cell.functor_id_obj
variable (P)

@[simp] lemma val_pull_mapIdIso_hom
    (x : (A.coh P).E n) (i q) :
    ((pull P (A.mapIdIso).hom).f n x).val i q = x.val i q := by
  simp [val_pull]

@[simp] lemma val_pull_mapIdIso_inv
    (x : ((A.map (𝟭 C)).coh P).E n) (i q) :
    ((pull P (A.mapIdIso).inv).f n x).val i q = x.val i q := by
  simp [val_pull]

end

section
variable {Q : Dᵒᵖ ⥤ Cx.{z}}

/-- Cochains comparison along a functor, e.g. base change. -/
def cohAlong (α : NatX P (F.op ⋙ Q)) : A.coh P ⟶ₖ (A.map F).coh Q :=
  (A.cohMapIso F Q).inv.comp (A.cohNat α)

variable (α : NatX P (F.op ⋙ Q))

@[simp] lemma val_cohAlong (x : (A.coh P).E n) (i q) :
    ((A.cohAlong F α).f n x).val i q =
      (α.app (op (A.X i))).f q (x.val i q) := rfl

end

/-! ## Scalars -/

variable {A} {R S : Type*} [Ring R] [Ring S] [ScalarF R P]

section
local instance instSMulCarrierECoh : SMul R ((A.coh P).E n) := ⟨fun r x =>
  ⟨fun i q => r • x.val i q, fun i q h => by simp [x.supp i q h]⟩⟩

lemma vsmul (r : R) (x : (A.coh P).E n) (i q) :
    (r • x).val i q = r • x.val i q := rfl

instance scalar : (A.coh P).Scalar R where
  inst n := {
    one_smul := by intros; ext; simp [vsmul]
    mul_smul := by intros; ext; simp [vsmul, mul_smul]
    smul_add := by intros; ext; simp [vsmul, smul_add]
    smul_zero := by intros; ext; simp [vsmul]
    add_smul := by intros; ext; simp [vsmul, add_smul]
    zero_smul := by intros; ext; simp [vsmul] }
  d_smul _ r x := by
    ext
    simp [vsmul, val_d, (act_linear P R _).map_smul,
      smul_add, Finset.smul_sum, smul_comm _ r]

end

@[simp] lemma val_smul (r : R) (x : (A.coh P).E n) (i q) :
    (r • x).val i q = r • x.val i q := rfl

instance instSMulCommClassCarrierECohOfObjOppositeCx [ScalarF S P] [∀ X n, SMulCommClass R S ((P.obj X).E n)] :
    SMulCommClass R S ((A.coh P).E n) :=
  ⟨fun r s _ => by ext; simp [smul_comm r s]⟩

instance instIsScalarTowerCarrierECohOfObjOppositeCx [ScalarF S P] [SMul R S] [∀ X n, IsScalarTower R S ((P.obj X).E n)] :
    IsScalarTower R S ((A.coh P).E n) :=
  ⟨fun r s _ => by ext; simp [smul_assoc]⟩

section
variable (P) (R)
/-- Linear over presheaf scalars. -/
lemma pull_linear (f : A ⟶ B) : (pull P f).Linear R := by
  intro n r x; ext
  simp [val_pull, (act_linear P R _).map_smul, Finset.smul_sum]
end

variable (A)

attribute [local implicit_reducible] cohFunctor

/-- If using scalar actions with `cohFunctor`, consider
`attribute [local implicit_reducible] Cell.cohFunctor`. -/
instance instScalarFOppositeCohFunctor : ScalarF R (cohFunctor P) where
  scalar A := scalar (A := A.unop) (P := P)
  linear f := pull_linear P R f.unop

end Cell

namespace Cx.NatX

attribute [local implicit_reducible] Cell.cohFunctor

/-- Lift to cell cochains as natural transformation. -/
def cell (α : NatX P Q) : NatX (Cell.cohFunctor P) (Cell.cohFunctor Q) where
  app A := A.unop.cohNat α
  naturality f := Cell.cohNat_naturality α f.unop

@[simp] lemma cell_id : (id P).cell = id _ := rfl
@[simp] lemma cell_comp {R : Cᵒᵖ ⥤ Cx} (β : NatX Q R) (α : NatX P Q) :
    (β.comp α).cell = β.cell.comp α.cell := rfl

end Cx.NatX
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MixedTate_Cell_CohOps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.MV.diff_f _root_.OAI.NumberTheory.Transcendence.Cx.MV.map_f _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_H_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_H _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.swap_swap _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cohomology of cells: singleton, shift and cone

With our totalization conventions, shifting a cell by `s` simply
reindexes cochains (with sign on d, but **no** sign in the formula of
the isomorphism). The cochains on a cone are the fiber, again no
sign. On cohomology the boundary of `coneLES` is **minus** projection
pullback; this agrees with `Cx.fiber.δ`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite
universe v u w z

/-! ### Some iso API for Cx -/

namespace Cx
variable {X Y : Cx.{u}} {i : ℤ}

section
variable (e : X ≅ Y)

@[simp] lemma iso_hom_inv_H_apply (x : X.H i) :
    e.inv.H i (e.hom.H i x) = x := by
  rw [← AddMonoidHom.comp_apply, ← comp_H, e.hom_inv_id, id_H]; rfl

@[simp] lemma iso_inv_hom_H_apply (y : Y.H i) :
    e.hom.H i (e.inv.H i y) = y := iso_hom_inv_H_apply e.symm y

def isoHEquiv (i : ℤ) : X.H i ≃+ Y.H i where
  __ := e.hom.H i
  invFun := e.inv.H i
  left_inv := iso_hom_inv_H_apply e
  right_inv := iso_inv_hom_H_apply e

@[simp] lemma isoHEquiv_apply (x : X.H i) : isoHEquiv e i x = e.hom.H i x := rfl

@[simp] lemma isoHEquiv_symm_apply (y : Y.H i) :
    (isoHEquiv e i).symm y = e.inv.H i y := rfl
end


/-- An iso of complexes from degreewise equivalences; both maps
definitionally those of the given equivalences. -/
@[simps! hom_f_apply inv_f_apply]
def isoOfEquiv (e : ∀ i, X.E i ≃+ Y.E i)
    (h : ∀ {i j} (w : i+1=j) x, Y.d w (e i x) = e j (X.d w x)) : X ≅ Y where
  hom := ⟨fun i => (e i).toAddMonoidHom, h⟩
  inv := ⟨fun i => (e i).symm.toAddMonoidHom, by
    intro i j w x
    change X.d w ((e i).symm x) = (e j).symm _
    apply (e j).injective
    rw [← h, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]⟩
  hom_inv_id := Hom.ext fun i _ => (e i).symm_apply_apply _
  inv_hom_id := Hom.ext fun i _ => (e i).apply_symm_apply _

section square
variable {A : Cx.{u}} {B : Cx.{v}} {C : Cx.{w}} {D : Cx.{z}}
  {f : A ⟶ₖ C} {g : B ⟶ₖ D} {a : A ⟶ₖ B} {b : C ⟶ₖ D}

lemma square_f (w : g.comp a = b.comp f) (i : ℤ) :
    (g.f i).comp (a.f i) = (b.f i).comp (f.f i) :=
  congrArg (fun x => x.f i) w

lemma square_f_apply (w : g.comp a = b.comp f) (x : A.E i) :
    g.f i (a.f i x) = b.f i (f.f i x) :=
  DFunLike.congr_fun (square_f w i) x

lemma square_H (w : g.comp a = b.comp f) (i : ℤ) :
    (g.H i).comp (a.H i) = (b.H i).comp (f.H i) := by
  rw [← Hom.comp_H, w, Hom.comp_H]

lemma square_H_apply (w : g.comp a = b.comp f) (x : A.H i) :
    g.H i (a.H i x) = b.H i (f.H i x) :=
  DFunLike.congr_fun (square_H w i) x
end square

end Cx

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MixedTate_Cell_Full
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifting cells along a faithful functor

Also preservation of full faithfulness by `Cell.mapFunctor`.
-/

section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence

universe v u v' u'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (F : C ⥤ D)

namespace ZArrow
variable {X Y : C}

lemma mapZ_injective [F.Faithful] : Function.Injective (mapZ F : (X ⟶ℤ Y) → _) :=
  FreeAbelianGroup.map_injective F.map_injective

lemma mapZ_surjective [F.Full] : Function.Surjective (mapZ F : (X ⟶ℤ Y) → _) :=
  fun a => (FreeAbelianGroup.mem_range_map F.map a).mpr (fun f _ => F.map_surjective f)

end ZArrow

namespace Cell
open ZArrow

variable [F.Faithful] {A B : Cell C}

lemma mapMap_injective : Function.Injective (mapMap F : (A ⟶ B) → _) :=
  fun _ _ h => Hom.ext fun i j => mapZ_injective F (congrArg (fun f => f.f i j) h)

instance instFaithfulMapFunctor : (mapFunctor F).Faithful where
  map_injective h := mapMap_injective F h

lemma exists_of_mapMap (f : A.map F ⟶ B.map F)
    (h : ∀ i j, ∃ g, mapZ F g = f.f i j) : ∃ g, mapMap F g = f := by
  choose g hg using h
  refine ⟨⟨g, ?_, ?_⟩, Hom.ext hg⟩
  · intro i j hij
    apply mapZ_injective F
    rw [hg, f.f_deg i j hij, mapZ_zero]
  · intro i k
    apply mapZ_injective F
    simp only [mapZ_sum, mapZ_comp, hg]
    exact f.comm i k

section
variable [F.Full]

lemma mapMap_surjective : Function.Surjective (mapMap F : (A ⟶ B) → _) :=
  fun f => exists_of_mapMap F f (fun i j => mapZ_surjective F (f.f i j))

instance instFullMapFunctor : (mapFunctor F).Full where
  map_surjective := mapMap_surjective F

def preimage (f : A.map F ⟶ B.map F) : A ⟶ B :=
  (mapFunctor F).preimage f

@[simp] lemma mapMap_preimage (f : A.map F ⟶ B.map F) : mapMap F (preimage F f) = f :=
  (mapFunctor F).map_preimage _

@[simp] lemma preimage_mapMap (f : A ⟶ B) : preimage F (mapMap F f) = f :=
  mapMap_injective F (mapMap_preimage F _)


def preimageIso (e : A.map F ≅ B.map F) : A ≅ B :=
  (mapFunctor F).preimageIso e

@[simp] lemma preimageIso_hom (e : A.map F ≅ B.map F) :
    (preimageIso F e).hom = preimage F e.hom := rfl
@[simp] lemma preimageIso_inv (e : A.map F ≅ B.map F) :
    (preimageIso F e).inv = preimage F e.inv := rfl

end

section

variable (A : Cell D) (Y : A.ι → D) (e : ∀ i, Y i ≅ A.X i)

/-- Replace the vertices with isomorphic ones. -/
@[implicit_reducible] def replace : Cell D where
  ι := A.ι
  deg := A.deg
  X := Y
  d i j := comp (of (e i).hom) (comp (A.d i j) (of (e j).inv))
  d_deg i j hij := by simp [A.d_deg i j hij]
  dd i k := by
    have cancel (j) {Z} (g : A.X j ⟶ℤ Z) :
        comp (of (e j).inv) (comp (of (e j).hom) g) = g := by
      rw [← assoc]; simp
    simp only [assoc, cancel]
    rw [← comp_sum]
    simp [← assoc (A.d ..), ← sum_comp]

@[simp] lemma replace_ι : (A.replace Y e).ι = A.ι := rfl
@[simp] lemma replace_deg : (A.replace Y e).deg = A.deg := rfl
@[simp] lemma replace_X : (A.replace Y e).X = Y := rfl
@[simp] lemma replace_d (i j) :
    (A.replace Y e).d i j = comp (of (e i).hom) (comp (A.d i j) (of (e j).inv)) := rfl

end

variable (A : Cell D) (Y : A.ι → C) (e : ∀ i, F.obj (Y i) ≅ A.X i)
    (h : ∀ i j, ∃ d, mapZ F d = (A.replace (fun i => F.obj (Y i)) e).d i j)

/-- Lift a cell with prescribed lift of vertices. -/
@[implicit_reducible] def lift : Cell C where
  ι := A.ι
  deg := A.deg
  X := Y
  d i j := (h i j).choose
  d_deg i j hij := by
    apply mapZ_injective F
    rw [(h i j).choose_spec, mapZ_zero]
    exact (A.replace (fun i => F.obj (Y i)) e).d_deg i j hij
  dd i k := by
    apply mapZ_injective F
    simp only [mapZ_sum, mapZ_comp, (h _ _).choose_spec, mapZ_zero]
    exact (A.replace (fun i => F.obj (Y i)) e).dd i k

@[simp] lemma lift_ι : (A.lift F Y e h).ι = A.ι := rfl
@[simp] lemma lift_deg : (A.lift F Y e h).deg = A.deg := rfl
@[simp] lemma lift_X : (A.lift F Y e h).X = Y := rfl

@[simp] lemma mapZ_lift_d (i j) :
    mapZ F ((A.lift F Y e h).d i j) =
      comp (of (e i).hom) (comp (A.d i j) (of (e j).inv)) :=
  (h i j).choose_spec

end Cell
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MixedTate_Cell_Peel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cell.instFaithfulMapFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instFullMapFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.lift_X _root_.OAI.NumberTheory.Transcendence.Cell.lift_deg _root_.OAI.NumberTheory.Transcendence.Cell.lift_ι _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_preimage _root_.OAI.NumberTheory.Transcendence.Cell.mapZ_lift_d _root_.OAI.NumberTheory.Transcendence.Cell.preimageIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.preimageIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.preimage_mapMap _root_.OAI.NumberTheory.Transcendence.Cell.replace_X _root_.OAI.NumberTheory.Transcendence.Cell.replace_d _root_.OAI.NumberTheory.Transcendence.Cell.replace_deg _root_.OAI.NumberTheory.Transcendence.Cell.replace_ι _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Peeling a cell

Given a cut stable under the differential we have sub and quotient cells on
the corresponding subsets of vertices, and can recover the whole cell as the
cone of an attachment map. In particular, a vertex of maximal degree can
always be peeled off, giving various induction principles:

* `peelInduction`: descend to the cut removing a top vertex.
* `attachInduction`: induction on cells via cone attachments,
  optionally under a condition restricting possible vertices and degrees.
-/

section
noncomputable section

open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cell
open ZArrow

variable {C : Type*} [Category* C] {A B : Cell C}

/-- A subset of vertices, closed under differential.

We let this choice include a decision instance, for predictable definitional
behavior of Fintype instances on both parts. -/
structure Cut (A : Cell C) where
  keep : A.ι → Prop
  [decideKeep : DecidablePred keep]
  closed {i j} : keep i → ¬ keep j → A.d i j = 0

namespace Cut
attribute [instance] decideKeep
variable (c : A.Cut)

abbrev Lo := {i // c.keep i}
abbrev Hi := {i // ¬ c.keep i}

lemma Lo.ne (i : c.Lo) (j : c.Hi) : i.val ≠ j.val :=
  fun e ↦ j.prop (e ▸ i.prop)

lemma d_zero (i : c.Lo) (j : c.Hi) : A.d i.val j.val = 0 :=
  c.closed i.prop j.prop

lemma sum {M : Type*} [AddCommMonoid M] (f : A.ι → M) :
    ∑ i : c.Lo, f i.val + ∑ j : c.Hi, f j.val = ∑ i, f i :=
  Fintype.sum_subtype_add_sum_subtype ..

@[implicit_reducible] def low : Cell C where
  ι := c.Lo
  deg i := A.deg i.val
  X i := A.X i.val
  d i j := A.d i.val j.val
  d_deg _ _ := A.d_deg _ _
  dd i j := by
    have h := A.dd i.val j.val
    rw [← c.sum] at h
    simpa [c.d_zero] using h

@[simp] lemma low_ι : c.low.ι = c.Lo := rfl
@[simp] lemma low_deg (i : c.Lo) : c.low.deg i = A.deg i.val := rfl
@[simp] lemma low_X (i : c.Lo) : c.low.X i = A.X i.val := rfl
@[simp] lemma low_d (i j : c.Lo) : c.low.d i j = A.d i.val j.val := rfl

@[implicit_reducible] def high : Cell C where
  ι := c.Hi
  deg i := A.deg i.val
  X i := A.X i.val
  d i j := A.d i.val j.val
  d_deg _ _ := A.d_deg _ _
  dd i j := by
    have h := A.dd i.val j.val
    rw [← c.sum] at h
    simpa [c.d_zero] using h

@[simp] lemma high_ι : c.high.ι = c.Hi := rfl
@[simp] lemma high_deg (i : c.Hi) : c.high.deg i = A.deg i.val := rfl
@[simp] lemma high_X (i : c.Hi) : c.high.X i = A.X i.val := rfl
@[simp] lemma high_d (i j : c.Hi) : c.high.d i j = A.d i.val j.val := rfl

/-- Subcell inclusion. -/
def incl : c.low ⟶ A where
  f i j := delta A.X i.val j
  f_deg i j h := delta_of_ne _ (ne_of_apply_ne A.deg h)
  comm i j := by
    rw [delta_comp]
    have h := comp_delta A.X (A.d i.val) j
    rw [← c.sum] at h
    symm
    simpa [c.d_zero] using h

/-- Quotient projection. -/
def proj : A ⟶ c.high where
  f i j := delta A.X i j.val
  f_deg i j h := delta_of_ne _ (ne_of_apply_ne A.deg h)
  comm i j := by
    rw [comp_delta]
    have h := delta_comp A.X (A.d · j.val) i
    rw [← c.sum] at h
    simpa [c.d_zero] using h

@[simp] lemma incl_f (i : c.Lo) (j) : c.incl.f i j = delta A.X i.val j := rfl
@[simp] lemma proj_f (i) (j : c.Hi) : c.proj.f i j = delta A.X i j.val := rfl

lemma incl_spot (i : c.Lo) : c.incl.Spot i i.val (of (𝟙 _)) :=
  ⟨⟨delta_self .., fun _ h ↦ delta_of_ne _ (Ne.symm h)⟩,
   fun _ h ↦ delta_of_ne _ (Subtype.val_injective.ne h)⟩

lemma proj_spot (i : c.Hi) : c.proj.Spot i.val i (of (𝟙 _)) :=
  ⟨⟨delta_self .., fun _ h ↦ delta_of_ne _ (Subtype.val_injective.ne (Ne.symm h))⟩,
   fun _ h ↦ delta_of_ne _ h⟩

@[reassoc (attr := simp)] lemma incl_proj : c.incl ≫ c.proj = 0 := by
  ext i j; simp [comp_f, Lo.ne]

/-- Attach the high part to the low part. -/
def attach : c.high.shift (-1) ⟶ c.low where
  f i j := A.d i.val j.val
  f_deg i j h := A.d_deg _ _ (by simpa [← sub_eq_add_neg, sub_eq_iff_eq_add] using h)
  comm i j := by
    have h := A.dd i.val j.val
    rw [← c.sum, ← eq_neg_iff_add_eq_zero] at h
    simpa using h

@[simp] lemma attach_f (i : c.Hi) (j : c.Lo) : c.attach.f i j = A.d i.val j.val := rfl

@[implicit_reducible]
def equiv : c.Hi ⊕ c.Lo ≃ A.ι :=
  (Equiv.sumComm ..).trans (Equiv.sumCompl c.keep)

@[simp] lemma equiv_inl (i : c.Hi) : c.equiv (.inl i) = i.val := rfl
@[simp] lemma equiv_inr (i : c.Lo) : c.equiv (.inr i) = i.val := rfl

end Cut

variable (A)

/-- Shift by −1 then 1. -/
def shiftCancelIso : (A.shift (-1)).shift 1 ≅ A :=
  sameIso _ (by simp) (by simp)

@[simp] lemma shiftCancelIso_hom_f : A.shiftCancelIso.hom.f = delta A.X := rfl
@[simp] lemma shiftCancelIso_inv_f : A.shiftCancelIso.inv.f = delta A.X := rfl

namespace Cut
variable {A} (c : A.Cut)

lemma card_add :
    Fintype.card c.low.ι + Fintype.card c.high.ι = Fintype.card A.ι :=
  by simpa [add_comm] using Fintype.card_congr c.equiv

end Cut

/-! ### Few vertices -/

section one
variable [Subsingleton A.ι]

def isoOne (i : A.ι) {n : ℤ} (hn : n = A.deg i) :
    (single (A.X i)).shift n ≅ A :=
  diagIso ⟨fun _ ↦ i, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ Subsingleton.elim ..⟩
    (fun _ ↦ of (𝟙 _)) (fun _ ↦ of (𝟙 _))
    (by simp [hn]) (by simp [A.d_deg i i (by omega)]) (by simp) (by simp)

end one

/-! ### Peeling a top vertex -/

abbrev TopDegree (i : A.ι) := ∀ j, A.deg j ≤ A.deg i
abbrev BotDegree (i : A.ι) := ∀ j, A.deg i ≤ A.deg j

lemma topDegree_exists [Nonempty A.ι] : ∃ i, A.TopDegree i := by
  simpa [TopDegree] using Finset.univ.exists_max_image A.deg Finset.univ_nonempty

lemma d_to_top {i : A.ι} (h : A.TopDegree i) (j : A.ι) : A.d j i = 0 :=
  A.d_deg _ _ (by have := h j; omega)

lemma d_from_bot {i : A.ι} (h : A.BotDegree i) (j : A.ι) : A.d i j = 0 :=
  A.d_deg _ _ (by have := h j; omega)

section peel
variable (i : A.ι) (hi : A.TopDegree i)
include hi

open scoped Classical in
@[implicit_reducible] def peel : A.Cut where
  keep j := j ≠ i
  closed _ h := of_not_not h ▸ A.d_to_top hi _

@[implicit_reducible] def tip : (A.peel i hi).Hi := ⟨i, fun h ↦ h rfl⟩

@[simp] lemma tip_val : (A.tip i hi).val = i := rfl

lemma eq_tip (j : (A.peel i hi).Hi) : j = A.tip i hi :=
  Subtype.ext (of_not_not j.prop)

lemma subsingleton_tip : Subsingleton (A.peel i hi).Hi :=
  ⟨fun a b ↦ (A.eq_tip i hi a).trans (A.eq_tip i hi b).symm⟩

lemma card_peel :
    Fintype.card (A.peel i hi).low.ι + 1 = Fintype.card A.ι := by
  let : Unique (A.peel i hi).Hi := ⟨⟨A.tip i hi⟩, A.eq_tip i hi⟩
  simpa using (A.peel i hi).card_add

end peel

@[elab_as_elim] lemma peelInduction {motive : Cell C → Prop}
    (base : ∀ A [IsEmpty A.ι], motive A)
    (peel : ∀ (A) (i : A.ι) (hi : A.TopDegree i),
      motive (A.peel i hi).low → motive A) :
    motive A := by
  induction n : Fintype.card A.ι generalizing A with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp n
    exact base A
  | succ n ih =>
    have := Fintype.card_pos_iff.mp (show 0 < Fintype.card A.ι by omega)
    obtain ⟨i,hi⟩ := A.topDegree_exists
    exact peel A i hi (ih _ (by have := A.card_peel i hi; omega))

/-! ### A vertex -/

abbrev atom (i : A.ι) : Cell C := (single (A.X i)).shift (A.deg i)

def botIncl (i : A.ι) (hi : A.BotDegree i) : A.atom i ⟶ A where
  f _ j := delta A.X i j
  f_deg _ _ h := delta_of_ne _ <| ne_of_apply_ne A.deg (by simpa [atom] using h)
  comm _ _ := by simp [atom, A.d_from_bot hi]

def topProj (i : A.ι) (hi : A.TopDegree i) : A ⟶ A.atom i where
  f j _ := delta A.X j i
  f_deg _ _ h := delta_of_ne _ <| ne_of_apply_ne A.deg (by simpa [atom] using h)
  comm _ _ := by simp [atom, A.d_to_top hi]

@[simp] lemma botIncl_f (i : A.ι) (hi : A.BotDegree i) (u : Unit) (j) :
    (A.botIncl i hi).f u j = delta A.X i j := rfl

@[simp] lemma topProj_f (i : A.ι) (hi : A.TopDegree i) (j) (u : Unit) :
    (A.topProj i hi).f j u = delta A.X j i := rfl

namespace Cut
variable {A} (c : A.Cut)

@[reassoc] lemma botIncl_incl (i : c.Lo) (hi : A.BotDegree i.val) :
    c.low.botIncl i (fun j ↦ hi j.val) ≫ c.incl = A.botIncl i.val hi := by
  ext; simp [comp_f]

@[reassoc] lemma proj_topProj (i : c.Hi) (hi : A.TopDegree i.val) :
    c.proj ≫ c.high.topProj i (fun j ↦ hi j.val) = A.topProj i.val hi := by
  ext j
  simp [comp_f]
  exact comp_delta c.high.X (fun k ↦ delta A.X j k.val) i

end Cut

@[implicit_reducible] def through (n : ℤ) : A.Cut where
  keep i := A.deg i ≤ n
  closed h g := A.d_deg _ _ (by omega)

end OAI.NumberTheory.Transcendence.Cell
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MumfordTate_Refine_CubeBase
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cell.instFaithfulMapFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instFullMapFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoMapMap _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cell.Cut.attach_f _root_.OAI.NumberTheory.Transcendence.Cell.Cut.equiv_inl _root_.OAI.NumberTheory.Transcendence.Cell.Cut.equiv_inr _root_.OAI.NumberTheory.Transcendence.Cell.Cut.high_X _root_.OAI.NumberTheory.Transcendence.Cell.Cut.high_d _root_.OAI.NumberTheory.Transcendence.Cell.Cut.high_deg _root_.OAI.NumberTheory.Transcendence.Cell.Cut.high_ι _root_.OAI.NumberTheory.Transcendence.Cell.Cut.incl_f _root_.OAI.NumberTheory.Transcendence.Cell.Cut.low_X _root_.OAI.NumberTheory.Transcendence.Cell.Cut.low_d _root_.OAI.NumberTheory.Transcendence.Cell.Cut.low_deg _root_.OAI.NumberTheory.Transcendence.Cell.Cut.low_ι _root_.OAI.NumberTheory.Transcendence.Cell.Cut.proj_f _root_.OAI.NumberTheory.Transcendence.Cell.botIncl_f _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.lift_X _root_.OAI.NumberTheory.Transcendence.Cell.lift_deg _root_.OAI.NumberTheory.Transcendence.Cell.lift_ι _root_.OAI.NumberTheory.Transcendence.Cell.mapCompIso_hom_f _root_.OAI.NumberTheory.Transcendence.Cell.mapCompIso_inv_f _root_.OAI.NumberTheory.Transcendence.Cell.mapConeIso_hom_f_inl_inl _root_.OAI.NumberTheory.Transcendence.Cell.mapConeIso_hom_f_inl_inr _root_.OAI.NumberTheory.Transcendence.Cell.mapConeIso_hom_f_inr_inl _root_.OAI.NumberTheory.Transcendence.Cell.mapConeIso_hom_f_inr_inr _root_.OAI.NumberTheory.Transcendence.Cell.mapConeIso_inv_f_inl_inl _root_.OAI.NumberTheory.Transcendence.Cell.mapConeIso_inv_f_inl_inr _root_.OAI.NumberTheory.Transcendence.Cell.mapConeIso_inv_f_inr_inl _root_.OAI.NumberTheory.Transcendence.Cell.mapConeIso_inv_f_inr_inr _root_.OAI.NumberTheory.Transcendence.Cell.mapFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.mapFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.mapIdIso_hom_f _root_.OAI.NumberTheory.Transcendence.Cell.mapIdIso_inv_f _root_.OAI.NumberTheory.Transcendence.Cell.mapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.mapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_add _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_comp _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_f _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_id _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_neg _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_preimage _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_sub _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_zero _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.mapShiftIso_hom_f _root_.OAI.NumberTheory.Transcendence.Cell.mapShiftIso_inv_f _root_.OAI.NumberTheory.Transcendence.Cell.mapZ_lift_d _root_.OAI.NumberTheory.Transcendence.Cell.map_X _root_.OAI.NumberTheory.Transcendence.Cell.map_d _root_.OAI.NumberTheory.Transcendence.Cell.map_deg _root_.OAI.NumberTheory.Transcendence.Cell.map_ι _root_.OAI.NumberTheory.Transcendence.Cell.preimageIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.preimageIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.preimage_mapMap _root_.OAI.NumberTheory.Transcendence.Cell.replace_X _root_.OAI.NumberTheory.Transcendence.Cell.replace_d _root_.OAI.NumberTheory.Transcendence.Cell.replace_deg _root_.OAI.NumberTheory.Transcendence.Cell.replace_ι _root_.OAI.NumberTheory.Transcendence.Cell.shiftCancelIso_hom_f _root_.OAI.NumberTheory.Transcendence.Cell.shiftCancelIso_inv_f _root_.OAI.NumberTheory.Transcendence.Cell.tip_val _root_.OAI.NumberTheory.Transcendence.Cell.topProj_f _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.mapZ_comp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cells of cubes

* `baseCell` for relative cohomology modulo the subspaces.
* `punctBase` for cohomology of the union.
* `augBase` with cone isomorphic to `baseCell`.

Here these are the universal cells on the indexing category itself;
mapping them out gives the cells for particular cubes.
-/

section
noncomputable section
open CategoryTheory Opposite
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cube
open ZArrow

variable {ι : Type} [LinearOrder ι]

/-- Differential: signed face maps. -/
def d (a b : Cube ι) : a ⟶ℤ b :=
  if h : b.unop ⊆ a.unop then δ a b • of (face h) else 0

lemma d_eq (a b : Cube ι) (f : a ⟶ b) : d a b = δ a b • of f :=
  dite_eq_left (subset f)

lemma d_zero {a b : Cube ι} (h : δ a b = 0) : d a b = 0 := by simp [d, h]

lemma d_deg (a b : Cube ι) (h : a.unop.card ≠ b.unop.card + 1) : d a b = 0 :=
  d_zero (of_not_not (h <| card_of_δ ·))

@[simp] lemma d_empty (a : Cube ι) : d empty a = 0 := d_zero (δ_empty _)

lemma d_d (a b c : Cube ι) :
    comp (d a b) (d b c) = (δ a b * δ b c) •
      (if h : c.unop ⊆ a.unop then of (face h) else (0 : a ⟶ℤ c)) := by
  by_cases h : δ a b = 0
  · simp [d_zero h, h]
  by_cases h' : δ b c = 0
  · simp [d_zero h', h']
  rw [d_eq _ _ (face (subset_of_δ h)), d_eq _ _ (face (subset_of_δ h')),
      dite_eq_left ((subset_of_δ h').trans (subset_of_δ h))]
  rw [zsmul_comp, comp_zsmul, of_comp_of, face_comp, mul_smul]

variable [Fintype ι]

lemma dd (a c : Cube ι) : ∑ b, comp (d a b) (d b c) = 0 := by
  simp only [d_d, ← Finset.sum_smul, δδ, zero_smul]

variable (ι) in
@[implicit_reducible]
def baseCell : Cell (Cube ι) where
  ι := Cube ι
  deg a := a.unop.card
  X := fun a ↦ a
  d := d
  d_deg a b h := d_deg a b (by omega)
  dd := dd

@[simp] lemma baseCell_ι : (baseCell ι).ι = Cube ι := rfl
@[simp] lemma baseCell_deg (a : Cube ι) : (baseCell ι).deg a = a.unop.card := rfl
@[simp] lemma baseCell_X (a : Cube ι) : (baseCell ι).X a = a := rfl
@[simp] lemma baseCell_d : (baseCell ι).d = d := rfl

omit [LinearOrder ι] [Fintype ι] in
def punctEquiv : Punct ι ⊕ Unit ≃ Cube ι :=
  Equiv.ofBijective (Sum.elim Subtype.val (fun _ ↦ empty)) (by
    constructor
    · refine Sum.elim_injective.mpr ⟨Subtype.val_injective, fun _ _ _ ↦ rfl, ?_⟩
      rintro ⟨a,h⟩ ⟨⟩ e
      exact h.ne_empty (congrArg unop e)
    · intro a
      by_cases h : a.unop.Nonempty
      · exact ⟨Sum.inl ⟨a,h⟩,rfl⟩
      · exact ⟨Sum.inr (), congrArg op (Finset.not_nonempty_iff_eq_empty.mp h).symm⟩)

omit [LinearOrder ι] [Fintype ι] in
@[simp] lemma punctEquiv_inl (a : Punct ι) : punctEquiv (.inl a) = a.val := rfl

omit [LinearOrder ι] [Fintype ι] in
@[simp] lemma punctEquiv_inr (u : Unit) : punctEquiv (.inr u) = (empty : Cube ι) := rfl

omit [LinearOrder ι] in
lemma sum_punct {M : Type*} [AddCommMonoid M] (f : Cube ι → M) :
    ∑ a, f a = ∑ a : Punct ι, f a.val + f empty := by
  rw [← punctEquiv.sum_comp, Fintype.sum_sum_type]; simp

lemma dd_punct (a c : Cube ι) :
    ∑ b : Punct ι, comp (d a b.val) (d b.val c) = 0 := by
  have h := dd a c
  rw [sum_punct] at h
  simpa using h

variable (ι) in
/-- Punctured-cube cell, with negative of usual differential. -/
@[implicit_reducible]
def punctBase : Cell (Cube ι) where
  ι := Punct ι
  deg a := (a.val.unop.card : ℤ) - 1
  X := Subtype.val
  d a b := -d a.val b.val
  d_deg a b h := neg_eq_zero.mpr (d_deg _ _ (by omega))
  dd a c := by simpa using dd_punct a.val c.val

@[simp] lemma punctBase_ι : (punctBase ι).ι = Punct ι := rfl
@[simp] lemma punctBase_deg (a : Punct ι) :
    (punctBase ι).deg a = a.val.unop.card - (1 : ℤ) := rfl
@[simp] lemma punctBase_X (a : Punct ι) : (punctBase ι).X a = a.val := rfl
@[simp] lemma punctBase_d (a b : Punct ι) : (punctBase ι).d a b = -d a.val b.val := rfl

variable (ι) in
def augBase : punctBase ι ⟶ Cell.single empty where
  f a _ := d a.val empty
  f_deg a _ h := d_deg _ _ (by simp at h ⊢; omega)
  comm := by simp [dd_punct]

@[simp] lemma augBase_f (a : Punct ι) (u : Unit) :
    (augBase ι).f a u = d a.val empty := rfl

variable (ι) in
def augBaseIso : Cell.cone (augBase ι) ≅ baseCell ι := by
  refine Cell.diagIso punctEquiv
    (Sum.rec (fun _ ↦ of (𝟙 _)) (fun _ ↦ of (𝟙 _)))
    (Sum.rec (fun _ ↦ of (𝟙 _)) (fun _ ↦ of (𝟙 _))) ?_ ?_ ?_ ?_
  · rintro (a | a) <;> simp
  · rintro (a | a) (b | b) <;> simp
  · rintro (a | a) <;> simp
  · rintro (a | a) <;> simp

end OAI.NumberTheory.Transcendence.Cube
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MumfordTate_Refine_CubeCell
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cell.instFaithfulMapFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instFullMapFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cell.Cut.attach_f _root_.OAI.NumberTheory.Transcendence.Cell.Cut.equiv_inl _root_.OAI.NumberTheory.Transcendence.Cell.Cut.equiv_inr _root_.OAI.NumberTheory.Transcendence.Cell.Cut.high_X _root_.OAI.NumberTheory.Transcendence.Cell.Cut.high_d _root_.OAI.NumberTheory.Transcendence.Cell.Cut.high_deg _root_.OAI.NumberTheory.Transcendence.Cell.Cut.high_ι _root_.OAI.NumberTheory.Transcendence.Cell.Cut.incl_f _root_.OAI.NumberTheory.Transcendence.Cell.Cut.low_X _root_.OAI.NumberTheory.Transcendence.Cell.Cut.low_d _root_.OAI.NumberTheory.Transcendence.Cell.Cut.low_deg _root_.OAI.NumberTheory.Transcendence.Cell.Cut.low_ι _root_.OAI.NumberTheory.Transcendence.Cell.Cut.proj_f _root_.OAI.NumberTheory.Transcendence.Cell.botIncl_f _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.lift_X _root_.OAI.NumberTheory.Transcendence.Cell.lift_deg _root_.OAI.NumberTheory.Transcendence.Cell.lift_ι _root_.OAI.NumberTheory.Transcendence.Cell.mapMap_preimage _root_.OAI.NumberTheory.Transcendence.Cell.mapZ_lift_d _root_.OAI.NumberTheory.Transcendence.Cell.preimageIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.preimageIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.preimage_mapMap _root_.OAI.NumberTheory.Transcendence.Cell.replace_X _root_.OAI.NumberTheory.Transcendence.Cell.replace_d _root_.OAI.NumberTheory.Transcendence.Cell.replace_deg _root_.OAI.NumberTheory.Transcendence.Cell.replace_ι _root_.OAI.NumberTheory.Transcendence.Cell.shiftCancelIso_hom_f _root_.OAI.NumberTheory.Transcendence.Cell.shiftCancelIso_inv_f _root_.OAI.NumberTheory.Transcendence.Cell.tip_val _root_.OAI.NumberTheory.Transcendence.Cell.topProj_f _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cells of cubes

* `Cube.cell X`.
* `punctCell X`, `aug X`, `augIso`.
* `splitIso` splitting along one axis.
* Comparison `toPair X j h` with two-term cell if singleton legs factor
  through a subobject.
-/

section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence

variable {C D : Type*} [Category* C] [Category* D]

namespace Cube
open ZArrow

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable (X : Cube ι ⥤ C) {Y Z : Cube ι ⥤ C}

/-- Alternating complex associated to a cube:
the origin is in degree 0 and the terminal (singleton to origin)
differentials have positive sign. -/
@[implicit_reducible] def cell : Cell C :=
  (baseCell ι).map X

@[simp] lemma cell_ι : (cell X).ι = Cube ι := rfl
@[simp] lemma cell_deg (a) : (cell X).deg a = (a : Cube ι).unop.card := rfl
@[simp] lemma cell_X (a) : (cell X).X a = X.obj a := rfl
@[simp] lemma cell_d (a b) : (cell X).d a b = mapZ X (d a b) := rfl

variable {X} in
def cellMap (τ : X ⟶ Y) : cell X ⟶ cell Y :=
  (baseCell ι).mapTrans τ

variable {X} in
lemma cellMap_spot (τ : X ⟶ Y) (a) : (cellMap τ).Spot a a (of (τ.app a)) :=
  (baseCell ι).mapTrans_spot τ a

/-- The cell with origin removed, shifted. -/
@[implicit_reducible] def punctCell : Cell C :=
  (punctBase ι).map X

@[simp] lemma punctCell_ι : (punctCell X).ι = Punct ι := rfl
@[simp] lemma punctCell_deg (a : Punct ι) :
    (punctCell X).deg a = (a.val.unop.card : ℤ) - 1 := rfl
@[simp] lemma punctCell_X (a : Punct ι) : (punctCell X).X a = X.obj a.val := rfl
@[simp] lemma punctCell_d (a b : Punct ι) :
    (punctCell X).d a b = - mapZ X (d a.val b.val) := mapZ_neg ..

/-! ## Axis splitting -/

section split
attribute [local simp] Cell.functor_comp_obj
variable (i : ι)
@[implicit_reducible] def splitEquiv := Equiv.ofBijective _ (split_bijective i)
omit [LinearOrder ι] [Fintype ι] in
@[simp] lemma splitEquiv_inl (a) : splitEquiv i (.inl a) = (upper i).obj a := rfl
omit [LinearOrder ι] [Fintype ι] in
@[simp] lemma splitEquiv_inr (a) : splitEquiv i (.inr a) = (lower i).obj a := rfl

/-- Arrow between the two faces for axis i. -/
def hingeMap : cell (upper i ⋙ X) ⟶ cell (lower i ⋙ X) :=
  cellMap (Functor.whiskerRight (hinge i) X)

variable {i}

omit [Fintype ι] in
lemma d_upper (a b : Cube (Rest i)) :
    twist a • d ((upper i).obj a) ((upper i).obj b) =
      twist b • (-mapZ (upper i) (d a b)) := by
  by_cases h : δ a b = 0
  · have h' : δ ((upper i).obj a) ((upper i).obj b) = 0 := by
      rw [← one_mul (δ ..), ← twist_sq a, mul_assoc, twist_mul_δ_upper, h]
      simp
    simp [d_zero h', d_zero h]
  · let f : a ⟶ b := face (subset_of_δ h)
    rw [d_eq _ _ ((upper i).map f), d_eq _ _ f, ← mul_smul, twist_mul_δ_upper,
        mul_comm (-δ ..), mul_smul, neg_smul, mapZ_zsmul, mapZ_of]

omit [Fintype ι] in
lemma d_lower (a b : Cube (Rest i)) :
    d ((lower i).obj a) ((lower i).obj b) = mapZ (lower i) (d a b) := by
  by_cases h : δ a b = 0
  · rw [d_zero ((δ_lower a b).trans h), d_zero h, mapZ_zero]
  · let f : a ⟶ b := face (subset_of_δ h)
    rw [d_eq _ _ ((lower i).map f), d_eq _ _ f, δ_lower, mapZ_zsmul, mapZ_of]

lemma d_hinge (a b : Cube (Rest i)) :
    twist a • mapZ X (d ((upper i).obj a) ((lower i).obj b)) = (hingeMap X i).f a b := by
  have s : (hingeMap X i).Spot a a (of (X.map ((hinge i).app a))) :=
    cellMap_spot (Functor.whiskerRight (hinge i) X) _
  by_cases h : a = b
  · subst b
    rw [s.eq, d_eq _ _ ((hinge i).app a), δ_upper_lower, ite_eq_left rfl,
      mapZ_zsmul, mapZ_of, ← mul_smul, twist_sq, one_smul]
  · rw [s.off _ (Ne.symm h), d_zero ((δ_upper_lower ..).trans (ite_eq_right h)), mapZ_zero, smul_zero]

variable (i)

/-- Split the cell of the cube along the ith axis as a mapping cone. -/
def splitIso : Cell.cone (hingeMap X i) ≅ cell X := by
  refine Cell.diagIso (splitEquiv i)
    (Sum.rec (fun a ↦ twist a • of (𝟙 _)) (fun _ ↦ of (𝟙 _)))
    (Sum.rec (fun a ↦ twist a • of (𝟙 _)) (fun _ ↦ of (𝟙 _))) ?_ ?_ ?_ ?_
  · rintro (a|a) <;> simp
  · rintro (a|a) (b|b) <;> dsimp +instances <;> simp
    · simpa using congrArg (mapZ X) (d_upper a b)
    · exact d_hinge X a b
    · simp [d_zero (δ_lower_upper a b)]
    · rw [d_lower]
  · rintro (a|a) <;> dsimp +instances <;> simp [← mul_smul]
  · rintro (a|a) <;> dsimp +instances <;> simp [← mul_smul]

end split

/-! ## Comparison to a pair -/

variable {U V : C}
variable (j : U ⟶ X.obj empty)

variable [Mono j]

omit [LinearOrder ι] [Fintype ι] in
@[elab_as_elim] lemma empty_or_punct {motive : Cube ι → Prop} (a : Cube ι)
    (he : motive empty) (hp : ∀ a : Punct ι, motive a.val) : motive a := by
  obtain ⟨b | u, rfl⟩ := punctEquiv.surjective a
  · exact hp b
  · exact he

attribute [local simp] Cell.functor_comp_obj

end Cube
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_PeriodRelations_TotalSpace
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Total space of line bundles

`Tot L` is a choice of total space of a family of line bundles (tuples of vectors).
Its coordinate functions live in pulled-back lines. This file develops construction and API
from universal properties and identifies total spaces as affine space where all lines have
frames. See `TotalSpaceExists` for availability when the family is finite.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.PeriodRelations

variable {ι : Type} {X Y Z : Scheme.{0}}

namespace Tot

variable {L : ι → X.Line} (T : Tot L)

/-- Pullback. -/
abbrev pullOfSquare (f : Y ⟶ X) (p : Z ⟶ Y) (q : Z ⟶ T.space)
    (h : IsPullback p q f T.π) : Tot (fun i => f.lineMap (L i)) where
  space := Z
  π := p
  coord i := q.rawMap (T.coord i)
  reg i := by
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, h.w]
    simpa using (T.reg i).pull q
  universal g s hs := by
    obtain ⟨l, hl, hl'⟩ := T.universal (g ≫ f) s fun i => by simpa using hs i
    refine ⟨h.lift g l hl.symm, h.lift_fst .., fun i => ?_⟩
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, h.lift_snd, hl']
  hom_ext {W a b} hp hc := by
    apply h.hom_ext hp
    apply T.hom_ext
    · rw [Category.assoc, Category.assoc, ← h.w, ← Category.assoc, hp, Category.assoc]
    · simpa using hc

abbrev pull (f : Y ⟶ X) : Tot (fun i => f.lineMap (L i)) :=
  T.pullOfSquare f _ _ (.of_hasPullback _ _)

section
open AffineSpace hiding coord

variable (u : ι → X.Rawˣ) (hu : ∀ i, (L i).Reg (u i).val)

theorem reg_mul_inv_frame {f : Y ⟶ X} {s : Y.Raw} {i : ι}
    (hu : ∀ i, (L i).Reg (u i).val) (hs : (f.lineMap (L i)).Reg s) :
    Y.RegOn Set.univ (s * f.rawMap ↑((u i)⁻¹)) := by
  have : (1 : Y.Line).Reg (s * f.rawMap ↑((u i)⁻¹)) := by
    simpa using hs.mul ((hu i).inv.pull f)
  exact fun y _ => (this y).scheme

local notation "p" => 𝔸(ι; X) ↘ X

/-- If frames are given, affine space realizes a total space version. -/
abbrev ofFrames (hu : ∀ i, (L i).Reg (u i).val) : Tot L where
  space := 𝔸(ι; X)
  π := p
  coord i := raw X i * (p).rawMap (u i)
  reg i := ((hu i).pull p).left_mul' (regAt_raw i)
  universal f s hs := by
    obtain ⟨g, hg, hg'⟩ := exists_hom_raw f _ fun i => reg_mul_inv_frame u hu (hs i)
    refine ⟨g, hg, fun i => ?_⟩
    rw [map_mul, hg', ← RingHom.comp_apply _ (p).rawMap, ← Scheme.Hom.comp_rawMap, hg,
      mul_assoc, ← map_mul]
    simp
  hom_ext {Y f g} hp hc := by
    refine hom_ext_raw hp fun i => ?_
    specialize hc i
    rw [map_mul, map_mul,
      ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap,
      ← RingHom.comp_apply g.rawMap, ← Scheme.Hom.comp_rawMap, hp] at hc
    exact ((u i).isUnit.map _).mul_right_cancel hc

/-- Frames identify a total space with affine space. -/
def triv (hu : ∀ i, (L i).Reg (u i).val) : T.space ≅ 𝔸(ι; X) :=
  T.iso (ofFrames u hu)

@[reassoc (attr := simp)]
theorem triv_hom_over : (T.triv u hu).hom ≫ p = T.π :=
  T.iso_hom_π (ofFrames u hu)

@[reassoc (attr := simp)]
theorem triv_inv_π : (T.triv u hu).inv ≫ T.π = p :=
  T.iso_inv_π (ofFrames u hu)

@[simp]
theorem triv_inv_coord (i : ι) :
    (T.triv u hu).inv.rawMap (T.coord i) = raw X i * (p).rawMap (u i) :=
  T.iso_inv_coord (ofFrames u hu) i

@[simp]
theorem triv_hom_raw (i : ι) :
    (T.triv u hu).hom.rawMap (raw X i) = T.coord i * T.π.rawMap ↑((u i)⁻¹) := by
  have he : (T.triv u hu).hom.rawMap (raw X i * (p).rawMap (u i)) = T.coord i :=
    T.iso_hom_coord (ofFrames u hu) i
  rw [map_mul, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, triv_hom_over] at he
  rw [← he, mul_assoc, ← map_mul]
  simp

end

section

variable (f : Y ⟶ X) (u : ι → Y.Rawˣ)
  (hu : ∀ i, (f.lineMap (L i)).Reg (u i).val)

/-- Affine space parametrization after base change. -/
def chart (hu : ∀ i, (f.lineMap (L i)).Reg (u i).val) : 𝔸(ι; Y) ⟶ T.space :=
  ((T.pull f).triv u hu).inv ≫ pullback.snd _ _

theorem isPullback_chart : IsPullback (𝔸(ι; Y) ↘ Y) (T.chart f u hu) f T.π :=
  (IsPullback.of_hasPullback f T.π).of_iso ((T.pull f).triv u hu)
    (.refl _) (.refl _) (.refl _) (by simp) (by simp [chart]) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem chart_π : T.chart f u hu ≫ T.π = 𝔸(ι; Y) ↘ Y ≫ f :=
  (T.isPullback_chart ..).w.symm

@[simp]
theorem chart_coord (i : ι) :
    (T.chart f u hu).rawMap (T.coord i) =
      AffineSpace.raw Y i * (𝔸(ι; Y) ↘ Y).rawMap (u i) := by
  rw [chart, Scheme.Hom.comp_rawMap, RingHom.comp_apply]
  exact (T.pull f).triv_inv_coord u hu i

instance instIsOpenImmersionChart [IsOpenImmersion f] : IsOpenImmersion (T.chart f u hu) := by
  unfold chart
  infer_instance

end

variable [Finite ι]

theorem exists_frames (L : ι → X.Line) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧
      ∃ u : ι → U.toScheme.Rawˣ, ∀ i, (U.ι.lineMap (L i)).Reg (u i).val := by
  choose v hv using fun i => (L i).exists_frame' x
  have : ∀ᶠ y in nhds x, ∀ i, (L i).RegAt y (v i).val :=
    Filter.eventually_all.mpr fun i => (hv i).eventually
  obtain ⟨U, hU, hopen, hx⟩ := mem_nhds_iff.mp this
  let V : X.Opens := ⟨U, hopen⟩
  exact ⟨V, hx, fun i => Units.map V.ι.rawMap.toMonoidHom (v i),
    fun i => (LineBundle.reg_pull_ι (s := (v i).val) V).mpr (fun _ hy => hU hy i)⟩

theorem locally_triv (x : X) :
    ∃ U : X.Opens, x ∈ U ∧
      ∃ e : (T.π ⁻¹ᵁ U).toScheme ≅ 𝔸(ι; U.toScheme),
        e.hom ≫ 𝔸(ι; U.toScheme) ↘ U.toScheme = T.π ∣_ U := by
  obtain ⟨U, hx, u, hu⟩ := exists_frames L x
  let T' := T.pullOfSquare _ _ _ (isPullback_morphismRestrict T.π U)
  exact ⟨U, hx, T'.triv u hu, T'.triv_hom_over u hu⟩

set_option backward.isDefEq.respectTransparency false in
instance : Smooth T.π := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Smooth) fun x => ?_
  obtain ⟨U, hx, e, he⟩ := T.locally_triv x
  refine ⟨U, hx, ?_⟩
  rw [← he]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
instance : IsAffineHom T.π := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsAffineHom) fun x => ?_
  obtain ⟨U, hx, e, he⟩ := T.locally_triv x
  refine ⟨U, hx, ?_⟩
  rw [← he]
  infer_instance

end Tot
end OAI.NumberTheory.Transcendence.PeriodRelations
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_PeriodRelations_TotalSpace_Existence
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Total spaces exist

We use local representability applied to the expected functor of points.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
namespace OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace

variable {ι : Type} {X Y Z : Scheme.{0}} (L : ι → X.Line)

@[ext]
structure Point (Y : Scheme.{0}) where
  base : Y ⟶ X
  coord : ι → Y.Raw
  reg (i : ι) : (base.lineMap (L i)).Reg (coord i)

def Point.pull (f : Z ⟶ Y) (p : Point L Y) : Point L Z where
  base := f ≫ p.base
  coord i := f.rawMap (p.coord i)
  reg i := by simpa using (p.reg i).pull f

def points : Scheme.{0}ᵒᵖ ⥤ Type where
  obj Y := Point L Y.unop
  map f := ↾(Point.pull L f.unop)
  map_id Y := by
    apply ConcreteCategory.hom_ext; intro p
    apply Point.ext <;> simp [Point.pull]
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro p
    apply Point.ext <;> simp [Point.pull]

def pr : points L ⟶ yoneda.obj X where
  app _ := ↾Point.base
  naturality _ _ _ := by rfl

local notation "J" => Scheme.zariskiTopology

lemma glue_raw {S : Sieve Y} (h : S ∈ J Y)
    (s : ∀ {V} (f : V ⟶ Y), S f → V.Raw)
    (hc : ∀ {V W} (f : V ⟶ Y) (g : W ⟶ Y) (hf : S f) (hg : S g),
      (pullback.fst f g).rawMap (s f hf) = (pullback.snd f g).rawMap (s g hg)) :
    ∃! t : Y.Raw, ∀ {V} (f : V ⟶ Y) (hf : S f), f.rawMap t = s f hf := by
  have localValue (y : Y) : ∃ t : Y.Raw, ∀ {V} (f : V ⟶ Y) (hf : S f) (v : V), f v = y →
      f.rawMap t v = s f hf v := by
    obtain ⟨W, g, hopen, hg, w, hw⟩ := exists_open h y
    obtain ⟨t, ht⟩ := g.rawMap_surjective (s g hg)
    refine ⟨t, fun {V} f hf v hv => ?_⟩
    obtain ⟨p, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback v w (hv.trans hw.symm)
    apply ((pullback.fst f g).bijective_mapOs p).injective
    rw [← Scheme.Hom.rawMap_apply, ← Scheme.Hom.rawMap_apply, hc f g hf hg,
      ← ht, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, pullback.condition,
      Scheme.Hom.comp_rawMap, RingHom.comp_apply]
  choose t ht using localValue
  refine ⟨fun y => t y y, fun {V} f hf => ?_, ?_⟩
  · funext v
    exact ht _ f hf v rfl
  · intro t' ht'
    funext y
    obtain ⟨V, f, hopen, hf, v, rfl⟩ := exists_open h y
    apply (f.bijective_mapOs v).injective
    rw [← Scheme.Hom.rawMap_apply, ht' f hf]
    exact (ht _ f hf v rfl).symm

lemma sheaf_points : Presheaf.IsSheaf J (points L) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro Y S h a ha
  have hX : Presieve.IsSheaf J (yoneda.obj X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  obtain ⟨b, hb, ub⟩ := hX S h _ (ha.map (pr L))
  change Y ⟶ X at b
  change ∀ {V} (f : V ⟶ Y) (hf : S f), f ≫ b = Point.base (a f hf) at hb

  have glue (i : ι) := glue_raw h (fun f hf => Point.coord (a f hf) i)
    fun f g hf hg => congrArg (fun p => Point.coord p i)
      (ha _ _ hf hg (pullback.condition (f := f) (g := g)))
  choose t ht ut using glue

  have reg (i : ι) : (b.lineMap (L i)).Reg (t i) := by
    intro y
    obtain ⟨V, f, hopen, hf, v, rfl⟩ := exists_open h y
    apply (LineBundle.regAt_pull_iff f v).mp
    rw [ht i f hf, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hb f hf]
    exact Point.reg (a f hf) i v

  refine ⟨(⟨b, t, reg⟩ : Point L Y), ?_, ?_⟩
  · intro V f hf
    apply Point.ext
    · exact hb f hf
    · funext i
      exact ht i f hf
  · intro p hp
    apply Point.ext
    · apply ub
      intro V f hf
      exact congrArg Point.base (hp f hf)
    · funext i
      apply ut
      intro V f hf
      exact congrArg (fun p => Point.coord p i) (hp f hf)

section
variable (f : Y ⟶ X) (T : Tot (fun i => f.lineMap (L i)))

def chart : yoneda.obj T.space ⟶ points L :=
  yonedaEquiv.symm (show Point L T.space from
    ⟨T.π ≫ f, T.coord, fun i => by simpa using T.reg i⟩)

lemma exists_lift (g : Z ⟶ Y) (p : Point L Z) (h : g ≫ f = p.base) :
    ∃ t : Z ⟶ T.space, t ≫ T.π = g ∧ (chart L f T).app (op Z) t = p := by
  obtain ⟨t, ht, ht'⟩ := T.universal g p.coord fun i => by
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, h]
    exact p.reg i
  refine ⟨t, ht, ?_⟩
  apply Point.ext
  · change t ≫ T.π ≫ f = _
    rw [← Category.assoc, ht, h]
  · exact funext ht'

lemma square : IsPullback (yoneda.map T.π) (chart L f T) (yoneda.map f) (pr L) := by
  refine .of_forall_isPullback_app fun Z => (Types.isPullback_iff ..).mpr ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro t
    exact Category.assoc t T.π f
  · rintro t t' ⟨hπ, hc⟩
    exact T.hom_ext hπ fun i => congrArg (fun p => Point.coord p i) hc
  · exact fun g p h => exists_lift L f T g p h

lemma open_chart [IsOpenImmersion f] : IsOpenImmersion.presheaf (chart L f T) :=
  have : (IsOpenImmersion.presheaf.{0}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  MorphismProperty.of_isPullback (square ..) (MorphismProperty.relative_map inferInstance)
end

lemma local_surj (U : X → X.Opens) (hu : ∀ x, x ∈ U x)
    (T : ∀ x, Tot (fun i => (U x).ι.lineMap (L i))) :
    Presheaf.IsLocallySurjective J (Sigma.desc fun x => chart L _ (T x)) := by
  constructor
  intro Y p
  change Point L Y at p
  apply Scheme.mem_grothendieckTopology_iff.mpr
  let V (x : X) := p.base ⁻¹ᵁ U x
  have hv : TopologicalSpace.IsOpenCover V := by
    apply top_unique
    intro y _
    exact (le_iSup V (p.base y)) (hu _)
  refine ⟨Y.openCoverOfIsOpenCover V hv, ?_⟩
  rintro Z _ ⟨x⟩
  obtain ⟨t, -, ht⟩ := exists_lift L _ (T x) (p.base ∣_ U x)
    (Point.pull L (V x).ι p) (isPullback_morphismRestrict p.base (U x)).w
  refine ⟨(Sigma.ι (fun x => yoneda.obj (T x).space) x).app _ t, ?_⟩
  erw [← NatTrans.comp_app_apply, Sigma.ι_desc]
  exact ht

lemma representable [Finite ι] : (points L).IsRepresentable := by
  choose U hu he using Tot.exists_frames L
  choose v hv using he
  let T (x : X) := Tot.ofFrames _ (hv x)
  have := local_surj L U hu T
  exact Scheme.LocalRepresentability.isRepresentable
    (F := ⟨points L, sheaf_points L⟩)
    (f := fun x => chart L _ (T x)) (fun x => open_chart L _ (T x))

lemma toTot (e : (points L).RepresentableBy Y) : Nonempty (Tot L) := by
  let u : Point L Y := e.homEquiv (𝟙 Y)
  refine ⟨⟨Y, u.base, u.coord, u.reg, ?_, ?_⟩⟩
  · intro Z f s hs
    obtain ⟨g, hg⟩ := e.homEquiv.surjective (⟨f, s, hs⟩ : Point L Z)
    rw [e.homEquiv_eq] at hg
    exact ⟨g, congrArg Point.base hg, congrFun (congrArg Point.coord hg)⟩
  · intro Z f g hb hc
    apply e.homEquiv.injective
    rw [e.homEquiv_eq f, e.homEquiv_eq g]
    apply Point.ext
    · exact hb
    · exact funext hc

theorem assemblyStepTotExists : TotalSpaceExists := by
  intro ι h X L
  have := representable L
  exact toTot L (points L).representableBy

end OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_DSLGrid
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

namespace LoomGrid

variable {n m b : ℕ}

theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')

/-! ### Disk calculation by sweeping rows -/

section

open Map

theorem cell_glue (u r d l : _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (closed : u + r + d + l = 0)
    (X : List _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]

theorem row_sweep (u r d l : Fin (m+1) → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs

theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt

end

def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none

theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]

theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb

/-! ### Installing a loom -/

variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)

def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1

def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2

def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩

def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)

end LoomGrid

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_HostSimulate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable {s : Scale}

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes -/

/-! ## Legal payloads -/

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

/-! ## Complexity -/

/-! ## Input and packet correspondence -/

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

open Recut

/-! ## Checking the count -/

variable (a : Tape A)

def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val

def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

/-! ## Matching counts -/

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

end Session
end Sim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild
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

variable {s : Scale}

namespace Starter

variable (A : Starter s)

def worker (j : A.Job) : A.Worker := (j.key, j.index)

end Starter

namespace Stage

variable {A : Starter s} (E : Stage A)

def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)

/-! ## Reading fields off terminal records -/

variable {n : Index s}

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

/-! ## Checking the knitting, on padded colors -/

def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)

abbrev Balanced := Bal (E.socket ∘ E.tile)

variable {V : Type} [Fintype V]

/-! ## Combining local checks -/

def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)

def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Diagonal_PhaseBOutput
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid worker fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ### Row statistics -/

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

variable (p : A.Profile) (v : Jobs.Choices E.State p)

/-! ### The soup -/

attribute [local instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.colorFinite
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)

def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0

/-- The output rows are the decorated kit records.

Charge components:
* packets posted into the original public coordinates;
* grammar acceptance plus one volume coordinate, with constant offsets supplied
  at the exterior;
* key uniqueness via root count (threshold 1);
* per-worker check charges from `Rows` (threshold zero).

The output exponent adds the packet contribution to the kit fee exponent. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

/-! ### Validity of an aggregate -/

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))

/-! ### Gate fees -/

/-! ### Local checks -/

/-! ### Exterior charges -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

variable (v : Profile) {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

/-! ### Selector scaling -/

/-! ### Sharp sum bounds -/

variable {I : Type} [Fintype I] {n : ℕ}

lemma sum_le (hL : L.supp ⊆ s) (t : I → X → ℂ) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hh : 0 ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (v.nonneg ..) _) hh hd,
    Real.rpow_inv_rpow (v.nonneg ..) hd.ne']
  refine v.le_of_weight hL t (by positivity) (fun n f => ?_)

  have hw : 0 ≤ v.weight s L t f := mul_nonneg (v.nonneg ..) (by positivity)
  rw [pow_rpow_comm hh, ← Real.rpow_inv_rpow hw hd.ne', ← v.group_eq _ f hd, v.pow_sum]
  exact Real.rpow_le_rpow (v.group_nn ..) (Finset.single_le_sum
    (fun a _ => v.group_nn (L := L) t (v.overhead s)⁻¹ a) (Finset.mem_univ _)) hd.le

/-! ### Direct sum -/

lemma direct {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ = ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hy : 0 ≤ v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ :=
    Real.rpow_nonneg (v.nonneg ..) _
  refine le_antisymm (v.sum_le hL t hd) (le_of_slow I hy zero_le_one (fun n => ?_))
  rw [v.pow_sum, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|⟨⟨f, rfl⟩⟩
  · rw [group, Fintype.sum_empty]
    positivity
  rw [v.group_eq _ _ hd, pow_rpow_comm (v.nonneg ..)]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (by positivity)) (v.weight_le ht hs hL f)
    (by positivity)

end Profile

/-! ### Dropping labels -/

namespace Profile

variable (v : Profile) {s t : Finset Plane}

/-! ### TP upper bound -/

lemma bound_sum {X I : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp ⊆ s) [Fintype I] {T : I → X → ℂ} {p : ℝ} (h : ∀ i, v.ρ L (T i) ≤ 2 ^ p) :
    v.ρ L (∑ i, T i) ≤ 2 ^ (p + v.overhead s * bits I) := by
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  obtain ⟨i, hi⟩ := v.sum hL T
  exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))

variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}

lemma Good.tp (hv : v.Good) (h : TP L T p) : v.ρ L T ≤ 2 ^ p := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  have hnn := v.overhead_nn s
  refine le_exp_of_forall fun ε hε => ?_
  obtain ⟨n, hn, I, _, U, hc, hU, he⟩ := ((eventually_gt_atTop 0).and
    (h (ε / (1 + v.overhead s)) (by positivity))).exists
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, he]
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i => hv.supply (hU i))).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
    (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
  field_simp
  ring

/-! ### FlatTest : exactly the tight profiles -/

end Profile

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Tensor_Flat_Upgrade
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upgrade to wires

An asymptotically lossless relaying procedure on powers of tensors.
We show that the price of labels in a tight profile is given exactly
by mean width. Crucially, the relay uses integral coefficients with
controlled magnitude, so we can later transport mesh obstructions
with acceptable tolerances.

The atomic step is a cap (see Geometry and Mask): add a site to
a label and simultaneously extract a wire, paying the change in
prescribed cost via TP.

To upgrade, add two sufficiently far opposite points then drop the
original label sites, leaving only wires. This suffices by geometry
of width in the plane.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter
open scoped Classical

namespace Reso

variable {A B C : Reso} {p q b c : ℝ} {J : Type} [Fintype J] [DecidableEq J]

namespace Gives

lemma price_le (h : A.Gives B p b) {v : Profile} (hv : v.Good) :
    B.price v ≤ A.price v * 2 ^ p := by
  obtain ⟨r⟩ := h
  unfold price
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv.tp r.budget) (v.nonneg ..))
  rw [← v.mul]
  apply v.mono
  have hs : (B.L.prod A.L).Local (A.L.prod (A.L.prod B.L))
      (fun z => (z.2, z.2, z.1)) := fun _ _ _ e => ⟨e.2, e.2, e.1⟩
  simpa only [mul_one, tmul_apply, r.send] using Layout.res_pull_contract (tmul A.T r.k) hs
    ((B.L.prod A.L).pure_const 1)

end Gives

/-! ### Reduction to wires -/

lemma log_le {v : Profile} (hv : v.Good) {r x y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : A.Gives B (r * n) b) (hx : A.price v = 2 ^ (x * n)) (hy : B.price v = 2 ^ (y * n)) :
    y ≤ x + r := by
  have ht := h.price_le hv
  rwa [hy, hx, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2), ← add_mul,
    mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<n)] at ht

lemma Ready.lower (h : A.Ready p b) {v : Profile} (hv : v.Tight) (hq : A.price v = 2 ^ q) :
    p ≤ q := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨B, r, hr, g⟩ := h ε he
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and g).exists
  have hb := log_le hv.good hn f (price_pow_eq hq n) (price_pow_eq (hr.2 _ hv) n)
  linarith only [hb]

end Reso

open Reso
namespace Cap

variable {s t : Finset Plane} {a b c : Plane} (I : Type) [Fintype I] [Nonempty I]

variable {I}


variable (I)

variable {k : ℕ}

/-! ### Tight prices -/

variable {v : Profile}

lemma Step.upper (h : Step s t a b c) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and (h.relay Bool he)).exists
  rw [bits_bool, mul_one] at f
  have e : (edge a b Bool).price v = 2 ^ dist a b := by
    rw [(edge_done a b Bool).2 v hv, bits_bool, mul_one]

  have hb := log_le hv.good hn f (y := v.overhead t + dist a b)
    (price_pow_eq (bool_price ..) _) (by
      rw [price_mul, price_pow_eq (bool_price ..), price_pow_eq e, add_mul,
        Real.rpow_add (by norm_num : (0:ℝ)<2)])
  linarith only [hb, h.exact_gain]

lemma Chain.upper (h : Chain s t k) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  induction h with
  | refl => exact le_rfl
  | cons step _ ih => exact ih.trans (step.upper hv)

end Cap

theorem Profile.Tight.overhead {v : Profile} (hv : v.Tight) (s : Finset Plane) :
    v.overhead s = width s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    simp [width]
  have lo := (Cap.ready Bool hs).lower hv (Cap.bool_price v s)
  rw [bits_bool, mul_one] at lo
  refine le_antisymm ?_ lo
  clear lo
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image s norm hs
    rw [← Finset.insert_erase hz]
    rcases (s.erase z).eq_empty_or_nonempty with he|hne
    · have eq : width {z} = 0 := by simpa using Cap.width_pair z z
      rw [he, v.overhead_subsingleton (by simp)]
      simp [eq]
    have hu := (Cap.chain hne (fun x hx => hm x (Finset.mem_of_mem_erase hx))).upper hv
    exact sub_nonpos.mp (hu.trans (sub_nonpos.mpr (ih _ (Finset.erase_ssubset hz) hne)))

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_AlgebraicPoint_FieldOfDefinition
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic points in the headline statements

We use actual scheme-theoretic points with values in an algebraic
closure (or other extension), and the actual intermediate field of
definition, the image of the residue field.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

namespace AlgPoint

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable (x : AlgPoint π Ω)

/-- Field of definition K(x). -/
def field : IntermediateField K Ω where
  carrier := x.val.evalField
  mul_mem' := mul_mem
  add_mem' := add_mem
  inv_mem' := fun _ => inv_mem
  algebraMap_mem' r := by
    apply Scheme.pt.evalField_pt_le π x.val
    rw [x.liesOver, Scheme.pt.evalField_eq_sp, Sp.toRingHom_pt]
    exact Subfield.subset_closure ⟨r, rfl⟩

lemma defined_iff (E : IntermediateField K Ω) :
    (∃ y : X.pt E, y.map E.val.toRingHom = x.val) ↔ x.field ≤ E := by
  have he : Set.range E.val.toRingHom = E := Subtype.range_coe
  rw [Scheme.pt.exists_map_field_iff, he, ← x.val.coe_evalField]
  rfl

def fromResidue : X.residueField x.support →+* x.field :=
  x.val.evalRes.codRestrict x.field (fun r => ⟨r, rfl⟩)

lemma fromResidue_surjective : Function.Surjective x.fromResidue := by
  rintro ⟨_, r, rfl⟩
  exact ⟨r, rfl⟩

/-- The point over its field of definition. -/
def desc : X.pt x.field := (X.ptRes x.support).map x.fromResidue

lemma map_desc : x.desc.map x.field.val.toRingHom = x.val := by
  rw [desc, Scheme.pt.map_map]
  exact x.val.ptRes_map_evalRes

lemma desc_over : x.desc.hom ≫ π = Sp.map (algebraMap K x.field) := by
  have : π.pt x.desc = Sp.pt (algebraMap K x.field) := by
    apply Scheme.pt.map_field_injective x.field.val.toRingHom
    dsimp only
    rw [← Scheme.pt.pt_map, x.map_desc, x.liesOver, Sp.pt_map]
    rfl
  exact congrArg Scheme.pt.hom this

instance instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc : IsPreimmersion x.desc.hom := by
  have : IsClosedImmersion (Sp.map x.fromResidue) :=
    IsClosedImmersion.spec_of_surjective _ x.fromResidue_surjective
  rw [desc, Scheme.pt.hom_map]
  infer_instance

variable [Algebra.IsAlgebraic K Ω] [IsSeparated π] [LocallyOfFiniteType π]

instance instFiniteSubtypeMemIntermediateFieldField : Module.Finite K x.field := by
  have hi : IsIntegralHom (x.desc.hom ≫ π) := by
    rw [x.desc_over]
    apply IsIntegralHom.SpecMap_iff.mpr
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hi' := IsIntegralHom.of_comp x.desc.hom π
  have hcl : IsClosedImmersion x.desc.hom :=
    .of_isPreimmersion _ x.desc.hom.isClosedMap.isClosed_range
  have h : IsFinite (x.desc.hom ≫ π) :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨hi, inferInstance⟩
  rw [x.desc_over] at h
  exact RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp h)

instance instNumberFieldSubtypeMemIntermediateFieldField [NumberField K] : NumberField x.field :=
  NumberField.of_module_finite K _

end AlgPoint
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_AlgebraicPoint_TruncatedInequality
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

/-- Weil height on algebraic points: agrees up to bounded error with
the model formula, evaluated over K(x) at a basis vector. -/
def IsWeilHeight {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} [IsProper π]
    (L : X.Line) (h : AlgPoint π (AlgebraicClosure K) → ℝ) : Prop :=
  ∃ (m : LineModel π L) (H : HermitianMetric L) (C : ℝ),
    ∀ x, |h x - cvHeight m H x.desc 1| ≤ C

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_ConjugateSequences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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

variable {ι K : Type} [Field K] {F : ι → Type} [∀ i, Field (F i)]

structure Witness (u : Ultrafilter ι) (eval : K → ∀ i, F i) (H : ι → ℝ)
    {I : Type} (x : I → K) where
  N : ι → Type
  [fieldN : ∀ i, Field (N i)]
  [nfN : ∀ i, NumberField (N i)]
  G : Type
  [group : Group G]
  [fin : Fintype G]
  emb : G → ∀ i, F i →+* N i
  r : ι → ℕ
  r_pos (i) : 0 < r i
  marks (i) : Marks (r i) (tests (fun g j => emb g i (eval (x j) i)))
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  φ : E →+* Ultrafield u N
  small (z : E) : ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C * H i
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  rep_θ (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = φ (θ g z)
  rel_inv (g z) : (∀ h : G, (∀ y, h • θ g y = θ g y) → h • z = z) →
    ∃ a : ∀ i, F i, Ultrafield.mk (fun i => emb g i (a i)) = φ z
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)
  rat (z : L) : ∃ q : ι → ℚ, Ultrafield.mk (fun i => (q i : N i)) = φ (algebraMap L E z)
  t : L
  marker : Ultrafield.mk (fun i => (r i : N i)) = φ (algebraMap L E t)

namespace Witness
attribute [instance] fieldN nfN group fin fieldE charE fgE act fieldL charL alg finite

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dlog Jacobians for function-field coordinates

Preparations for the last step toward Theorem A, obtaining the height
inequality from the number field Jacobian bound.
* Represent function-field elements at varying points converging to the
  generic point.
* Finite atlas of rational functions giving Jacobians which realise frames.
-/

section
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence Filter Topology

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge

variable {X : Scheme.{0}} [IsIntegral X]

local notation "η" => genericPoint X
local notation "K" => X.Fn

open KaehlerDifferential

/-- A rational function represented by a unit near a given point. -/
def UnitAt (c : X) (a : K) : Prop :=
  ∃ u : X.Rawˣ, X.RegAt c u ∧ X.atGen u = a

variable [CharZero X.Fn]

/-- A common trivialization at the generic point, and finitely many frames
covering `X` represented by dlog Jacobians w.r.t. that trivialization.
Away from `D` the frame can be chosen using only units. -/
structure Atlas (L : X.Line) (D : Set X) where
  n : ℕ
  b : Module.Basis (Fin n) K Ω[K⁄ℚ]
  refFrame : X.Rawˣ
  A : Type
  [finite_A : Fintype A]
  f : A → Fin n → K
  nonzero : ∀ a i, f a i ≠ 0
  frame : A → X.Rawˣ
  ratio : ∀ a, X.RegAt η (refFrame⁻¹.val * (frame a).val) ∧
    X.atGen (refFrame⁻¹.val * (frame a).val) = b.det (fun i => dlog ℚ (f a i))
  cover : ∀ c, ∃ a, L.RegAt c (frame a).val ∧ (c ∉ D → ∀ i, UnitAt c (f a i))

attribute [instance] Atlas.finite_A

namespace Atlas
variable {L : X.Line} {D : Set X} (T : Atlas L D)

instance instNonemptyA : Nonempty T.A := (T.cover η).nonempty

end Atlas

open TopologicalSpace

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_GlobalCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global cost computation

Assume failure of the arithmetic inequality, and choose bad selectors
of charts. To each conjugate copy of the function field we associate
a cost function on spots, with *negative* integral.

The cost is minus log of the Jacobian, plus a price which accounts
for ramification and nonunit coordinates, truncated at primes not
marked. The truncation ensures density domination for transfer to the
measure on spots. The local computation will show that these very costs
work at every spot.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Module Function OAI.NumberTheory.Transcendence.Arith

namespace Witness

open _root_.MeasureTheory Topology
open ArithmeticLimit (Controlled)

variable {ι K I A : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)

abbrev Site := Σ i, Place (W.N i)

variable [∀ i, NumberField (F i)]

@[expose] def base (g : W.G) (z : W.Site) : Place (F z.1) :=
  z.2.comap (W.emb g z.1)

variable {D : Type} (ℓ : ArithmeticLimit u H W.N W.φ)

/-- Limit of normalized prices for a fixed tuple. -/
@[expose] def Pays (v : ℓ.V) (g : W.G) (y : D → K) (p : ℝ) : Prop :=
  Tendsto (fun z : W.Site =>
    price (W.base g z) (W.r z.1) (fun j => eval (y j) z.1) / ℓ.scl z)
    (ℓ.spot v) (𝓝 p)

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_ArithmeticJacobian_LocalCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local computation at a spot

Apply the local dlog determinant estimates to conjugate copies
in a GloballyValuedField limit. Crucially, we use the *actual* step at an arithmetic
place to upgrade a strict determinant estimate for units to a
ramification bound; and invariance of the determinant is used to
round on the right value group (of F rather than N).

* When `τ = 0` this is the fully logarithmic case.
* When `τ > 0` and we are over unmarked primes, use étaleness
  (via unit tests).
* When `τ > 0` and we are over marked primes, there is an
  invariant uniformizer (given by the marker). This is where
  `det_discrete` applies.

In all cases we get the bound charged by the limit price;
see `Witness.spot_bound`.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter Topology OAI.NumberTheory.Transcendence.Arith

namespace Witness

variable {ι K I : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)
  (ℓ : ArithmeticLimit u H W.N W.φ)
  (v : ℓ.V)

local notation "w" => GloballyValuedField.abs (ArithmeticLimit.G ℓ) v
local notation "τv" => ArithmeticLimit.τ ℓ v
local notation "embL" => algebraMap (Witness.L W) (Witness.E W)

@[expose] def ball : Set (Derivation ℚ W.L W.L) :=
  {d | ∀ z, (τv = 0 ∨ w (embL z) = 1) → w (embL (d z / z)) ≤ 1}

end Witness

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Birational_Hartogs
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hartogs and descent along a proper birational morphism

* `Birat.mem_isoLocus_of_valuationRing`: a proper birational map with
  reduced source and integral target is an isomorphism near points with
  valuation ring stalk, in particular all DVR stalks.
* `Eff.of_dvr`: on an open containing all DVR stalks is enough (normal locally
  Noetherian integral base).
* `Eff.descend_birat`, `QEff.descend_birat`: effective upstairs + lines match on
  the isomorphism locus ⇒ effective downstairs.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {f : Y ⟶ X}

@[expose] def EffExceptional (f : Y ⟶ X) (M : Y.Line) : Prop :=
  ∃ s : Y.Raw, M.Reg s ∧ ∀ y, f y ∈ isoLocus f → IsUnit (s y)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_ChartBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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
open OAI.NumberTheory.Transcendence.Arith.Gauge

/-! ## Arithmetic -/

/-! ## Realizing orders -/


/-! ## Costs -/

variable {A I : Type} [Fintype I]

/-! ## Scaling and bounds -/

open Asymptotics

variable {S : Type}

namespace Scale

variable {μ : Scale S}

abbrev Moderate (μ : Scale S) (x : S → ℚ) : Prop := (fun s => height (x s)) =O[μ.l] μ.H

lemma moderate_of_bound {x : S → ℚ}
    (h : ∃ C : ℝ, ∀ᶠ s in μ.l, height (x s) ≤ C * μ.H s) :
    μ.Moderate x := by
  obtain ⟨C, h⟩ := h
  apply isBigO_iff.mpr
  use C
  filter_upwards [μ.nonneg, h] with s hs h'
  simpa only [Real.norm_of_nonneg (height_nonneg _), Real.norm_of_nonneg hs]


lemma moderate_one : μ.Moderate 1 :=
  moderate_of_bound ⟨0, by simp⟩

end Scale


/-! ## Logarithmic Jacobians -/

variable {I A : Type} [Fintype I] [DecidableEq I]


/-- A menu of charts and their logarithmic Jacobians. -/
structure Menu (μ : Scale S) (I A : Type) [Fintype I] [DecidableEq I] where
  D : I → Derivation ℚ μ.K μ.K
  y : A → I → S → ℚ
  j : A → S → ℚ
  jacobian (a) : μ.q (j a) = jac D (fun i => μ.q (y a i))
  j_ne (a) : μ.q (j a) ≠ 0
  moderate (a i) : μ.Moderate (y a i)
  base : A
  generates (a i) : μ.q (y a i) ∈
    IntermediateField.adjoin ℚ (Set.range fun k => μ.q (y base k))

namespace Menu

variable {μ : Scale S} (M : Menu μ I A)

def ground : IntermediateField ℚ μ.K :=
  IntermediateField.adjoin ℚ (Set.range fun k => μ.q (M.y M.base k))

lemma y_mem (a i) : μ.q (M.y a i) ∈ M.ground := M.generates a i

lemma jac_ne (a) : jac M.D (fun i => μ.q (M.y a i)) ≠ 0 := M.jacobian a ▸ M.j_ne a

lemma y_ne (a i) : μ.q (M.y a i) ≠ 0 := ne_zero_of_jac (M.jac_ne a) i

def values (s : S) (a : A) (i : I) : ℚ := M.y a i s


def gain (cost : Place ℚ → (I → ℚ) → ℝ)
    (s : S) (c : Place ℚ → A) (v : Place ℚ) : ℝ :=
  logv v (M.j (c v) s) - cost v (M.values s (c v))

/-- Mean net gain bounded above by little-oh of the scale,
for every sequence of chart choices. -/
def Bound (cost : Place ℚ → (I → ℚ) → ℝ) : Prop :=
  ∀ (c : S → Place ℚ → A) {ε : ℝ}, 0 < ε →
    ∀ᶠ s in μ.l, mean (M.gain cost s (c s)) ≤ ε * μ.H s

end Menu

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_AuxiliaryCoordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable {I A J : Type} [Fintype I] [DecidableEq I]

/-! ## Jacobian invariance -/


namespace Menu

variable {M : Menu μ I A}

/-! ## Choosing independent auxiliaries -/


/-! ## Expanding -/

section

/-- Configuration to expand with J auxiliaries and an additional menu B.
Extra coordinates: zⱼ = wⱼ · tⱼ, where wⱼ is from the ground field.
Main coordinates: yᵢ · z_{key(i)} ^ nᵢ. -/
structure Expansion (M : Menu μ I A) (J B : Type) where
  key : A × B → I → J
  n : A × B → I → ℤ
  w : A × B → J → S → ℚ
  w_ne (p j) : μ.q (w p j) ≠ 0
  w_mem (p j) : μ.q (w p j) ∈ M.ground
  w_mod (p j) : μ.Moderate (w p j)

variable {B : Type}

def Expansion.z (e : Expansion M J B) (t : J → S → ℚ) (p : A × B) (j : J) : S → ℚ :=
  e.w p j * t j

def Expansion.coords (e : Expansion M J B) (t : J → S → ℚ) (p : A × B) :
    I ⊕ J → S → ℚ :=
  Sum.elim (fun i => M.y p.1 i * e.z t p (e.key p i) ^ e.n p i) (e.z t p)

end

namespace Expansion

variable {B : Type} (e : Expansion M J B)

lemma coords_left (t p i) :
    μ.q (e.coords t p (.inl i)) =
      μ.q (M.y p.1 i) * μ.q (e.z t p (e.key p i)) ^ e.n p i := by
  rw [coords, Sum.elim_inl, map_mul, Scale.q_zpow]


/-! ## Removing noise -/


open OAI.NumberTheory.Transcendence.Arith.Gauge

end Expansion
end Menu
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Boundary_TruncatedCosts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds with full and truncated costs

From the integer case, use denominator auxiliaries to get the bound
with full costs for arbitrary rational coordinates. Then use one
well-chosen auxiliary to absorb high contacts, truncating the cost.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {S I A : Type} [Fintype I] [DecidableEq I] {μ : Scale S} (M : Menu μ I A)

/-! ## Denominators -/

namespace Denominator

variable [DecidableEq A]

/-- Each coordinate in the menu is paired with one auxiliary,
namely a denominator. A chart gets numerator and denominator for
each of its own coordinates; for coordinates from other charts,
it gets denominator OR numerator. -/
def expand : M.Expansion (A × I) (A × I → Bool) where
  key p i := (p.1, i)
  n _ _ := 1
  w p j := if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1
  w_ne p j := by
    split
    · exact M.y_ne _ _
    · rw [map_one]; exact one_ne_zero
  w_mem p j := by
    split
    · exact M.y_mem _ _
    · rw [map_one]; exact M.ground.one_mem
  w_mod p j := by
    split
    · exact M.moderate _ _
    · exact Scale.moderate_one


end Denominator


/-! ## Truncation -/


open Truncate

end OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

/-! ## Formulation on purely transcendental fields -/
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Counting_ContactIndicator
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Basic properties of the contact indicator. -/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField Filter
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {F : Type} [Field F] [NumberField F]

lemma countingBase_finiteType (S : Finset (FinPlace K)) :
    Algebra.FiniteType ℤ (countingBase S) := by
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  choose f hf using h
  have flt (v : FinPlace K) : v.abv (f v) < 1 := by
    rw [v.abv_of_span_eq_pow (hf v)]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step hn.ne')
  have fnz (v : FinPlace K) : (f v : K) ≠ 0 := by
    rw [Ne, ← v.abv.eq_zero]
    rw [v.abv_of_span_eq_pow (hf v)]
    exact inv_ne_zero (pow_ne_zero n v.step_pos.ne')
  let a : K := ∏ v ∈ S, (f v : K)
  have anz : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => fnz v)
  have alt (v : FinPlace K) (hv : v ∈ S) : v.abv a < 1 := by
    unfold a
    rw [map_prod, Finset.prod_eq_single_of_mem v hv]
    · exact flt v
    · intro w _ h
      exact FinPlace.abv_of_span_eq_pow_ne (hf w) h.symm
  have aeq (v : FinPlace K) (hv : v ∉ S) : v.abv a = 1 := by
    unfold a
    rw [map_prod]
    exact Finset.prod_eq_one fun w hw =>
      FinPlace.abv_of_span_eq_pow_ne (hf w) (ne_of_mem_of_not_mem hw hv).symm

  refine Algebra.FiniteType.trans (S := 𝓞 K) inferInstance ?_
  rw [← Subalgebra.fg_iff_finiteType, Subalgebra.fg_def]
  refine ⟨{a⁻¹}, Set.finite_singleton _, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    intro v hv
    rw [← FinPlace.abv_le_one_iff, map_inv₀, aeq v hv, inv_one]
  intro x hx
  have sx : ∀ᶠ i : ℕ in atTop, ∀ v ∈ S, v.abv (x * a^i) ≤ 1 := by
    rw [eventually_all_finset]
    intro v hv
    simp_rw [map_mul, map_pow]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.abv.nonneg _) (alt v hv)).const_mul (v.abv x)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  obtain ⟨i, hi⟩ := sx.exists
  have : _root_.IsIntegral ℤ (x * a^i) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    by_cases hv : v ∈ S
    · exact hi _ hv
    rw [map_mul, map_pow, aeq v hv, one_pow, mul_one, FinPlace.abv_le_one_iff]
    exact hx _ hv
  let y : 𝓞 K := ⟨_, this⟩
  have e : x = algebraMap (𝓞 K) K y * (a⁻¹)^i := by
    change x = x * _ * _
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ anz, one_pow, mul_one]
  rw [e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (pow_mem (Algebra.subset_adjoin (Set.mem_singleton a⁻¹)) _)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Counting_Model
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.Hom.isClosedImmersion_from_base _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of proper models

For `X` proper integral over a number field `K`, spread it out as a
separated scheme of finite type over the ring of integers. Embed that
in a proper scheme by Nagata compactification; then take the schematic
closure of `X`. This gives an integral proper model.

Base change then supplies counting models over rings of S-integers.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField Filter
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {F : Type} [Field F] [NumberField F]

namespace Model

open OAI.NumberTheory.Transcendence.Spread

/-- Spread the underlying separated scheme. -/
lemma spread (π : X ⟶ Sp K) [IsSFT π] :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ Sp (𝓞 K)), IsSFT p ∧
      ∃ j, IsPullback j π p (Sp.map (algebraMap (𝓞 K) K)) := by
  let T := (RingTower.factorial (𝓞 K) K).spec
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsFP (show X ⟶ T.obj ⊤ from π) := (⟨⟩ : IsFP π)
  obtain ⟨i, hi, h⟩ := (Tower.descendsWith_of_spreads (X := T) @IsSeparated (f := π)
    (inferInstance : IsSeparated π)).exists_stage
  lift i to ℕ using hi
  let A := Localization.Away (i.factorial : 𝓞 K)
  let φ : A →+* K :=
    IsLocalization.Away.lift _ (RingTower.factorial_unit (𝓞 K) K i)
  obtain ⟨Y, p, j, hp, pb, hsep⟩ :
      ∃ (Y : Scheme.{0}) (p : Y ⟶ Sp A), ∃ j, IsFP p ∧
        IsPullback j π p (Sp.map φ) ∧ IsSeparated p := h
  let u := Sp.map (algebraMap (𝓞 K) A)
  have : IsOpenImmersion u := IsOpenImmersion.of_isLocalization (i.factorial : 𝓞 K)
  refine ⟨Y, p ≫ u, ⟨⟩, j, ?_⟩
  suffices sq : IsPullback (Sp.map φ) (𝟙 _) u (Sp.map (algebraMap (𝓞 K) K)) by
    simpa only [Category.comp_id] using pb.paste_vert sq
  refine IsPullback.of_vert_isIso_mono ⟨?_⟩
  rw [Category.id_comp, ← Sp.map_comp]
  congr 1
  exact RingHom.ext fun _ => IsLocalization.Away.lift_eq _ (RingTower.factorial_unit (𝓞 K) K i) _

open OAI.NumberTheory.Transcendence.PeriodRelations in
lemma pack {S Y : Scheme.{0}} [IsAffine S] (p : Y ⟶ S) [IsSFT p] :
    ∃ (P : Scheme.{0}) (q : P ⟶ S), IsProper q ∧
      ∃ i, IsOpenImmersion i ∧ i ≫ q = p := by
  let := Nagata.assemblyStep
  obtain ⟨⟨M⟩⟩ := Nagata.compactifiable (SFT.mk Y p)
  exact ⟨_, M.P.π, M.proper, M.j.hom, M.pair.openImm, M.j.over⟩

local notation "gen" => Sp.map (algebraMap (𝓞 K) K)

attribute [local instance] OAI.NumberTheory.Vojta.Geometry.Model.instIsPreimmersionMapRingOfIntegersAlgebraMap
lemma preimmerse (π : X ⟶ Sp K) [IsSFT π] :
    ∃ (P : Scheme.{0}) (q : P ⟶ Sp (𝓞 K)), IsProper q ∧
      ∃ f, IsPreimmersion f ∧ f ≫ q = π ≫ gen := by
  obtain ⟨Y, p, hp, j, pb⟩ := spread π
  obtain ⟨P, q, hq, i, hi, hi'⟩ := pack p
  have : IsPreimmersion j :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) pb.flip inferInstance
  exact ⟨P, q, hq, j ≫ i, inferInstance, by rw [Category.assoc, hi', pb.w]⟩

lemma proper_models : ProperModelExists := by
  intro K _ _ X π _ _
  have : IsSFT π := ⟨⟩
  obtain ⟨P, q, hq, f, hf, e⟩ := preimmerse π
  obtain ⟨Z, hZ, p, hp, j, pb, -⟩ := takeClosure π q f e
  exact ⟨Z, hZ, p, hp, j, pb⟩

end Model

theorem properModelExists : ProperModelExists :=
  Model.proper_models

theorem countCertificate : CountCertificate where
  localization := Model.localization
  residue := Model.residue
  strict_model := Model.strict_model properModelExists
  flat := Model.flat_pb

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_Metric
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.pt_conj _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal properties of Weil heights

Including finite support of local formulas, group operations and pullback;
local estimates for any regular section along ultrafilters with center.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {L M : X.Line}

section Local

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

variable {u : Ultrafilter ι} {v : ∀ i, Place (F i)} {p q r : ι → ℝ}
variable {x : ∀ i, X.pt (F i)} {c : X}

namespace IsCenter

/-- Upper bound for a section relative to a local frame. -/
lemma section_upper (h : IsCenter u x v c) {s t : X.Raw} (hs : L.RegAt c s)
    (ht : L.RegAt c t) (hn : IsUnit (t c)) :
    ∃ C : PlaceBound, ∀ᶠ i in u, (x i).eval s ≠ 0 →
      Real.log ((v i).abv ((x i).eval s)) - Real.log ((v i).abv ((x i).eval t))
        ≤ C (v i).base := by
  obtain ⟨r, hr, he⟩ := ht.exists_inv hn
  change X.Raw at r
  have hrs : (1 : X.Line).RegAt c (s * r) := by simpa only [mul_inv_cancel] using hs.mul hr
  obtain ⟨C, hc⟩ := h.upper hrs.scheme
  refine ⟨C, ?_⟩
  filter_upwards [hc, h.support.eventually he, h.eventually_ne ht hn] with i hi he ht hs
  have e : (x i).eval t * (x i).eval r = 1 := by
    rw [← map_mul, ← map_one (x i).eval]
    exact (x i).eval_congr he
  have er := eq_inv_of_mul_eq_one_right e
  rw [map_mul, er, ← div_eq_mul_inv, map_div₀] at hi
  have hs := (v i).abv.pos hs
  have ht := (v i).abv.pos ht
  rw [← Real.log_div hs.ne' ht.ne', Real.log_le_iff_le_exp (div_pos hs ht)]
  exact hi

lemma change_frame (h : IsCenter u x v c) {s t : X.Raw}
    (hs : L.RegAt c s) (hs' : IsUnit (s c)) (ht : L.RegAt c t) (ht' : IsUnit (t c)) :
    AdNear u v (fun i => Real.log ((v i).abv ((x i).eval s)))
      (fun i => Real.log ((v i).abv ((x i).eval t))) := by
  obtain ⟨C, hc⟩ := h.section_upper hs ht ht'
  obtain ⟨D, hd⟩ := h.section_upper ht hs hs'
  refine ⟨C ⊔ D, ?_⟩
  filter_upwards [hc, hd, h.eventually_ne hs hs', h.eventually_ne ht ht'] with i hi hj is it
  exact abs_le.mpr ⟨neg_le.mp (by rw [neg_sub]; exact le_max_of_le_right (hj it)),
    le_max_of_le_left (hi is)⟩

end IsCenter

namespace HeightMetric

lemma upper (m : HeightMetric L) (h : IsCenter u x v c)
    {s : X.Raw} (hs : L.RegAt c s) :
    ∃ C : PlaceBound, ∀ᶠ i in u, (x i).eval s ≠ 0 →
      Real.log ((v i).abv ((x i).eval s)) - m.price (x i) (v i) ≤ C (v i).base := by
  obtain ⟨t, ht⟩ := L.exists_frame' c
  have ht' := Pi.isUnit_iff.mp t.isUnit c
  obtain ⟨C, hc⟩ := h.section_upper hs ht ht'
  obtain ⟨D, hd⟩ := (m.near h ht ht').symm
  refine ⟨C+D, ?_⟩
  filter_upwards [hc, hd] with i hi hj hx
  simpa only [Finsupp.add_apply, sub_add_sub_cancel] using
    add_le_add (hi hx) (abs_le.mp hj).2

end HeightMetric

end Local

namespace HeightMetric

/-- To construct a metric it suffices to check closeness to a single local
frame at each center. -/
def ofFrame (p : ∀ {F : Type} [Field F] [NumberField F], X.pt F → Place F → ℝ)
    (h : ∀ {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
      [∀ i, NumberField (F i)] {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)}
      {c : X}, IsCenter u x v c →
        ∃ s : X.Raw, L.RegAt c s ∧ IsUnit (s c) ∧
          AdNear u v (fun i => p (x i) (v i))
            (fun i => Real.log ((v i).abv ((x i).eval s)))) :
    HeightMetric L where
  price := p
  frame hc _ ht ht' := by
    obtain ⟨s, hs, hs', he⟩ := h hc
    exact he.trans (hc.change_frame hs hs' ht ht')

def pull (m : HeightMetric L) (f : Y ⟶ X) : HeightMetric (f.lineMap L) :=
  ofFrame (fun y v => m.price (f.pt y) v) (by
    intro ι u F _ _ y v c h
    obtain ⟨s, hs⟩ := L.exists_frame' (f c)
    refine ⟨_, hs.pull f c, Pi.isUnit_iff.mp (s.isUnit.map f.rawMap) c, ?_⟩
    simpa only [Scheme.pt.eval_pt] using
      m.near (h.map f) hs (Pi.isUnit_iff.mp s.isUnit _))

def mul (l : HeightMetric L) (m : HeightMetric M) : HeightMetric (L * M) :=
  ofFrame (fun x v => l.price x v + m.price x v) (by
    intro ι u F _ _ x v c h
    obtain ⟨s, hs⟩ := L.exists_frame' c
    obtain ⟨t, ht⟩ := M.exists_frame' c
    have hs' := Pi.isUnit_iff.mp s.isUnit c
    have ht' := Pi.isUnit_iff.mp t.isUnit c
    refine ⟨_, hs.mul ht, hs'.mul ht', ((l.near h hs hs').add (m.near h ht ht')).trans ?_⟩
    refine AdNear.of_eventuallyEq (Eventually.of_forall fun i => ?_)
    have ne (r : X.Rawˣ) : (v i).abv ((x i).eval r) ≠ 0 :=
      ((r.isUnit.map (x i).eval).map (v i).abv).ne_zero
    dsimp only
    rw [map_mul, map_mul, Real.log_mul (ne s) (ne t)])

def inv (m : HeightMetric L) : HeightMetric L⁻¹ :=
  ofFrame (fun x v => -m.price x v) (by
    intro ι u F _ _ x v c h
    obtain ⟨s, hs⟩ := L.exists_frame' c
    refine ⟨_, hs.inv, Pi.isUnit_iff.mp (s⁻¹).isUnit c,
      (m.near h hs (Pi.isUnit_iff.mp s.isUnit c)).neg.trans ?_⟩
    refine AdNear.of_eventuallyEq (Eventually.of_forall fun i => ?_)
    have e : (x i).eval ↑(s⁻¹) = ((x i).eval s)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    dsimp only
    rw [e, map_inv₀, Real.log_inv])

variable {F : Type} [Field F] [NumberField F]

lemma center_const (x : X.pt F) (u : Ultrafilter (Place F))
    (hu : (u : Filter (Place F)) ≤ cofinite) :
    IsCenter u (fun _ => x) (fun v => v) x.support where
  support := tendsto_const_nhds
  upper {s} _ := ⟨0, ((Place.eventually_le_one (x.eval s)).filter_mono hu).mono
    fun _ hi => by simpa using hi⟩
  unit_iff {s} _ := by
    rw [← isUnit_map_iff x.evalOs, ← Scheme.pt.eval_def, isUnit_iff_ne_zero]
    constructor
    · intro h
      exact ⟨0, ((Place.eventually_one h).filter_mono hu).mono fun _ hi => by simp [hi]⟩
    · rintro ⟨C, hc⟩
      obtain ⟨v, hv⟩ := hc.exists
      exact v.abv.pos_iff.mp ((Real.exp_pos _).trans_le hv)

lemma finite_price (m : HeightMetric L) (x : X.pt F) :
    Function.HasFiniteSupport (m.price x) := by
  change ∀ᶠ v in cofinite, m.price x v = 0
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  change ∀ᶠ v in u, m.price x v = 0
  obtain ⟨s, hs⟩ := L.exists_frame' x.support
  obtain ⟨C, hC⟩ := m.frame (center_const x u hu) hs (Pi.isUnit_iff.mp s.isUnit _)
  have ev : ∀ᶠ v : Place F in u, C v.base = 0 :=
    hu (Place.hasFiniteSupport_base C.hasFiniteSupport)
  filter_upwards [hC, ev, (Place.eventually_log (x.eval s)).filter_mono hu] with v hv h1 h2
  simpa [h1, h2] using hv

lemma finite_weighted (m : HeightMetric L) (x : X.pt F) :
    Function.HasFiniteSupport fun v : Place F => v.weight * m.price x v :=
  (m.finite_price x).mul_right Place.weight

lemma height_mul (l : HeightMetric L) (m : HeightMetric M) (x : X.pt F) :
    (l.mul m).height x = l.height x + m.height x := by
  simpa only [← mul_add] using!
    finsum_add_distrib (l.finite_weighted x) (m.finite_weighted x)

lemma height_inv (m : HeightMetric L) (x : X.pt F) :
    m.inv.height x = -m.height x := by
  simp only [height, inv, ofFrame, mul_neg, finsum_neg_distrib]

end HeightMetric

namespace IsWeil

variable {h k : X → ℝ}

lemma pull (hh : IsWeil L h) (f : Y ⟶ X) :
    IsWeil (f.lineMap L) (fun y => h (f y)) :=
  let ⟨m, C, hm⟩ := hh
  ⟨m.pull f, C, fun y => hm (f.pt y)⟩

lemma mul (hh : IsWeil L h) (hk : IsWeil M k) :
    IsWeil (L * M) (fun x => h x + k x) := by
  obtain ⟨l, C, hl⟩ := hh
  obtain ⟨m, D, hm⟩ := hk
  refine ⟨l.mul m, C+D, fun x => ?_⟩
  rw [HeightMetric.height_mul, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (hl x) (hm x))

lemma inv (hh : IsWeil L h) : IsWeil L⁻¹ (fun x => -h x) := by
  obtain ⟨m, C, hm⟩ := hh
  refine ⟨m.inv, C, fun x => ?_⟩
  rw [HeightMetric.height_inv, neg_sub_neg, abs_sub_comm]
  exact hm x

lemma div (hh : IsWeil L h) (hk : IsWeil M k) :
    IsWeil (L / M) (fun x => h x - k x) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hh.mul hk.inv

lemma congr_bound (hh : IsWeil L h) (C : ℝ)
    (he : ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      |k x.support - h x.support| ≤ C) : IsWeil L k :=
  let ⟨m, D, hd⟩ := hh
  ⟨m, C+D, fun x => (abs_sub_le ..).trans (add_le_add (he x) (hd x))⟩

end IsWeil

variable (S : CenterSpec) {K : Type} [Field K] [NumberField K]

include S in
lemma HeightMetric.uniform_upper (m : HeightMetric L) (π : X ⟶ Sp K) [IsProper π]
    {s : X.Raw} (hs : L.Reg s) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (v : Place F),
      x.eval s ≠ 0 → Real.log (v.abv (x.eval s)) - m.price x v ≤ C v.base :=
  S.uniform π (fun x v C => x.eval s ≠ 0 →
    Real.log (v.abv (x.eval s)) - m.price x v ≤ C)
    (fun _ _ _ _ le h hn => (h hn).trans le)
    (fun h => m.upper h (hs _))

lemma PlaceBound.weighted_sub_le (C : PlaceBound) {f g : Place K → ℝ}
    (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g)
    (h : ∀ v, f v - g v ≤ C v.base) :
    (∑ᶠ v : Place K, v.weight * f v) - (∑ᶠ v : Place K, v.weight * g v) ≤
      ∑ᶠ b, C b := by
  have hf' : Function.HasFiniteSupport (fun v : Place K => v.weight * f v) :=
    hf.mul_right Place.weight
  have hg' : Function.HasFiniteSupport (fun v : Place K => v.weight * g v) :=
    hg.mul_right Place.weight
  rw [← finsum_sub_distrib hf' hg', ← Place.weighted_base K C.hasFiniteSupport]
  refine finsum_le_finsum' (hf'.sub hg')
    ((Place.hasFiniteSupport_base C.hasFiniteSupport).mul_right Place.weight) (fun v => ?_)
  simpa only [Pi.sub_apply, Pi.mul_apply, ← mul_sub] using
    mul_le_mul_of_nonneg_left (h v) v.weight_pos.le

namespace IsWeil

include S

lemma lower {h : X → ℝ} (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {s : X.Raw} (hs : L.Reg s) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      IsUnit (s x.support) → C ≤ h x.support := by
  obtain ⟨m, C, hm⟩ := hh
  obtain ⟨D, hD⟩ := m.uniform_upper S π hs
  refine ⟨-C - ∑ᶠ b, D b, fun x hx => ?_⟩
  have hn : x.eval s ≠ 0 := (hx.map x.evalOs).ne_zero
  have e := D.weighted_sub_le (Place.hasFiniteSupport_log (x.eval s)) (m.finite_price x)
    (fun v => hD x v hn)
  rw [Place.product_formula, ← HeightMetric.height] at e
  linarith only [e, (abs_le.mp (hm x)).1]

lemma unique {h k : X → ℝ} (hh : IsWeil L h) (hk : IsWeil L k) (π : X ⟶ Sp K) [IsProper π] :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      |h x.support - k x.support| ≤ C := by
  have d := hh.div hk
  have e := hk.div hh
  rw [div_self'] at d e
  obtain ⟨C, hC⟩ := d.lower S π (LineBundle.reg_one _)
  obtain ⟨D, hD⟩ := e.lower S π (LineBundle.reg_one _)
  refine ⟨max (-C) (-D), fun x => abs_le.mpr ⟨?_, ?_⟩⟩
  · exact (neg_le.mp (le_max_left ..)).trans (hC x isUnit_one)
  · refine le_max_of_le_right (le_neg.mp ?_)
    simpa only [neg_sub] using hD x isUnit_one

end IsWeil

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Counting_Truncation
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The counting function

Relate contact on models with membership of a center at moving
places. This yields the comparison results, including invariance
up to O(1) under change of model (and of S).
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry
open CategoryTheory AlgebraicGeometry NumberField TopologicalSpace Filter Topology
open OAI.NumberTheory.Transcendence Arith
open scoped Classical

namespace ReductionModel

section Local
variable {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}

def Reduces (x : X.pt F) (v : Place F) (d : X) : Prop :=
  ∃ (w : FinPlace F), v = .fin w ∧
    ∃ y : X.pt (finRing w), y.map (finRing w).subtype = x ∧ y.support = d

lemma Reduces.specializes {x : X.pt F} {v : Place F} {d : X} (h : Reduces x v d) :
    x.support ⤳ d := by
  obtain ⟨_, _, _, rfl, rfl⟩ := h
  exact Scheme.pt.specializes_support_map ..

lemma Reduces.eval {x : X.pt F} {v : Place F} {d : X} (h : Reduces x v d)
    {s : X.Raw} (hs : X.RegAt d s) :
    v.abv (x.eval s) ≤ 1 ∧ (IsUnit (s d) ↔ 1 ≤ v.abv (x.eval s)) := by
  obtain ⟨w, rfl, y, rfl, rfl⟩ := h
  rw [Scheme.pt.eval_map_of_reg _ _ _ hs]
  refine ⟨(mem_finRing ..).mp (y.eval s).property, ?_⟩
  exact (isUnit_map_iff y.evalOs _).symm.trans (val_unit w (y.eval s))

end Local

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] {π : X ⟶ Sp K}
variable {I : Type} {u : Ultrafilter I}

lemma patch [NoetherianSpace X] {d : I → X} {c : X}
    (lim : Spectral.IsLimit (u.map d) c) {s : Set X} (hs : IsOpen s) :
    ∀ᶠ i in u, c ∈ s ↔ d i ∈ s := by
  have e : c ∈ s ↔ ∀ᶠ i in u, d i ∈ s :=
    lim hs (NoetherianSpace.isCompact _)
  by_cases h : c ∈ s
  · exact (e.mp h).mono fun _ hi => iff_of_true h hi
  · have := mt e.mpr h
    exact (Ultrafilter.eventually_not.mpr this).mono fun _ hi => iff_of_false h hi

section Moving
variable {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

/-- At moving places a constructible limit of reductions gives a center. -/
lemma center_limit [NoetherianSpace X] {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)}
    (mv : Tendsto (fun i => (v i).base) u cofinite)
    {d : I → X} (h : ∀ᶠ i in u, Reduces (x i) (v i) (d i))
    {c : X} (lim : Spectral.IsLimit (u.map d) c) :
    IsCenter u x v c := by
  have lim' : Tendsto d u (𝓝 c) := lim.le_nhds
  constructor
  · rw [tendsto_nhds]
    intro s hs hc
    filter_upwards [h, lim'.eventually (hs.mem_nhds hc)] with i hi he
    exact hi.specializes.mem_open hs he
  · intro s hs
    refine ⟨0, ?_⟩
    filter_upwards [h, lim'.eventually hs.eventually] with i hi he
    rw [Finsupp.coe_zero, Pi.zero_apply, Real.exp_zero]
    exact (hi.eval he).1
  · intro s hs
    have ev : ∀ᶠ i in u, IsUnit (s c) ↔ 1 ≤ (v i).abv ((x i).eval s) := by
      filter_upwards [h, lim'.eventually hs.eventually, patch lim (X.unitOpen s).isOpen]
        with i hi he hp
      rw [← (hi.eval he).2, ← hs.mem_unitOpen, ← he.mem_unitOpen]
      exact hp
    constructor
    · intro hu
      exact ⟨0, ev.mono fun _ he => by simpa using he.mp hu⟩
    · rintro ⟨C, hC⟩
      have : ∀ᶠ b in cofinite, C b = 0 := C.hasFiniteSupport
      obtain ⟨i, he, hi, hz⟩ := (ev.and (hC.and (mv.eventually this))).exists
      rw [hz, neg_zero, Real.exp_zero] at hi
      exact he.mpr hi

lemma eventually_good (M : ReductionModel π) (x : ∀ i, X.pt (F i))
    {v : ∀ i, Place (F i)} (mv : Tendsto (fun i => (v i).base) u cofinite) :
    ∀ᶠ i in u, ∃ w, v i = .fin w ∧ w.comap (π.pt (x i)).toRingHom ∉ M.S := by
  let f := fun w : FinPlace K => some w.resPrime
  have h := (M.S.finite_toSet.image f).insert none
  filter_upwards [mv.eventually h.eventually_cofinite_notMem] with i hi
  cases e : v i with
  | inf _ =>
    exact False.elim (hi (by rw [e, Place.base_inf]; exact Set.mem_insert _ _))
  | fin w =>
    refine ⟨w, rfl, fun hw => hi (Set.mem_insert_of_mem _ ⟨_, hw, ?_⟩)⟩
    simp [e, f]

lemma noetherian (M : ReductionModel π) : AlgebraicGeometry.IsNoetherian M.Y := by
  have := countingBase_finiteType M.S
  have := Algebra.FiniteType.isNoetherianRing ℤ (countingBase M.S)
  exact isNoetherian_of_finiteType M.model

/-- Test model contact via a center by identifying the limit of reductions. -/
lemma center (cs : CenterSpec) (M : ReductionModel π) {D : Set X} (hD : IsClosed D)
    {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)} {c : X} (hc : IsCenter u x v c)
    (mv : Tendsto (fun i => (v i).base) u cofinite) :
    ∀ᶠ i in u, ∀ w, v i = .fin w → (M.contact D (x i) w ↔ c ∈ D) := by
  have := M.noetherian
  have := sep_of_sep M.model
  have good := M.eventually_good x mv
  have ev : ∀ᶠ i in u, ∃ d, Reduces (M.j.pt (x i)) (v i) d := by
    refine good.mono ?_
    rintro i ⟨w, e, hw⟩
    obtain ⟨y, hy, -⟩ := M.extension (x i) hw
    exact ⟨_, w, e, y, hy, rfl⟩
  obtain ⟨d, hd⟩ := ev.choice
  have : SpectralSpace M.Y := ⟨⟩
  have lim := Spectral.isLimit_lim (u.map d)
  rw [cs.unique (center_limit mv hd lim) (hc.map M.j)] at lim
  have test := patch lim (s := (M.boundary D)ᶜ) isClosed_closure.isOpen_compl
  filter_upwards [good, hd, test] with i hi h t w e
  obtain ⟨w', e', hw⟩ := hi
  cases Place.fin.inj (e.symm.trans e')
  obtain ⟨w', e', y, hy, hy'⟩ := h
  cases Place.fin.inj (e.symm.trans e')
  rw [M.contact_iff D _ hw y hy, hy', ← not_iff_not.mp t]
  exact Set.ext_iff.mp (M.preimage_boundary D hD) c

end Moving

variable {F : Type} [Field F] [NumberField F]

lemma center_constant (cs : CenterSpec) (u : Ultrafilter I) (x : X.pt F) (v : I → Place F) :
    IsCenter u (fun _ => x) v x.support := by
  obtain ⟨c, hc⟩ := cs.exists_center (𝟙 (Sp F)) u (fun _ => ⟨𝟙 _⟩) v
  have := hc.map x.hom
  have eq : x.hom.pt ⟨𝟙 _⟩ = x := Scheme.pt.ext (Category.id_comp _)
  rwa [eq, show c = IsLocalRing.closedPoint F from Subsingleton.elim _ _] at this

lemma tendsto_base : Tendsto (Place.base (K := F)) cofinite cofinite :=
  .cofinite_of_finite_preimage_singleton (Place.finite_base F)

lemma finite_contact (cs : CenterSpec) (M : ReductionModel π) {D : Set X} (hD : IsClosed D)
    (x : X.pt F) (hx : x.support ∉ D) : {w | M.contact D x w}.Finite := by
  suffices {w | M.contact D x w}ᶜ ∈ cofinite by simpa [mem_cofinite]
  rw [mem_iff_ultrafilter]
  intro u hu
  have inj : Function.Injective (Place.fin (K := F)) := fun _ _ => Place.fin.inj
  have mv : Tendsto (fun w => (Place.fin w).base) u cofinite :=
    tendsto_base.comp (inj.tendsto_cofinite.mono_left hu)
  exact (M.center cs hD (center_constant cs u x _) mv).mono fun w hw h => hx ((hw w rfl).mp h)

lemma finite_local (cs : CenterSpec) (M : ReductionModel π) {D : Set X} (hD : IsClosed D)
    (x : X.pt F) (hx : x.support ∉ D) :
    Function.HasFiniteSupport (M.localCount D x) := by
  refine ((M.finite_contact cs hD x hx).image Place.fin).subset ?_
  intro v hv
  cases v with
  | inf _ => exact (hv rfl).elim
  | fin w => exact ⟨w, of_not_not fun hn => hv (ite_eq_right hn), rfl⟩

variable {Y : Scheme.{0}} {q : Y ⟶ Sp K}

def cap : Option Nat.Primes → ℝ
 | none => 0
 | some p => Real.log p.val

lemma le_cap (M : ReductionModel π) (D : Set X) (x : X.pt F) (v : Place F) :
    M.localCount D x v ≤ cap v.base := by
  cases v with
  | inf _ => exact le_rfl
  | fin w =>
    have e := le_self_pow₀ w.one_lt_step.le w.e_pos.ne'
    rw [w.step_pow_e] at e
    simp only [localCount, Place.base_fin, cap]
    split
    · exact Real.log_le_log w.step_pos e
    · exact Real.log_nonneg (w.one_lt_step.le.trans e)

lemma count_sub_le {M : ReductionModel π} {N : ReductionModel q}
    {D : Set X} {E : Set Y} {x : X.pt F} {y : Y.pt F}
    (hx : Function.HasFiniteSupport (M.localCount D x))
    (hy : Function.HasFiniteSupport (N.localCount E y))
    {s : Set (Option Nat.Primes)} (hs : s.Finite)
    (h : ∀ v : Place F, v.base ∉ s → M.localCount D x v = N.localCount E y v) :
    M.count D x - N.count E y ≤ ∑ᶠ b, s.indicator cap b := by
  have hs' : (Function.support (s.indicator cap)).Finite :=
    hs.subset fun _ hb => of_not_not fun h => hb (Set.indicator_of_notMem h _)
  rw [count_eq_mean, count_eq_mean]
  refine PlaceBound.weighted_sub_le (Finsupp.ofSupportFinite _ hs') hx hy fun v => ?_
  rw [Finsupp.ofSupportFinite_coe]
  by_cases hv : v.base ∈ s
  · rw [Set.indicator_of_mem hv]
    exact (sub_le_self _ (N.localCount_nonneg E y v)).trans (M.le_cap ..)
  · rw [Set.indicator_of_notMem hv, h v hv, sub_self]

/-- For the given models, D, and morphism, only finitely many rational places
admit any failure of comparison
(or we get disagreement at moving places, impossible by center comparison). -/
lemma finite_bad (cs : CenterSpec) (M : ReductionModel π) (N : ReductionModel q)
    (f : Y ⟶ X) {D : Set X} (hD : IsClosed D) :
    {b | ∃ (F : Type) (_ : Field F) (_ : NumberField F) (y : Y.pt F) (v : Place F),
      v.base = b ∧ M.localCount D (f.pt y) v ≠ N.localCount (f ⁻¹' D) y v}.Finite := by
  generalize hs : Set.ofPred _ = s
  by_contra hi
  have : Infinite s := Set.infinite_coe_iff.mpr hi
  choose F ff nf y v hv bad using (fun b : s => (Set.ext_iff.mp hs b).mpr b.property)
  let u := Ultrafilter.of (cofinite (α := s))
  have mv : Tendsto (fun b => (v b).base) u cofinite := by
    simp_rw [hv]
    exact Subtype.val_injective.tendsto_cofinite.mono_left (Ultrafilter.of_le _)
  have : IsProper q :=
    MorphismProperty.of_isPullback (P := @IsProper) N.pb N.proper
  obtain ⟨c, hc⟩ := cs.exists_center q u y v
  obtain ⟨b, hb, hb'⟩ := ((M.center cs hD (hc.map f) mv).and
    (N.center cs (hD.preimage f.continuous) hc mv)).exists
  apply bad b
  cases e : v b with
  | inf _ => rfl
  | fin w =>
    simp only [localCount, hb w e, hb' w e, Set.mem_preimage]

lemma pull (cs : CenterSpec) (M : ReductionModel π) (N : ReductionModel q)
    (f : Y ⟶ X) {D : Set X} (hD : IsClosed D) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (y : Y.pt F),
      f y.support ∉ D → |N.count (f ⁻¹' D) y - M.count D (f.pt y)| ≤ C := by
  have hs := finite_bad cs M N f hD
  set s := Set.ofPred _
  refine ⟨∑ᶠ b, s.indicator cap b, ?_⟩
  intro F _ _ y hy
  have h (v : Place F) (hv : v.base ∉ s) :
      M.localCount D (f.pt y) v = N.localCount (f ⁻¹' D) y v :=
    of_not_not fun ne => hv ⟨F, inferInstance, inferInstance, y, v, rfl, ne⟩
  have hy' := N.finite_local cs (hD.preimage f.continuous) y hy
  have hx' := M.finite_local cs hD (f.pt y) hy
  exact abs_sub_le_iff.mpr
    ⟨count_sub_le hy' hx' hs (fun v hv => (h v hv).symm), count_sub_le hx' hy' hs h⟩

end ReductionModel

theorem countSpec_of_centers (cs : CenterSpec) : CountSpec where
  model π _ _ S := by
    obtain ⟨M, h, -⟩ := countCertificate.strict_model π S
    exact ⟨M, h⟩
  finite_contact := fun M _ hD => M.finite_contact cs hD
  finite_local := fun M _ hD => M.finite_local cs hD
  center := fun M _ hD => M.center cs hD
  pull := ReductionModel.pull cs

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_Archimedean
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Continuous archimedean metrics: existence and estimates at centers. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith NumberField

section

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] {L : X.Line}

namespace HermitianMetric

lemma compact (π : X ⟶ Sp K) [IsProper π] : CompactSpace (X.pt ℂ) := by
  have : Finite ((Sp K).pt ℂ) :=
    Finite.of_surjective Sp.pt (fun x => ⟨_, Sp.pt_toRingHom x⟩)
  exact ⟨π.isProperMap_pt.isCompact_preimage isCompact_univ⟩

def Good (L : X.Line) (w : X.pt ℂ → ℝ) :=
  ∀ {y : X.pt ℂ} {s : X.Raw}, L.RegAt y.support s →
    ContinuousAt (fun z : X.pt ℂ => w z * ‖z.eval s‖) y

lemma local_metric [CompactSpace (X.pt ℂ)] [T2Space (X.pt ℂ)]
    (L : X.Line) (x : X.pt ℂ) :
    ∃ w : X.pt ℂ → ℝ, Good L w ∧ (∀ y, 0 ≤ w y) ∧ ∀ᶠ y in 𝓝 x, 0 < w y := by
  obtain ⟨t, ht⟩ := (L⁻¹).exists_frame' x.support
  obtain ⟨U, hU, ht⟩ := ht.exists_regOn
  obtain ⟨b, hb, hx, hn⟩ := exists_tsupport_one_of_isOpen_isClosed
    (U.isOpen.preimage Scheme.pt.continuous_support) isClosed_closure.isCompact
    (show IsClosed {x} from isClosed_singleton) (Set.singleton_subset_iff.mpr hU)
  refine ⟨fun y => b y * ‖y.eval t‖, ?_, fun y => mul_nonneg (hn y).1 (norm_nonneg _), ?_⟩
  · intro y s hs
    by_cases hy : y ∈ tsupport b
    · have hr := (ht (hb hy)).mul hs
      rw [inv_mul_cancel] at hr
      simp only [mul_assoc, ← norm_mul, ← map_mul]
      exact b.continuous.continuousAt.mul (Scheme.pt.continuousAt_eval hr.scheme).norm
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · have : 0 < b x := (show b x = 1 from hx rfl).symm ▸ zero_lt_one
    filter_upwards [b.continuous.continuousAt.eventually (lt_mem_nhds this)] with y hy
    exact mul_pos hy (norm_pos_iff.mpr (t.isUnit.map y.eval).ne_zero)

section

variable {F G : Type} [Field F] [Field G]

@[expose] def price (m : HermitianMetric L) (x : X.pt F) (w : InfinitePlace F) : ℝ :=
  -Real.log (m.scale (x.map w.embedding))

lemma price_mk (m : HermitianMetric L) (x : X.pt F) (e : F →+* ℂ) :
    m.price x (.mk e) = -Real.log (m.scale (x.map e)) := by
  unfold price
  rcases InfinitePlace.embedding_mk_eq e with h | h
  · rw [h]
  · rw [h, show ComplexEmbedding.conjugate e = (starRingEnd ℂ).comp e from rfl,
      ← Scheme.pt.map_map, m.conj]

lemma price_map (m : HermitianMetric L) (x : X.pt F) (f : F →+* G) (w : InfinitePlace G) :
    m.price (x.map f) w = m.price x (w.comap f) := by
  rw [← w.mk_embedding, InfinitePlace.comap_mk, price_mk, price_mk, Scheme.pt.map_map]

end

lemma frame (S : CenterSpec) (m : HermitianMetric L)
    (π : X ⟶ Sp K) [IsProper π]
    {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (x : ∀ i, X.pt (F i)) (w : ∀ i, InfinitePlace (F i))
    {c : X} (hc : IsCenter u x (fun i => .inf (w i)) c)
    {s : X.Raw} (hs : L.RegAt c s) (hn : IsUnit (s c)) :
    AdNear u (fun i => .inf (w i)) (fun i => m.price (x i) (w i))
      (fun i => Real.log ((Place.inf (w i)).abv ((x i).eval s))) := by
  have := compact π
  have := sep_of_sep π
  let y (i) := (x i).map (w i).embedding
  have eq (i) (t : X.Raw) :
      ‖(y i).eval t‖ = (Place.inf (w i)).abv ((x i).eval t) := by
    unfold y; rw [Scheme.pt.eval_map, InfinitePlace.norm_embedding_eq]
    rfl
  let z := (u.map y).lim
  have hz : Tendsto y u (𝓝 z) := (u.map y).le_nhds_lim
  have sp : c ⤳ z.support := by
    refine S.specializes hc ?_ ?_
    · simpa only [Function.comp_def, y, Scheme.pt.support_map] using
        (Scheme.pt.continuous_support.tendsto z).comp hz
    · intro t ht
      obtain ⟨B, hB⟩ :=
        ((Scheme.pt.continuousAt_eval ht).tendsto.comp hz).norm.isBoundedUnder_le
      refine ⟨Finsupp.single none (Real.log B), ?_⟩
      change ∀ᶠ i in u, ‖(y i).eval t‖ ≤ B at hB
      filter_upwards [hB] with i hi
      rw [← eq, Place.base_inf, Finsupp.single_eq_same]
      exact hi.trans (Real.le_exp_log B)
  obtain ⟨t, ht⟩ := L.exists_frame' z.support
  have ht' : L.RegAt c (t : X.Raw) := (ht.eventually.filter_mono sp).self_of_nhds
  refine AdNear.trans ?_ (hc.change_frame ht' (Pi.isUnit_iff.mp t.isUnit c) hs hn)
  have ne (a : X.pt ℂ) : ‖a.eval t‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (t.isUnit.map a.eval).ne_zero
  have cont := m.continuous ht (Pi.isUnit_iff.mp t.isUnit z.support)
  obtain ⟨B, hB⟩ :=
    ((cont.log (mul_ne_zero (m.pos z).ne' (ne z))).tendsto.comp hz).abs.isBoundedUnder_le
  change ∀ᶠ i in u, |Real.log (m.scale (y i) * ‖(y i).eval t‖)| ≤ B at hB
  refine ⟨Finsupp.single none B, ?_⟩
  filter_upwards [hB] with i hi
  rw [price, ← eq, sub_eq_add_neg, ← neg_add, abs_neg,
    ← Real.log_mul (m.pos _).ne' (ne _), Place.base_inf, Finsupp.single_eq_same]
  exact hi

end HermitianMetric

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_Center
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.pt_conj _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ExtensionDatum.mk_red
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Centers

Take an ultraproduct of number-field points, and the valuation ring
of elements bounded at the given sequence of places (in the adelic
sense: the bound must be 1 if the underlying rational place escapes).
Reducing a point across this valuation ring characterizes centers
and proves existence, uniqueness and a specialization criterion.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

section

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {ι : Type} (u : Ultrafilter ι) {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (v : ∀ i, Place (F i))

lemma exists_abv_placeBound (a : K) :
    ∃ C : PlaceBound, ∀ w : Place K, w.abv a ≤ Real.exp (C w.base) := by
  obtain ⟨C, hC⟩ := exists_placeBound (Place.hasFiniteSupport_log a)
  exact ⟨C, fun w => (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (hC w))⟩

variable {u v}

namespace IsUltrapoint

variable {x : ∀ i, X.pt (F i)} {a : X.pt (Ultrafield u F)}

lemma isCenter_of_extension (ha : IsUltrapoint u x a)
    {y : X.pt (centerRing u v)} (hy : y.map (centerRing u v).subtype = a) :
    IsCenter u x v y.support := by
  have sp : a.support ⤳ y.support := by
    rw [← hy]
    exact y.specializes_support_map _
  have eq {s : X.Raw} (hs : X.RegAt y.support s) :
      (y.eval s).val = Ultrafield.mk (fun i => (x i).eval s) := by
    have hs' : X.RegAt a.support s :=
      (hs.eventually.filter_mono sp).self_of_nhds
    rw [← ha.eval hs', ← hy, Scheme.pt.eval_map_of_reg _ _ _ hs]
    rfl
  refine ⟨ha.support.mono_right sp, fun hs => ?_, fun hs => ?_⟩
  · rw [← mk_mem_centerRing, ← eq hs]
    exact Subtype.property _
  · rw [← isUnit_centerRing (eq hs), Scheme.pt.eval_def, isUnit_map_iff]

lemma extension_aux (ha : IsUltrapoint u x a)
    {d : X} (hd : Tendsto (fun i => (x i).support) u (𝓝 d))
    (hb : ∀ {s : X.Raw} (_ : X.RegAt d s), ∃ C : PlaceBound,
      ∀ᶠ i in u, (v i).abv ((x i).eval s) ≤ Real.exp (C (v i).base)) :
    ∃ y : X.pt (centerRing u v), y.map (centerRing u v).subtype = a ∧
      y.support ⤳ d ∧ (IsCenter u x v d → y.support = d) := by
  have sp := ha.specializes hd
  let f := a.evalOs.comp (X.generizationOs sp)
  have fac : (X.ptOs d).map f = a := by
    rw [← Scheme.pt.map_map, Scheme.ptOs_map_generizationOs, Scheme.pt.ptOs_map_evalOs]
  have eq {s : X.Raw} (hs : X.RegAt d s) :
      f (s d) = Ultrafield.mk (fun i => (x i).eval s) := by
    have hs' : X.RegAt a.support s := (hs.eventually.filter_mono sp).self_of_nhds
    rw [← ha.eval hs', ← fac, Scheme.pt.eval_map_of_reg, Scheme.pt.eval_ptOs]
    rwa [Scheme.pt.support_ptOs]
  let g := f.codRestrict (centerRing u v) (by
    intro b
    obtain ⟨s, hs, rfl⟩ := X.exists_regAt b
    rw [eq hs, mk_mem_centerRing]
    exact hb hs)
  refine ⟨(X.ptOs d).map g, ?_, ?_, fun h => ?_⟩
  · rw [Scheme.pt.map_map]
    exact fac
  · simpa using (X.ptOs d).specializes_support_map g
  · have : IsLocalHom g := by
      constructor
      intro b hb
      obtain ⟨s, hs, rfl⟩ := X.exists_regAt b
      exact (h.unit_iff hs).mpr ((isUnit_centerRing (b := g _) (eq hs)).mp hb)
    rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]

lemma isCenter_iff (ha : IsUltrapoint u x a) (c : X) :
    IsCenter u x v c ↔
      ∃ y : X.pt (centerRing u v), y.map (centerRing u v).subtype = a ∧ y.support = c := by
  constructor
  · intro h
    obtain ⟨y, hy, _, e⟩ := ha.extension_aux h.support h.upper
    exact ⟨y, hy, e h⟩
  · rintro ⟨y, hy, rfl⟩
    exact ha.isCenter_of_extension hy

end IsUltrapoint

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_Formula
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Tower.instNumberFieldSubtypeComplexMemSubfieldToSubfieldRatField _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The model formula computes Weil heights

* Finite-place valuations in a line model, independent of frame;
  the corresponding prices commute with field extension and
  satisfy the local height estimate.
* Thus model and Hermitian data give a height metric. Rewrite to
  the classical formula, show descent to closed points, and the
  characterization up to bounded error.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Filter Topology
open OAI.NumberTheory.Transcendence.Arith

section

namespace OAI.NumberTheory.Vojta.Geometry.LineModel

variable {K : Type} [Field K] [NumberField K]
  {X : Scheme.{0}} {π : X ⟶ Sp K} {L : X.Line}
  (m : LineModel π L)
  {F : Type} [Field F] [NumberField F]

lemma exists_extension (x : X.pt F) (w : FinPlace F) :
    ∃! y : m.Y.pt (finRing w), y.map (finRing w).subtype = m.j.pt x :=
  extends_affine _ m.base _ fun a => by
    rw [mem_finRing, ← Scheme.pt.pt_comp, m.pb.w, Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt,
      RingHom.comp_apply, ← FinPlace.abv_comap]
    exact FinPlace.abv_le_one _ a

/-- The valuative extension to the model. -/
def extPt (x : X.pt F) (w : FinPlace F) : m.Y.pt (finRing w) :=
  (m.exists_extension x w).exists.choose

lemma extPt_map (x : X.pt F) (w : FinPlace F) :
    (m.extPt x w).map (finRing w).subtype = m.j.pt x :=
  (m.exists_extension x w).exists.choose_spec

lemma extPt_unique (x : X.pt F) (w : FinPlace F)
    {y : m.Y.pt (finRing w)} (hy : y.map (finRing w).subtype = m.j.pt x) :
    m.extPt x w = y :=
  (m.exists_extension x w).unique (m.extPt_map x w) hy

lemma specializes (x : X.pt F) (w : FinPlace F) :
    (m.j.pt x).support ⤳ (m.extPt x w).support := by
  rw [← m.extPt_map x w]
  exact Scheme.pt.specializes_support_map ..

lemma eval_extPt (x : X.pt F) (w : FinPlace F)
    {r : m.Y.Raw} (hr : m.Y.RegAt (m.extPt x w).support r) :
    (m.j.pt x).eval r = ↑((m.extPt x w).eval r) := by
  rw [← m.extPt_map x w, Scheme.pt.eval_map_of_reg _ _ _ hr]
  rfl

def frame (x : X.pt F) (w : FinPlace F) : m.Y.Rawˣ :=
  (m.line.exists_frame' (m.extPt x w).support).choose

lemma frame_reg (x : X.pt F) (w : FinPlace F) :
    m.line.RegAt (m.extPt x w).support (m.frame x w : m.Y.Raw) :=
  (m.line.exists_frame' (m.extPt x w).support).choose_spec

/-- The finite-place price of the basis vector. See `price_eq`. -/
def price (x : X.pt F) (w : FinPlace F) : ℝ :=
  Real.log (w.abv (x.eval m.iso * (m.j.pt x).eval (m.frame x w)))

lemma price_eq (x : X.pt F) (w : FinPlace F)
    {s : m.Y.Raw} (hs : m.line.RegAt (m.extPt x w).support s)
    (hs' : IsUnit (s (m.extPt x w).support)) :
    m.price x w = Real.log (w.abv (x.eval m.iso * (m.j.pt x).eval s)) := by
  let r : m.Y.Raw := ↑((m.frame x w)⁻¹) * s
  have hr : m.Y.RegAt (m.extPt x w).support r :=
    (m.frame_reg x w).frame_iff'.mp hs
  have hu : IsUnit (r (m.extPt x w).support) :=
    (Pi.isUnit_iff.mp ((m.frame x w)⁻¹).isUnit _).mul hs'
  have e : w.abv ((m.j.pt x).eval r) = 1 := by
    rw [m.eval_extPt x w hr]
    exact le_antisymm ((mem_finRing ..).mp (Subtype.property _))
      ((val_unit w _).mp (hu.map (m.extPt x w).evalOs))
  rw [show s = ↑(m.frame x w) * r from (Units.mul_inv_cancel_left ..).symm,
    map_mul (m.j.pt x).eval, ← mul_assoc, map_mul, e, mul_one]
  rfl

lemma frame_ne (x : X.pt F) (w : FinPlace F)
    {s : m.Y.Raw} (hs : m.line.RegAt (m.extPt x w).support s)
    (hs' : IsUnit (s (m.extPt x w).support)) :
    x.eval m.iso * (m.j.pt x).eval s ≠ 0 := by
  have hu := ((hs.eventually_isUnit hs').filter_mono (m.specializes x w)).self_of_nhds
  exact mul_ne_zero (m.iso.isUnit.map x.eval).ne_zero (hu.map (m.j.pt x).evalOs).ne_zero

lemma frame_price (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0) (n : ℤ)
    {s : m.Y.Raw} (hs : m.line.RegAt (m.extPt x w).support s)
    (hs' : IsUnit (s (m.extPt x w).support)) :
    w.valuation F (a / (x.eval m.iso * (m.j.pt x).eval s)) = WithZero.exp (-n) ↔
    n * Real.log w.step = m.price x w - Real.log (w.abv a) := by
  have hn := m.frame_ne x w hs hs'
  rw [← FinPlace.abv_eq_step_zpow_iff,
    ← Real.log_injOn_pos.eq_iff (w.abv.pos (div_ne_zero ha hn)) (zpow_pos w.step_pos _),
    map_div₀, Real.log_div (w.abv.pos ha).ne' (w.abv.pos hn).ne',
    ← m.price_eq x w hs hs', Real.log_zpow, Int.cast_neg, neg_mul,
    ← neg_inj, neg_sub, neg_neg, eq_comm]

lemma hasOrder_price (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0)
    {n : ℤ} (h : m.HasOrder x w a n) :
    n * Real.log w.step = m.price x w - Real.log (w.abv a) := by
  obtain ⟨y, hy, s, hs, hs', e⟩ := h
  rw [← m.extPt_unique x w hy] at hs hs'
  exact (m.frame_price x w ha n hs hs').mp e

lemma ord_spec (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0) :
    m.HasOrder x w a (m.ord x w a) := by
  apply Classical.epsilon_spec
  have hs := m.frame_reg x w
  have hs' := Pi.isUnit_iff.mp (m.frame x w).isUnit (m.extPt x w).support
  have hn := m.frame_ne x w hs hs'
  let b := a / (x.eval m.iso * (m.j.pt x).eval (m.frame x w))
  refine ⟨-WithZero.log (w.valuation F b), m.extPt x w, m.extPt_map x w, _, hs, hs', ?_⟩
  rw [neg_neg, ← FinPlace.abv_eq_step_zpow_iff]
  exact w.abv_eq_step (div_ne_zero ha hn)

lemma ord_price (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0) :
    m.ord x w a * Real.log w.step = m.price x w - Real.log (w.abv a) :=
  m.hasOrder_price x w ha (m.ord_spec x w ha)

lemma hasOrder_iff (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    m.HasOrder x w a n ↔ m.ord x w a = n := by
  refine ⟨fun h => ?_, fun e => e ▸ m.ord_spec x w ha⟩
  apply Int.cast_injective (α := ℝ)
  exact mul_right_cancel₀ (Real.log_pos w.one_lt_step).ne'
    ((m.ord_price x w ha).trans (m.hasOrder_price x w ha h).symm)

lemma price_map {G : Type} [Field G] [NumberField G]
    (x : X.pt F) (f : F →+* G) (w : FinPlace G) :
    m.price (x.map f) w = m.price x (w.comap f) := by
  let v := w.comap f
  let g := (f.comp (finRing v).subtype).codRestrict (finRing w) (by
    intro b
    rw [mem_finRing, RingHom.comp_apply, ← FinPlace.abv_comap]
    exact (mem_finRing ..).mp b.property)
  have e : m.extPt (x.map f) w = (m.extPt x v).map g := by
    refine m.extPt_unique _ _ ?_
    rw [Scheme.pt.map_map,
      show (finRing w).subtype.comp g = f.comp (finRing v).subtype from rfl,
      ← Scheme.pt.map_map, m.extPt_map, Scheme.pt.pt_map]
  have sp : (m.extPt (x.map f) w).support ⤳ (m.extPt x v).support := by
    rw [e]
    exact Scheme.pt.specializes_support_map ..
  have h := ((m.frame_reg x v).eventually.filter_mono sp).self_of_nhds
  rw [m.price_eq _ _ h (Pi.isUnit_iff.mp (m.frame x v).isUnit _),
    Scheme.pt.pt_map, Scheme.pt.eval_map, Scheme.pt.eval_map, ← map_mul, ← FinPlace.abv_comap]
  rfl

lemma near (S : CenterSpec)
    {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (x : ∀ i, X.pt (F i)) (w : ∀ i, FinPlace (F i))
    {c : X} (hc : IsCenter u x (fun i => .fin (w i)) c)
    {s : X.Raw} (hs : L.RegAt c s) (hn : IsUnit (s c)) :
    AdNear u (fun i => .fin (w i)) (fun i => m.price (x i) (w i))
      (fun i => Real.log ((Place.fin (w i)).abv ((x i).eval s))) := by
  have := QuasiCompact.compactSpace_of_compactSpace m.base
  have := sep_of_sep m.base
  let z (i) := (m.extPt (x i) (w i)).support
  let d := (u.map z).lim
  have hd : Tendsto z u (𝓝 d) := (u.map z).le_nhds_lim
  have sp : m.j c ⤳ d := by
    refine S.specializes (hc.map m.j) ?_ ?_
    · refine tendsto_nhds.mpr fun U hU hUd => ?_
      filter_upwards [hd (hU.mem_nhds hUd)] with i hi
      exact (m.specializes _ _).mem_open hU hi
    · intro r hr
      refine ⟨0, ?_⟩
      filter_upwards [hd.eventually hr.eventually] with i hi
      rw [m.eval_extPt _ _ hi, Place.abv_fin, Finsupp.zero_apply, Real.exp_zero, ← mem_finRing]
      exact Subtype.property _
  obtain ⟨t, ht⟩ := m.line.exists_frame' d
  have ht' := (ht.eventually.filter_mono sp).self_of_nhds
  have hr := (m.regular c).mul (ht'.pull m.j c)
  rw [div_mul_cancel] at hr
  have hu := Pi.isUnit_iff.mp (m.iso.isUnit.mul (t.isUnit.map m.j.rawMap)) c
  refine AdNear.trans (AdNear.of_eventuallyEq ?_) (hc.change_frame hr hu hs hn)
  filter_upwards [hd.eventually ht.eventually] with i hi
  rw [m.price_eq _ _ hi (Pi.isUnit_iff.mp t.isUnit _), Scheme.pt.eval_pt, ← map_mul]
  rfl


/-! ### Combined metric and formula -/

@[expose] def fullPrice (h : HermitianMetric L) (x : X.pt F) : Place F → ℝ
  | .fin w => m.price x w
  | .inf w => h.price x w

lemma split_place (p : Place F) :
    ∃ (q : FinPlace F) (r : InfinitePlace F), p = .fin q ∨ p = .inf r := by
  cases p with
  | fin q => exact ⟨q, Classical.ofNonempty, Or.inl rfl⟩
  | inf r =>
    obtain ⟨p, hp⟩ := Place.base_surjective (K := F) (some ⟨2, Nat.prime_two⟩)
    cases p with
    | fin q => exact ⟨q, r, Or.inr rfl⟩
    | inf => simp at hp

lemma center_congr {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] {x : ∀ i, X.pt (F i)}
    {v v' : ∀ i, Place (F i)} {c : X}
    (h : IsCenter u x v c) (e : ∀ᶠ i in u, v i = v' i) :
    IsCenter u x v' c where
  support := h.support
  upper hs := by
    obtain ⟨C, hc⟩ := h.upper hs
    refine ⟨C, ?_⟩
    filter_upwards [hc, e] with i hi he
    rwa [← he]
  unit_iff hs := by
    rw [h.unit_iff hs]
    refine exists_congr fun C => eventually_congr ?_
    filter_upwards [e] with i hi
    rw [hi]

variable [IsProper π] (S : CenterSpec) (h : HermitianMetric L)

/-- Metric from the pair of models. -/
@[expose] def metric (S : CenterSpec) (h : HermitianMetric L) : HeightMetric L where
  price := m.fullPrice h
  frame {ι u F} _ _ {x v c} hc {s} hs hn := by
    choose q r hor using fun i => split_place (v i)
    rcases Ultrafilter.eventually_or.mp
      (show ∀ᶠ i in u, v i = .fin (q i) ∨ v i = .inf (r i) from Eventually.of_forall hor)
      with e | e
    · obtain ⟨C, hC⟩ := m.near S x q (center_congr hc e) hs hn
      refine ⟨C, ?_⟩
      filter_upwards [hC, e] with i hi he
      rw [he]
      exact hi
    · obtain ⟨C, hC⟩ := h.frame S π x r (center_congr hc e) hs hn
      refine ⟨C, ?_⟩
      filter_upwards [hC, e] with i hi he
      rw [he]
      exact hi

lemma height_map {G : Type} [Field G] [NumberField G] (x : X.pt F) (f : F →+* G) :
    (m.metric S h).height (x.map f) = (m.metric S h).height x := by
  unfold HeightMetric.height
  rw [← Place.weighted_comap f ((m.metric S h).finite_price x)]
  refine finsum_congr fun v => congrArg (v.weight * ·) ?_
  cases v with
  | fin w => exact m.price_map x f w
  | inf w => exact h.price_map x f w

lemma formula_height (x : X.pt F) {a : F} (ha : a ≠ 0) :
    cvHeight m h x a = (m.metric S h).height x := by
  let p := (m.metric S h).price x
  let summ (v : Place F) := v.weight * p v - v.weight * Real.log (v.abv a)
  have hp : Function.HasFiniteSupport (fun v => v.weight * p v) :=
    (m.metric S h).finite_weighted x
  have hl : Function.HasFiniteSupport (fun v : Place F => v.weight * Real.log (v.abv a)) :=
    (Place.hasFiniteSupport_log a).mul_right _
  have sum : ∑ᶠ v, summ v = (m.metric S h).height x := by
    rw [finsum_sub_distrib hp hl, Place.product_formula, sub_zero]
    rfl
  have fin (w : FinPlace F) :
      summ (.fin w) = Real.log w.asIdeal.absNorm * m.ord x w a * (Module.finrank ℚ F : ℝ)⁻¹ := by
    rw [← w.step_pow_deg, Real.log_pow]
    unfold summ
    rw [Place.weight, Place.deg_fin, ← mul_sub, show p (.fin w) = m.price x w from rfl,
      Place.abv_fin, ← m.ord_price x w ha]
    ring
  have inf (w : InfinitePlace F) :
      summ (.inf w) = -(w.mult * Real.log (h.scale (x.map w.embedding) * ‖w.embedding a‖) *
        (Module.finrank ℚ F : ℝ)⁻¹) := by
    have ne : ‖w.embedding a‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero _).mpr ha)
    unfold summ
    rw [Real.log_mul (h.pos _).ne' ne, w.norm_embedding_eq,
      show w a = (Place.inf w).abv a from rfl, Place.weight, Place.deg_inf,
      show p (.inf w) = h.price x w from rfl, HermitianMetric.price]
    ring
  rw [← sum, Place.finsum_split (show Function.HasFiniteSupport summ from hp.sub hl)]
  simp only [fin, inf, ← finsum_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
  unfold cvHeight
  rw [div_eq_mul_inv, sub_mul, sub_eq_add_neg, add_comm]

include S in
lemma exactHeight :
    ∃ f : X → ℝ, IsWeil L f ∧ ∀ {F : Type} [Field F] [NumberField F]
      (x : X.pt F) (a : F), a ≠ 0 → cvHeight m h x a = f x.support := by
  classical
  let f (y : X) :=
    if hF : NumberField (X.residueField y) then
      (m.metric S h).height (X.ptRes y)
    else 0
  have hf {F : Type} [Field F] [NumberField F] (x : X.pt F) :
      f x.support = (m.metric S h).height x := by
    have : NumberField (X.residueField x.support) :=
      NumberField.of_ringEquiv _ _ x.evalRes.rangeRestrictFieldEquiv.symm
    unfold f
    rw [dite_eq_left this, ← m.height_map S h _ x.evalRes, x.ptRes_map_evalRes]
  refine ⟨f, ⟨m.metric S h, 0, fun x => by simp [hf]⟩, ?_⟩
  intro F _ _ x a ha
  rw [hf, m.formula_height S h x ha]

include S in
lemma isWeil_iff (f : X → ℝ) :
    IsWeil L f ↔ ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      |f x.support - cvHeight m h x 1| ≤ C := by
  obtain ⟨g, hg, e⟩ := m.exactHeight S h
  constructor
  · intro hf
    obtain ⟨C, hC⟩ := hf.unique S hg π
    exact ⟨C, fun x => by rw [e x 1 one_ne_zero]; exact hC x⟩
  · rintro ⟨C, hC⟩
    exact hg.congr_bound C (fun x => by rw [← e x 1 one_ne_zero]; exact hC x)

end OAI.NumberTheory.Vojta.Geometry.LineModel
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Boundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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
open OAI.NumberTheory.Transcendence LineBundle
open scoped nonZeroDivisors

variable {I J : X.IdealSheafData} {L M : X.Line} {s t : X.Raw}

namespace Cuts

lemma isCartier (hs : Cuts I L s) (hr : ∀ x, s x ∈ (X.Os x)⁰) : I.IsCartier :=
  isCartier_line hs.reg hr hs.stalk

end Cuts

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_Model
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proper models extending a line bundle

We do not assume projectivity. Pass to the total space of the line bundle:
the pullback is effective, by the tautological section. Pre-immerse this
space into a proper scheme over the integers (spreading + Nagata).
Blow up the ideal of the closure of the effective divisor. The space
still maps in, and now the line extends. Take closure of the zero section
to obtain the desired model.
-/

open CategoryTheory AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Vojta.Geometry
namespace LineModel

variable {X P : Scheme.{0}}

lemma coord_regular {ι : Type} [Finite ι] {L : ι → X.Line}
    (T : Tot L) (i : ι) (x : T.space) :
    T.coord i x ∈ (T.space.Os x)⁰ := by
  obtain ⟨U, hx, u, hu⟩ := Tot.exists_frames L (T.π x)
  obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback
    (T.isPullback_chart U.ι u hu) ⟨_, hx⟩ x rfl
  subst x
  apply mem_nonZeroDivisors_of_injective ((T.chart U.ι u hu).bijective_mapOs y).1
  rw [← Scheme.Hom.rawMap_apply, Tot.chart_coord, Pi.mul_apply]
  exact mul_mem ((AffineSpace.chart y).coord.mem_nonZeroDivisors i)
    (Pi.isUnit_iff.mp ((u i).isUnit.map _) y).mem_nonZeroDivisors

open Scheme.IdealSheafData

lemma extend_effective [IsLocallyNoetherian P] (f : X ⟶ P)
    [QuasiCompact f] [IsPreimmersion f] {L : X.Line}
    {s : X.Raw} (hs : L.Reg s) (hr : ∀ x, s x ∈ (X.Os x)⁰) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ P), IsProper p ∧ ∃ g, g ≫ p = f ∧
      ∃ (M : Y.Line) (u : X.Rawˣ), (L / g.lineMap M).Reg (u : X.Raw) := by
  obtain ⟨I, hI⟩ := exists_ideal_line hs
  have hc : Cuts I L s := ⟨hs, hI⟩
  have h := hc.isCartier hr
  obtain ⟨Y, p, hp⟩ := (I.map f).exists_isBlowup
  obtain ⟨g, hg⟩ := (hp.universal f (by rwa [comap_map])).exists
  have hc' := (cuts_cartier hp.isCartier).comap g
  rw [← comap_comp, hg, comap_map] at hc'
  obtain ⟨u, hu, -⟩ := hc'.exists_iso hc h
  exact ⟨Y, p, hp.proper (I.map f).fg, g, hg, _, u, hu⟩

lemma preimm {Y : Scheme.{0}} (f : X ⟶ P) (g : P ⟶ Y)
    [IsPreimmersion (f ≫ g)] : IsPreimmersion f where
  toSurjectiveOnStalks := SurjectiveOnStalks.of_comp f g
  isEmbedding := .of_comp f.continuous g.continuous (f ≫ g).isEmbedding

theorem exists_strict {K : Type} [Field K] [NumberField K]
    (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] (L : X.Line) :
    ∃ m : LineModel π L, IsIntegral m.Y ∧ Flat m.base := by
  obtain ⟨T⟩ := TotalSpace.assemblyStepTotExists (fun _ : Unit => L)
  have : IsSFT (T.π ≫ π) := {}
  obtain ⟨P, q, hq, f, hf, e⟩ := Model.preimmerse (T.π ≫ π)
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : QuasiCompact (f ≫ q) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp f q
  obtain ⟨Y, p, hp, g, hg, M, u, hu⟩ :=
    extend_effective f (T.reg ()) (coord_regular T ())
  have : IsPreimmersion (g ≫ p) := hg.symm ▸ hf
  have := preimm g p
  obtain ⟨z, hz, -⟩ := T.universal (𝟙 X) 0 (fun _ => LineBundle.reg_zero _)
  have : IsPreimmersion (z ≫ T.π) := by rw [hz]; infer_instance
  have := preimm z T.π
  obtain ⟨Z, hZ, r, hr, j, pb, k, hk⟩ := Model.takeClosure π (p ≫ q) (z ≫ g) (by
    rw [Category.assoc, ← Category.assoc g, hg, e, Category.assoc,
      ← Category.assoc, hz, Category.id_comp])
  refine ⟨⟨Z, r, hr, j, pb, k.lineMap M, Units.map z.rawMap.toMonoidHom u, ?_⟩,
    hZ, countCertificate.flat π r j pb⟩
  have h := hu.pull z
  rw [map_div, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hz,
    Scheme.Hom.id_lineMap, MonoidHom.id_apply, ← MonoidHom.comp_apply,
    ← Scheme.Hom.comp_lineMap, ← hk, Scheme.Hom.comp_lineMap] at h
  exact h

end LineModel
end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_HeightAndCounting
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Model heights and truncated counting -/

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.HermitianMetric
open NumberField

variable {X : Scheme.{0}} {L : X.Line}

/-- The archimedean norm used in the height formula depends only on the place w,
not on the choice of its embedding. -/
lemma arch_norm {F : Type} [Field F] (H : HermitianMetric L)
    (x : X.pt F) (w : InfinitePlace F) (σ : F →+* ℂ) (hσ : InfinitePlace.mk σ = w)
    (a : F) :
    H.scale (x.map w.embedding) * ‖w.embedding a‖ = H.scale (x.map σ) * ‖σ a‖ := by
  replace hσ := hσ.trans w.mk_embedding.symm
  rcases InfinitePlace.mk_eq_iff.mp hσ with h | h
  · rw [h]
  rw [← h]
  change H.scale (x.map ((starRingEnd ℂ).comp σ)) * ‖star (σ a)‖ = _
  rw [← Scheme.pt.map_map, H.conj, norm_star]

end OAI.NumberTheory.Vojta.Geometry.HermitianMetric
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_Volume
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence LineBundle
open Module

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
variable (π : X ⟶ Sp K) (L : X.Line)

@[expose] def sections :
    letI := π.spFn.toAlgebra; Submodule K X.Fn :=
  letI := π.spFn.toAlgebra
  { carrier := {a | ∃ s : X.Raw, L.Reg s ∧ X.atGen s = a}
    zero_mem' := ⟨_, reg_zero _, map_zero _⟩
    add_mem' := by
      rintro _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩
      exact ⟨_, hs.add ht, map_add ..⟩
    smul_mem' := by
      rintro c _ ⟨s, hs, rfl⟩
      refine ⟨_, fun x => (hs x).left_mul (X.regAt_𝒪.mpr (π.regAt_spCoord c x)), ?_⟩
      rw [Algebra.smul_def, map_mul]; rfl }

@[expose] def h0 : ℕ :=
  letI := π.spFn.toAlgebra; finrank K (sections π L)

end OAI.NumberTheory.Vojta.Geometry.Volume
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_PseudoeffectiveCone
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

/-- Numerical cone generated by effective Cartier divisors (line bundles
admitting a nonzero section). -/
def effCone (X : Scheme.{0}) : PointedCone ℝ (NOne X) :=
  Submodule.span _ (numClass '' Set.ofPred Eff)

/-- The closed cone generated by effective divisors. -/
def pseudoeffective (X : Scheme.{0}) : Set (NOne X) :=
  @closure _ (numericalTopology _) (effCone X)

def pseudoeffectiveThreshold (L H : X.Line) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ numClass L - t • numClass H ∈ pseudoeffective X}

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Slope_QuotientSeminorm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

instance instSystemSpot : Gauge.System (Spot K) K where
  abv := Spot.v
  IsArch _ := False
  nonarch s _ := s.hv
  mean _ := 0
  light _ := True

lemma isSeminorm (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) :
    Gauge.IsSeminorm (Spot.mk v hv) p where
  nonneg := p.nonneg
  smul := p.smul
  add_le _ _ := p.nonarch.add_le p.nonneg
  nonarch _ := p.nonarch

/-- Quotient seminorm along a surjective linear map. -/
def quotient (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
    (hf : Function.Surjective f) : UltrametricSeminorm v F where
  toFun := Gauge.quotient p f
  nonneg' := ((p.isSeminorm hv).quotient hf).nonneg
  smul' := ((p.isSeminorm hv).quotient hf).smul
  add_le' := ((p.isSeminorm hv).quotient hf).nonarch id

end UltrametricSeminorm

/-- Quotient metric induced along a surjective linear map. -/
def AdelicMetric.quotient {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V} (m : AdelicMetric G E)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) : AdelicMetric G F :=
  fun v => (m v).quotient (G.nonarch v) f hf

end OAI.NumberTheory.Vojta.Geometry
end
end
end


