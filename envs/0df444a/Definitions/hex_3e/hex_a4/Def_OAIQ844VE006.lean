-- Prove2me | Definitions.hex_3e.hex_a4.Def_OAIQ844VE006
-- name    : OAIQ844VE006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:46:09.276478+00:00
-- url     : https://prove2.me/theorems/3ea49596-c0a0-5d98-9d20-d88d55ef3e21
-- title:
--   Definitions bundle OAIQ844VE006 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 960 declarations of OpenAI's Lean: 319 definitions, 29 inductive types or structures, 23 instances, 587 theorems and 2 other declarations. The definitions and types are `OAI.NumberTheory.ABC.Polar.Action`, `OAI.NumberTheory.ABC.Polar.Action.pair`, `OAI.NumberTheory.ABC.Polar.Cube.Pure`, `OAI.NumberTheory.ABC.Polar.Cube.Q`, `OAI.NumberTheory.ABC.Polar.Cube.Solves`, `OAI.NumberTheory.ABC.Polar.Cube.closed`, `OAI.NumberTheory.ABC.Polar.Cube.divergence`, `OAI.NumberTheory.ABC.Polar.Cube.down`, `OAI.NumberTheory.ABC.Polar.Cube.extend`, `OAI.NumberTheory.ABC.Polar.Cube.lap`, `OAI.NumberTheory.ABC.Polar.Cube.lower`, `OAI.NumberTheory.ABC.Polar.Cube.raise`, `OAI.NumberTheory.ABC.Polar.Cube.up`, `OAI.NumberTheory.ABC.Polar.Cube.val`, `OAI.NumberTheory.ABC.Polar.Digit.hi`, `OAI.NumberTheory.ABC.Polar.Digit.lo`, `OAI.NumberTheory.ABC.Polar.Digit.splice`, `OAI.NumberTheory.ABC.Polar.GradedPair`, `OAI.NumberTheory.ABC.Polar.LineRetraction`, `OAI.NumberTheory.ABC.Polar.LineRetractionStatement`, `OAI.NumberTheory.ABC.Polar.Moments`, `OAI.NumberTheory.ABC.Polar.OpExtension.extend`, `OAI.NumberTheory.ABC.Polar.OpExtension.separate`, `OAI.NumberTheory.ABC.Polar.PerfectOn`, `OAI.NumberTheory.ABC.Polar.PerfectOn.response`, `OAI.NumberTheory.ABC.Polar.Retraction`, `OAI.NumberTheory.ABC.Polar.SignsStatement`, `OAI.NumberTheory.ABC.Polar.SlotOp`, `OAI.NumberTheory.ABC.Polar.Split.error`, `OAI.NumberTheory.ABC.Polar.Split.π`, `OAI.NumberTheory.ABC.Polar.Split.ψ`, `OAI.NumberTheory.ABC.Polar.TriRetraction`, `OAI.NumberTheory.ABC.Polar.TriRetractionStatement`, `OAI.NumberTheory.ABC.Polar.Triangular.PartialRetraction`, `OAI.NumberTheory.ABC.Polar.Triangular.linear`, `OAI.NumberTheory.ABC.Polar.Triangular.slot`, `OAI.NumberTheory.ABC.Polar.Triangular.system`, `OAI.NumberTheory.ABC.Polar.annihilator`, `OAI.NumberTheory.ABC.Polar.encode`, `OAI.NumberTheory.ABC.Polar.genCap` and 308 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Homogeneous`, `ABC_Polar_DualAction`, `ABC_Polar_DualPairing`, `ABC_Polar_DualPull`, `ABC_Polar_DualWittAction`, `ABC_Polar_Linear`, `ABC_Polar_LinearCube`, `ABC_Polar_LinearFold`, `ABC_Polar_LinearLaplacian`, `ABC_Polar_LinearPotential`, `ABC_Polar_LinearRecurrence`, `ABC_Polar_LinearReduction`, `ABC_Polar_LinearSquare`, `ABC_Polar_LinearStatement`, `ABC_Polar_Moments`, `ABC_Polar_Repeat`, `ABC_Polar_Retraction`, `ABC_Polar_RetractionAPI`, `ABC_Polar_RetractionDigit`, `ABC_Polar_RetractionDilate`, `ABC_Polar_RetractionExtend`, `ABC_Polar_RetractionSlot`, `ABC_Polar_RetractionTriangular`, `ABC_Polar_Signs`, `ABC_Rational_ProbesDigits`, `ABC_Rational_ProbesDimensions`, `ABC_Split_Displacement`, `ABC_Transport_BoxArithmetic`, `ABC_Transport_BoxMain`, `ABC_Transport_BoxWord`, `ABC_Transport_Core`, `ABC_Transport_ExpansionPath`, `ABC_Transport_ExpansionSchedule`, `ABC_Transport_ExpansionScheduleProof`, `ABC_Transport_HermiteHeight`, `ABC_Transport_HermiteLeakage`, `ABC_Transport_HermiteMain`, `ABC_Transport_HermiteMatrix`, `ABC_Transport_Match`, `ABC_Transport_Shuttle`, `ABC_Witt_Determinant`, `ABC_Witt_Weight`, `ABC_Witt_WeightsCoeffL`, `ABC_Witt_WeightsSupport`, `ABC_Zero_Difference`, `ABC_Zero_Eliminate`, `ABC_Zero_Main`, `ABC_Zero_Root`, `ABC_Zero_Statement`, `ABC_Zero_Wronskian`, `AdditivePolynomial`, `EffectiveVojta_GrowthComparison`, `EffectiveVojta_PrimitiveNormalization`, `EffectiveVojta_ProofSearchAlgorithms`, `Transcendence_AGL_Tile`, `Transcendence_CurvePeriods_Approx_Form`, `Transcendence_Deep_Frob_Free`, `Transcendence_Deep_Frob_MainPD`, `Transcendence_Drive_AGL`, `Transcendence_Eff_Basic`, `Transcendence_Eff_Core`, `Transcendence_Eff_Data`, `Transcendence_Eff_DataOps`, `Transcendence_Eff_MoreData`, `Transcendence_Eff_Program`, `Transcendence_Geo_Limit_Base`, `Transcendence_Geo_Limit_Defs`, `Transcendence_Geo_Limit_Examples`, `Transcendence_Geo_Limit_Rings`, `Transcendence_Geo_Log_DivisorProof`, `Transcendence_Geo_Log_Divisors`, `Transcendence_Geo_Log_SNCDivisors`, `Transcendence_Geo_ModSh_Determinant`, `Transcendence_Geo_Proj_AmplePowers`, `Transcendence_Geo_Resolution_Disjoint`, `Transcendence_Geo_Resolution_Modulo`, `Transcendence_Geo_Resolution_Place`, `Transcendence_Geo_Resolution_SceneBorder`, `Transcendence_Geo_SmoothCharts`, `Transcendence_Geo_Wedge_Basic`, `Transcendence_Geo_Wedge_Basis`, `Transcendence_Hermite`, `Transcendence_Shared_Batcher`, `Transcendence_Shared_PolyAction_Coords`, `Transcendence_Shared_PolyAction_Defs`, `Transcendence_Tensor_Diagonal_Clip`, `Transcendence_Tensor_Diagonal_DSLLift`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_GrammarExpand`, `Transcendence_Tensor_Diagonal_GrammarProject`, `Transcendence_Tensor_Diagonal_GrammarReset`, `Transcendence_Tensor_Diagonal_GrammarStep`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_HostNetwork`, `Transcendence_Tensor_Diagonal_Jobs`, `Transcendence_Tensor_Diagonal_PhaseBOutput`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_SoupCalculus`, `Vojta_Comparison_LineBundle`, `Vojta_Comparison_Variety`, `Vojta_FixedRank_Comparison`, `Vojta_FixedRank_Fibre`, `Vojta_Geometry_ArithmeticJacobian_FunctionField`, `Vojta_Geometry_Birational_Existence`, `Vojta_Geometry_Birational_IsomorphismLocus`, `Vojta_Geometry_Birational_Morphism`, `Vojta_Geometry_LineBundle_RationalFunctions`, `Vojta_Geometry_LineBundle_Volume`, `Vojta_Geometry_LogDifferential_Basic`, `Vojta_Geometry_Logarithmic_AffineChart`, `Vojta_Geometry_Logarithmic_Boundary`, `Vojta_Geometry_Logarithmic_BoundaryLine`, `Vojta_Geometry_Logarithmic_Coordinates`, `Vojta_Geometry_Logarithmic_CrossingsDescent`, `Vojta_Geometry_Logarithmic_ParameterProduct`, `Vojta_Geometry_Logarithmic_SimpleCrossings`, `Vojta_Geometry_Scheme_Image`, `Vojta_Geometry_Scheme_IntegralSaturation`, `Vojta_KrullDimension`, `Vojta_Noetherian`, `Vojta_Statements`, `Vojta_ValuativeCriterion`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE025`, `OAIQ844VE026`, `OAIQ844VE027`, `OAIQ844VE028`, `OAIQ844VE030`, `OAIQ844VE032`, `OAIQ844VE033`, `OAIQ844VE038`, `OAIQ844VE040`, `OAIQ844VE041` and `OAIQ844VE042`; the statements `OAI.NumberTheory.Transcendence.Effective.Tactic.unpackEnsure_s844`, `OAI.NumberTheory.Transcendence.Effective.Tactic.unpackSome_s844`, `OAI.NumberTheory.Transcendence.Effective.can_list_flatMap_s844`, `OAI.NumberTheory.Transcendence.Effective.can_nat_find_partial_s844` and `OAI.NumberTheory.Transcendence.Effective.splitOn_nat_s844`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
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
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearMap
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
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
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
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a8.hex_3e.Def_VojtaEffective

section
-- module Solutions.OAIQ844VE.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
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
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ844VE.ABC_Homogeneous
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Additional API for weighted homogeneous polynomials. -/

section

namespace OAI.NumberTheory.ABC.Homogeneous

open MvPolynomial

variable {R S M σ τ : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
variable {w : σ → M} {v : τ → M} {m : M} {f : MvPolynomial σ R}

/-- Graded version of `MvPolynomial.induction_on` (needs a separate zero case). -/
@[elab_as_elim]
lemma induction_on_C_add_X
    {motive : (m : M) → (p : MvPolynomial σ R) → IsWeightedHomogeneous w p m → Prop}
    (hf : IsWeightedHomogeneous w f m)
    (zero : ∀ n, motive n 0 (isWeightedHomogeneous_zero R w n))
    (C : ∀ a : R, motive 0 (C a) (isWeightedHomogeneous_C w a))
    (add : ∀ n p q hp hq, motive n p hp → motive n q hq → motive n (p + q) (hp.add hq))
    (mul_X : ∀ n p i hp, motive n p hp →
      motive (n + w i) (p * X i) (hp.mul (isWeightedHomogeneous_X R w i))) :
    motive m f hf := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact zero _
  | add p q hp hq ihp ihq => exact add _ _ _ _ _ ihp ihq
  | monomial d r hr =>
    have hm := isWeightedHomogeneous_monomial w d r hr
    obtain ⟨n, hn, ih⟩ : ∃ n hn, motive n (monomial d r) hn := by
      refine induction_on_monomial (motive := fun p => ∃ n hn, motive n p hn) ?_ ?_ d r
      · exact fun a => ⟨_, _, C a⟩
      · rintro p i ⟨n, hp, H⟩
        exact ⟨_, _, mul_X n p i hp H⟩
    change motive _ _ hm
    generalize monomial d r = p at *
    by_cases hp : p = 0
    · subst p; exact zero _
    obtain rfl := IsWeightedHomogeneous.inj_right hp hm hn
    exact ih

lemma smul (hf : IsWeightedHomogeneous w f m) (r : R) :
    IsWeightedHomogeneous w (r • f) m :=
  (weightedHomogeneousSubmodule R w m).smul_mem _ hf

lemma aeval [Algebra R S] (hf : IsWeightedHomogeneous w f m)
    {g : σ → MvPolynomial τ S}
    (hg : ∀ i, IsWeightedHomogeneous v (g i) (w i)) :
    IsWeightedHomogeneous v (aeval g f) m := by
  induction hf using induction_on_C_add_X with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | C => rw [aeval_C, MvPolynomial.algebraMap_apply]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ _ i _ hp => rw [map_mul, aeval_X]; exact hp.mul (hg i)

lemma rename (hf : IsWeightedHomogeneous w f m) {g : σ → τ}
    (hg : ∀ i, v (g i) = w i) :
    IsWeightedHomogeneous v (rename g f) m := by
  rw [rename_eq_aeval]
  exact Homogeneous.aeval hf (g := fun i => X (g i)) (fun i =>
    (hg i) ▸ isWeightedHomogeneous_X R v (g i))

lemma reweight {N : Type*} [AddCommMonoid N] (hf : IsWeightedHomogeneous w f m)
    (φ : M →+ N) {w' : σ → N} (hw : ∀ i, w' i = φ (w i)) :
    IsWeightedHomogeneous w' f (φ m) := by
  induction hf using induction_on_C_add_X with
  | zero => exact isWeightedHomogeneous_zero ..
  | C => rw [map_zero]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => exact hp.add hq
  | mul_X _ _ i _ hp =>
    rw [map_add, ← hw i]
    exact hp.mul (isWeightedHomogeneous_X ..)

lemma sub {T : Type*} [CommRing T] {p q : MvPolynomial σ T}
    (hp : IsWeightedHomogeneous w p m) (hq : IsWeightedHomogeneous w q m) :
    IsWeightedHomogeneous w (p - q) m :=
  (weightedHomogeneousSubmodule T w m).sub_mem hp hq

end OAI.NumberTheory.ABC.Homogeneous
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_DualPairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Duality on a truncated range

A couple of elementary conveniences for working in an ambient polynomial ring
when our duality is perfect only on a fixed restricted-support subspace.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open MvPolynomial

variable {K V σ : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A perfect pairing on a subspace of the ambient space. -/
@[expose] def PerfectOn (b : V →ₗ[K] V →ₗ[K] K) (S : Submodule K V) : Prop :=
  (b.compl₁₂ S.subtype S.subtype).IsPerfPair

namespace PerfectOn

variable {b : V →ₗ[K] V →ₗ[K] K} {S : Submodule K V}

lemma flip (h : PerfectOn b S) : PerfectOn b.flip S :=
  LinearMap.IsPerfPair.flip h

lemma of_right [FiniteDimensional K S]
    (h : ∀ x ∈ S, (∀ y ∈ S, b y x = 0) → x = 0) : PerfectOn b S := by
  let f := (b.compl₁₂ S.subtype S.subtype).flip
  suffices f.IsPerfPair from this.flip
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => Subtype.ext ?_
    exact h x x.property fun y hy => LinearMap.congr_fun hx ⟨y, hy⟩
  exact LinearMap.IsPerfPair.of_bijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi⟩

lemma ext_right (h : PerfectOn b S) {x x' : V} (hx : x ∈ S) (hx' : x' ∈ S)
    (e : ∀ y ∈ S, b y x = b y x') : x = x' := by
  let f := b.compl₁₂ S.subtype S.subtype
  let : f.IsPerfPair := h
  have he : (⟨x, hx⟩ : S) = ⟨x', hx'⟩ :=
    (LinearMap.IsPerfPair.bijective_right f).injective (LinearMap.ext fun y => e y y.property)
  exact congrArg Subtype.val he

/-- Solves `b y x = l y` on `S` for `x ∈ S`. -/
def response (h : PerfectOn b S) : Module.Dual K V →ₗ[K] V :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI : f.IsPerfPair := h
  S.subtype.comp (f.flip.toPerfPair.symm.toLinearMap.comp S.dualRestrict)

lemma mem_response (h : PerfectOn b S) (l : Module.Dual K V) :
    h.response l ∈ S := (show ∀ x : S, (x : V) ∈ S from Subtype.property) _

lemma apply_response (h : PerfectOn b S) (l : Module.Dual K V) {y : V} (hy : y ∈ S) :
    b y (h.response l) = l y :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI : f.IsPerfPair := h
  f.apply_toPerfPair_flip (S.dualRestrict l) ⟨y, hy⟩

end PerfectOn

lemma detect_monomial (f : MvPolynomial σ K →ₗ[K] V) {x : MvPolynomial σ K} (h : f x ≠ 0) :
    ∃ m ∈ x.support, f (monomial m 1) ≠ 0 := by
  contrapose! h
  rw [x.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  simpa only [← map_smul, smul_zero, smul_monomial, smul_eq_mul, mul_one] using
    congrArg ((x.coeff m) • ·) (h m hm)

variable {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
variable {M : Type*} [AddCommMonoid M]

/-- A pairing respecting the grading on the monomial basis. -/
@[expose] def GradedPair (b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K)
    (w : σ → M) : Prop :=
  ∀ ⦃m n : σ →₀ ℕ⦄, b (monomial m 1) (monomial n 1) ≠ 0 →
    Finsupp.weight w m = Finsupp.weight w n

namespace GradedPair

variable {w : σ → M}

lemma flip (h : GradedPair b w) : GradedPair b.flip w := fun _ _ h' => (h h').symm

lemma detect_overlap (h : GradedPair b w) {x y : MvPolynomial σ K} (hxy : b x y ≠ 0) :
    ∃ m ∈ x.support, ∃ n ∈ y.support, Finsupp.weight w m = Finsupp.weight w n := by
  obtain ⟨m, hm, h'⟩ := detect_monomial (b.flip y) hxy
  obtain ⟨n, hn, h''⟩ := detect_monomial (b (monomial m 1)) h'
  exact ⟨m, hm, n, hn, h h''⟩

/-- If `m` occurs, some monomial in the truncated range of the same
grade detects a nonzero pairing. -/
lemma detect_support (h : GradedPair b w) {S : Set (σ →₀ ℕ)}
    (hp : PerfectOn b (restrictSupport K S))
    {x : MvPolynomial σ K} (hx : x ∈ restrictSupport K S) {m : σ →₀ ℕ}
    (hm : m ∈ x.support) :
    ∃ n ∈ S, Finsupp.weight w n = Finsupp.weight w m ∧ b (monomial n 1) x ≠ 0 := by
  classical
  let x' := weightedHomogeneousComponent w (Finsupp.weight w m) x
  have hx' : x' ∈ restrictSupport K S := by
    rw [mem_restrictSupport_iff, support_weightedHomogeneousComponent]
    exact Set.Subset.trans (Finset.coe_subset.mpr (Finset.filter_subset ..)) hx
  have hex : ∃ y ∈ restrictSupport K S, b y x' ≠ 0 := by
    by_contra! hc
    have e : x' = 0 := hp.ext_right hx' (Submodule.zero_mem _) fun y hy =>
      (hc y hy).trans (map_zero _).symm
    exact mem_support_iff.mp hm (by
      simpa [x', coeff_weightedHomogeneousComponent] using
        congrArg (fun q => MvPolynomial.coeff m q) e)
  obtain ⟨y, hy, h'⟩ := hex
  obtain ⟨n, hn, hn'⟩ := detect_monomial (b.flip x') h'
  change b (monomial n 1) x' ≠ 0 at hn'
  obtain ⟨a, ha, hna⟩ := detect_monomial _ hn'
  rw [support_weightedHomogeneousComponent] at ha
  have e := (h hna).trans (Finset.mem_filter.mp ha).2
  refine ⟨n, hy hn, e, fun hc => ?_⟩
  obtain ⟨a', ha', hna'⟩ := detect_monomial (b (monomial n 1)) (x := x' - x)
    (by rw [map_sub, hc, sub_zero]; exact hn')
  exact mem_support_iff.mp ha' (by simp [x', coeff_weightedHomogeneousComponent, ← h hna', e])

end GradedPair

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Weight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Support conditions and real-weighted polynomials

In particular `Deg` gives a weighted degree bound and `High` a condition
of vanishing through some weight. All predicates below are definitionally
membership in `MvPolynomial.restrictSupport` for the corresponding set.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R : Type*} [CommSemiring R]


/-- Coefficient extraction on the first block of variables. -/
def coeffL (m : σ →₀ ℕ) : MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial τ R :=
  ((lcoeff (MvPolynomial τ R) m).restrictScalars R).comp (sumAlgEquiv R σ τ).toLinearMap

open Classical in
/-- Projection onto monomials satisfying `P`. -/
def keep (P : (σ →₀ ℕ) → Prop) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv R :
    MvPolynomial σ R ≃ₗ[R] (σ →₀ ℕ) →₀ R)
  let g : ((σ →₀ ℕ) →₀ R) →ₗ[R] (σ →₀ ℕ) →₀ R :=
    { Finsupp.filterAddHom P with map_smul' := by intros; exact Finsupp.filter_smul }
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)
end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_WeightsSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tools for weights and support

* Linearity, bounds and finite boxes for `Finsupp.weight` (we always
  use source `σ →₀ ℕ`).
* Rules for support predicates on multivariate polynomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

section

open Finsupp

variable {σ τ M : Type*}

section
variable [AddCommMonoid M]

theorem weight_mapDomain (v : τ → M) (φ : σ → τ) (m : σ →₀ ℕ) :
    weight v (mapDomain φ m) = weight (v ∘ φ) m := by
  rw [weight_apply, sum_mapDomain_index]
  · rfl
  · intro; rw [zero_nsmul]
  · intros; rw [add_nsmul]

theorem weight_zero (m : σ →₀ ℕ) : weight (0 : σ → M) m = 0 := by
  simp [weight_apply]

theorem weight_add (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w + v) m = weight w m + weight v m := by
  simp only [weight_apply, Pi.add_apply, smul_add, sum_add]

end

theorem weight_natCast [Semiring M] (w : σ → ℕ) (m : σ →₀ ℕ) :
    weight (fun i => (w i : M)) m = (weight w m : M) := by
  simp [weight_apply, sum, nsmul_eq_mul]

end

open MvPolynomial
variable {σ R S K ι : Type*}

variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q : (σ →₀ ℕ) → Prop} {f g : MvPolynomial σ R}

theorem coeff_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) (m : σ →₀ ℕ)
    [Decidable (P m)] :
    (keep P f).coeff m = if P m then f.coeff m else 0 := by
  simp [keep, MvPolynomial, Finsupp.filterAddHom, Finsupp.filter_apply]
  split_ifs with h <;> simp [MvPolynomial.coeff, Finsupp.filter_apply, h]

@[simp] theorem mem_support_keep {m : σ →₀ ℕ} :
    m ∈ (keep P f).support ↔ m ∈ f.support ∧ P m := by
  classical
  simp [mem_support_iff, coeff_keep, and_comm]

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_DualAction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lowering operators

An action here means a commuting family of operators on a polynomial space
indexed by the same variables, packaged via substitution. We pair a polynomial
in the operators with a polynomial in the variables by applying the operator
and taking constant term. We prove a short criterion for perfectness on a
truncated range when there are finitely many variables with weights at
least one. If each operator lowers degree by the weight of the corresponding
variable, and only constants are killed by all the operators (in that range),
we have a perfect pairing in the range.

Here the polynomial on the operator side is formal/symbolic too — perfectness
both implies it has no relations (in the range) and identifies it with all the
distributions (in the range), in the application to Witt vectors.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- A family of commuting operators on polynomial space. -/
abbrev Action (σ K : Type*) [Field K] :=
  MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K)

namespace Action

variable {σ K : Type*} [Field K]

open scoped IsMulCommutative in
lemma exists_of_commute (op : σ → Module.End K (MvPolynomial σ K))
    (h : ∀ i j, Commute (op i) (op j)) : ∃ a : Action σ K, ∀ i, a (X i) = op i := by
  let S := Algebra.adjoin K (Set.range op)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  let f : σ → S := fun i => ⟨op i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨S.val.comp (aeval f), fun i => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl

variable (a : Action σ K)

theorem C_apply (r : K) (x : MvPolynomial σ K) : a (C r) x = r • x := by
  rw [← algebraMap_eq, a.commutes]; rfl

/-- Pair an operator with a polynomial by constant term of its action. -/
def pair : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K :=
  a.toLinearMap.compr₂ (lcoeff K 0)

lemma pair_apply (u x : MvPolynomial σ K) : a.pair u x = constantCoeff (a u x) := by rfl

lemma pair_mul (u v x : MvPolynomial σ K) : a.pair (u * v) x = a.pair u (a v x) := by
  rw [pair_apply, map_mul]; rfl

lemma pair_one (x : MvPolynomial σ K) : a.pair 1 x = constantCoeff x := by
  rw [pair_apply, map_one]; rfl

end Action

/-- The induction we use on real bounds, descending by at least one. -/
@[elab_as_elim] lemma weight_induction {P : ℝ → Prop} (d : ℝ)
    (neg : ∀ e, e < 0 → P e)
    (step : ∀ e, 0 ≤ e → (∀ t, t ≤ e - 1 → P t) → P e) : P d := by
  obtain ⟨n, hn⟩ := exists_nat_gt d
  induction n generalizing d with
  | zero => exact neg d (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge d 0 with h | h
    · exact neg d h
    rw [Nat.cast_succ, ← sub_lt_iff_lt_add] at hn
    exact step d h fun t ht => ih t (ht.trans_lt hn)

variable {σ K : Type*} [Field K]

/-- Subspace of polynomials of bounded degree (`Deg`). -/
abbrev through (K : Type*) [Field K] (w : σ → ℝ) (d : ℝ) :=
  restrictSupport K {m | Finsupp.weight w m ≤ d}

/-! ## Intertwining -/

/-- An intertwining property on the generators suffices. -/
lemma intertwine {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (a : MvPolynomial σ K →ₐ[K] Module.End K V) (b : MvPolynomial σ K →ₐ[K] Module.End K W)
    (f : V →ₗ[K] W) (hf : ∀ i v, f (a (X i) v) = b (X i) (f v)) (u) (v) :
    f (a u v) = b u (f v) := by
  induction u using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [← algebraMap_eq, a.commutes, b.commutes]
    exact map_smul f r v
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, Module.End.mul_apply, ih, hf]
    rfl

/-! ## Further graded pairing lemmas -/

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_DualPull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear maps on Witt variables

This file gives the change-of-variables formula for Taylor coefficients
under pullback by an integral matrix.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I J : Type*} [Fintype J] {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]

/-- Encode by an integer matrix. -/
def encode (A : I → J → ℤ) : (J → K) →+ (I → K) where
  toFun x i := ∑ j, (A i j : K) * x j
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp [mul_add, Finset.sum_add_distrib]

variable (A : I → J → ℤ)

lemma encode_apply (x : J → K) (i : I) : encode A x i = ∑ j, (A i j : K) * x j := rfl

lemma map_encode {L : Type*} [CommRing L] (g : K →+* L) (x : J → K) (i : I) :
    g (encode A x i) = encode A (fun j => g (x j)) i := by simp [encode_apply]

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ844VE.AdditivePolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Additive polynomials

`IsAdditivePolynomial p f` says the univariate polynomial has only terms
of p-power degree. Over any commutative ring of prime characteristic p, these are additive;
the converse is proved here for infinite domains (on pointwise evaluation there).
-/

section

namespace OAI.RingTheory

open Polynomial

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] {f g : R[X]} {h : S[X]}

/-- Additive polynomials in characteristic p, by p-power exponent support. -/
def IsAdditivePolynomial (p : ℕ) (f : R[X]) : Prop :=
  ∀ i, f.coeff i ≠ 0 → ∃ n : ℕ, i = p ^ n

/-- Induction on additive polynomials reduced to one Frobenius-power monomial. -/
@[elab_as_elim]
theorem IsAdditivePolynomial.induction {P : R[X] → Prop} (hf : IsAdditivePolynomial p f)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (monomial : ∀ a (n : ℕ), P (C a * Polynomial.X ^ p ^ n)) : P f := by
  rw [f.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ _ add zero fun i hi => ?_
  obtain ⟨_, rfl⟩ := hf i (mem_support_iff.mp hi)
  exact monomial ..

end OAI.RingTheory
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_WeightsCoeffL
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taking coefficients in one block

Here `coeffL m` extracts a coefficient in the *left* variable block in `σ ⊕ τ`.
It lowers the weighted degree by the weight of the extracted monomial.

For sums reconstructing the polynomial we take as index set
`(sumAlgEquiv R σ τ f).support`. Equivalently, the set of
`m` such that `coeffL m f ≠ 0`.

The last section collects substitution and naturality formulas.
-/

section
noncomputable section

variable {σ τ υ R S : Type*}

namespace OAI.NumberTheory.ABC.Witt

open Finsupp in
theorem weight_sumElim {M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    weight (Sum.elim w v) (m.sumElim n) = weight w m + weight v n := by
  rw [weight_apply, sum_sumElim]
  rfl

open MvPolynomial

/-! ## Degree bounds -/

/-! ## Naturality -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_DualWittAction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial presentation of Witt distributions in low weights

Work over a field of characteristic `p`, on finitely many Witt variables of
length `s ≥ 1`. We build an action on scalar polynomials in these variables
by the operators for extracting slot-zero increments of exponent `p ^ h` for
`h < s`. If they all kill a polynomial of degree below `p ^ s`,
lower-weight induction and commutation show that each of its (positive)
Taylor coefficients is constant as a function of the base point. Thus it is,
up to a constant, additive. A formally additive polynomial on Witt vectors can
involve only the base slots: such a function kills pW, which is exactly
the kernel of the base over perfect fields. Additive polynomial classification
then shows that our extractions would have detected any nonconstant term.

Consequently our action exhibits a perfect pairing on each truncated range of
weights below `p ^ s`. This uses that we're on genuine Witt vectors, before the
first specialization of §5.3. For the specialized group law, the description
of the additive polynomials and thus of dual generators can be different.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

variable (p) in
/-- Multi-index for the test distribution indexed by a slot. -/
@[expose] def tests (i : I × Fin s) : I × Fin s →₀ ℕ :=
  Finsupp.single (i.1, 0) (p ^ i.2.val)

lemma tests_ne_zero (i : I × Fin s) : tests p i ≠ 0 := by
  simp [tests, (Fact.out (p := p.Prime)).ne_zero]

/-! ## Additive polynomials -/

/-! ## The lowering action -/

/-! ## Perfectness in low weights -/

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_Retraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polarization: triangular retraction interface (§5)

We use the module retraction formulation of §5.2 of the ABC manuscript and
a variant of the simultaneous linear forms lemma of §5.5. We simplify §§5.3–5.4
by working directly in presentations of the distribution algebras through
the degrees considered, as positively graded polynomial rings over the prime
field. The action is then by polynomial substitution, a triangular perturbation
of the linear action.
-/

section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar

/--
Data of a module retraction through degree D, respecting variable caps.

`I` indexes the channel-space generators, `J` the source-space generators.
Each `X j` acts by multiplication by the polynomial `E j`, which will always
be homogeneous of weight `wJ j`. To keep low-weight pieces easy to access in
Lean, we work in full polynomial rings, not truncated rings.
-/
structure Retraction {I J K : Type*} [CommSemiring K]
    (wI : I → ℕ) (wJ : J → ℕ) (E : J → MvPolynomial I K) (D : ℕ) (cap : I → ℕ) where
  L : MvPolynomial I K →ₗ[K] MvPolynomial J K
  one : L 1 = 1
  homog {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d) :
    IsWeightedHomogeneous wJ (L g) d
  intertwines (j : J) {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d)
      (hD : wJ j + d ≤ D) :
    L (E j * g) = X j * L g
  kill (i : I) (g : MvPolynomial I K) : L (X i ^ cap i * g) = 0

/-- Source generators acting by linear forms. -/
def linForm {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (j : J) : MvPolynomial I K :=
  ∑ i, A i j • X i

/-- Input to the triangular retraction theorem. -/
abbrev LineRetraction {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (d q : ℕ) :=
  Retraction (fun _ => 1) (fun _ => 1) (linForm A) d (fun _ => q)

/-- Generator weights for the Witt distribution presentation. -/
def genWeight {I : Type*} {s : ℕ} (p : ℕ) (x : I × Fin s) : ℕ := p ^ x.2.val

/-- Cap each generator at weighted degree qP. -/
def genCap {I : Type*} {s : ℕ} (p q : ℕ) (x : I × Fin s) : ℕ :=
  q * p ^ (s - 1 - x.2.val)

/-- Output of the triangular retraction theorem. -/
abbrev TriRetraction {I J : Type*} {p s : ℕ}
    (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)) (D q : ℕ) :=
  Retraction (genWeight p) (genWeight p) E D (genCap p q)

/--
A retraction for the linear forms through degree d gives one for the
triangular system through any degree below (d+1)P.

`A` will be the encoding matrix mod p, `b` a left inverse. Homogeneity and
the linear coefficient condition ensure `E (j,h)` = the linear form at
level h plus a polynomial in the generators at levels strictly below h.
-/
def TriRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {p s d q D : ℕ} [Fact p.Prime]
    {A : I → J → ZMod p} {b : J → I → ZMod p}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)},
  (∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0) →
  (∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x)) →
  (∀ i j h, (E (j, h)).coeff (Finsupp.single (i, h) 1) = A i j) →
  LineRetraction A d q →
  D / (p ^ (s - 1)) ≤ d →
  Nonempty (TriRetraction E D q)

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_LinearFold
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

lemma sum_pow_mem {T R : Type*} [CommSemiring R] (I : Ideal R)
    (x : T → R) (hx : ∀ t, x t ^ 2 ∈ I) (s : Finset T) :
    (∑ t ∈ s, x t) ^ (s.card + 1) ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.card_insert_of_notMem ht]
    exact I.add_pow_mem_of_pow_mem_of_le (hx t) ih (by omega)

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

variable {T I J K : Type*} [Fintype T] [Fintype I] [CommSemiring K]

/-- Fold a retraction with cap two on repeated rows back to
the original matrix. -/
theorem foldRetraction (A : I → J → K) {D q : ℕ}
    (r : LineRetraction (fun i : T × I ↦ A i.2) D 2)
    (hq : q = Fintype.card T + 1) :
    Nonempty (LineRetraction A D q) := by
  let Y (i : I) : MvPolynomial (T × I) K := ∑ t, X (t, i)
  have hY (i) : IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) (Y i) 1 :=
    IsWeightedHomogeneous.sum _ _ _ fun t _ ↦
      isWeightedHomogeneous_X K (fun _ ↦ 1) (t, i)
  refine ⟨⟨r.L.comp (aeval Y).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change r.L (aeval Y 1) = _
    rw [_root_.map_one, r.one]
  · intro g d hg
    exact r.homog (Homogeneous.aeval hg hY)
  · intro j g d hg hd
    have he : aeval Y (linForm A j) = linForm (fun i : T × I ↦ A i.2) j := by
      simp only [linForm, map_sum, map_smul, aeval_X, Y, Finset.smul_sum]
      rw [Fintype.sum_prod_type_right]
    change r.L (aeval Y (linForm A j * g)) = _
    rw [map_mul (aeval Y), he]
    exact r.intertwines j (Homogeneous.aeval hg hY) hd
  · intro i g
    change r.L (aeval Y (X i ^ q * g)) = 0
    rw [map_mul (aeval Y), map_pow, aeval_X, hq]
    let B := annihilator r.L.toAddMonoidHom
    have hmem := sum_pow_mem B (fun t ↦ X (t, i)) (fun t ↦ r.kill (t, i)) Finset.univ
    exact hmem _

end OAI.NumberTheory.ABC.Polar
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_LinearCube
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lowering and raising operators on the Boolean cube

Basic operator calculus for our variant of the final step of §5.
A point of the cube is a finite set `s`. We think of a function on
the cube as a square-free array of coefficients. For each variable
we have lowering and raising operators. They commute across different
variables; within one variable the commutator is diagonal, acting
by a sign. We'll form linear combinations `down A j`, `up A j` of
these operators using the columns of the sign matrix `A`.
-/

section
namespace OAI.NumberTheory.ABC.Polar.Cube

variable {I J M : Type*}

/-- Supported in one layer of the cube. -/
def Pure [Zero M] (d : ℕ) (v : Finset I → M) : Prop :=
  ∀ s, s.card ≠ d → v s = 0

variable [DecidableEq I] [AddCommGroup M]

/-- Lowering in coordinate `i`. -/
def lower (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then 0 else v (insert i s)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

/-- Raising in coordinate `i`. -/
def raise (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then v (s.erase i) else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

lemma lower_apply (i : I) (v : Finset I → M) (s) :
    lower i v s = if i ∈ s then 0 else v (insert i s) :=
  rfl

lemma raise_apply (i : I) (v : Finset I → M) (s) :
    raise i v s = if i ∈ s then v (s.erase i) else 0 :=
  rfl

lemma lower_comm (i k : I) (v : Finset I → M) :
    lower i (lower k v) = lower k (lower i v) := by
  by_cases he : i = k
  · subst k; rfl
  ext s
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [lower_apply, hi, hk, he, Ne.symm he, Finset.insert_comm]

lemma lower_raise_comm {i k : I} (h : i ≠ k) (v : Finset I → M) :
    lower i (raise k v) = raise k (lower i v) := by
  ext s
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [lower_apply, raise_apply, hi, hk, h, h.symm, Finset.mem_erase,
      Finset.erase_insert_of_ne h]

lemma commutator (i : I) (v : Finset I → M) (s : Finset I) :
    lower i (raise i v) s - raise i (lower i v) s =
    (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  by_cases hi : i ∈ s
  · simp [lower_apply, raise_apply, hi, Finset.insert_erase hi]
  · simp [lower_apply, raise_apply, hi, Finset.erase_insert hi]

variable [Fintype I]

/-- Column-weighted lowering operator. -/
def down (A : I → J → ℤ) (j : J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i, A i j • lower i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]

/-- Column-weighted raising operator. -/
def up (A : I → J → ℤ) (j : J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i, A i j • raise i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]

variable (A : I → J → ℤ)

lemma down_apply (j : J) (v : Finset I → M) :
    down A j v = ∑ i, A i j • lower i v := rfl

lemma up_apply (j : J) (v : Finset I → M) :
    up A j v = ∑ i, A i j • raise i v := rfl

lemma down_apply_apply (j : J) (v : Finset I → M) (s : Finset I) :
    down A j v s = ∑ i, A i j • (if i ∈ s then 0 else v (insert i s)) := by
  simp [down_apply, Finset.sum_apply, lower_apply]

lemma up_apply_apply (j : J) (v : Finset I → M) (s : Finset I) :
    up A j v s = ∑ i, A i j • (if i ∈ s then v (s.erase i) else 0) := by
  simp [up_apply, Finset.sum_apply, raise_apply]

lemma map_down {N H : Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f : H) (j : J) (v : Finset I → M) (s : Finset I) :
    f (down A j v s) = down A j (fun t ↦ f (v t)) s := by
  simp [down_apply_apply, apply_ite f]

lemma map_up {N H : Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f : H) (j : J) (v : Finset I → M) (s : Finset I) :
    f (up A j v s) = up A j (fun t ↦ f (v t)) s := by
  simp [up_apply_apply]

lemma down_congr (j : J) (s : Finset I) {v w : Finset I → M}
    (h : ∀ t, t.card = s.card + 1 → v t = w t) :
    down A j v s = down A j w s := by
  rw [down_apply_apply, down_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · rfl
  · rename_i hi
    rw [h _ (Finset.card_insert_of_notMem hi)]

lemma down_zero (j : J) (s : Finset I) {v : Finset I → M}
    (h : ∀ t, t.card = s.card + 1 → v t = 0) :
    down A j v s = 0 := by
  rw [down_congr A j s (w := 0) h, map_zero, Pi.zero_apply]

lemma pure_down {d : ℕ} (j : J) {v : Finset I → M} (h : Pure (d + 1) v) :
    Pure d (down A j v) :=
  fun s hs ↦ down_zero A j s fun t ht ↦ h t (by omega)

lemma pure_up {d : ℕ} (j : J) {v : Finset I → M} (h : Pure d v) :
    Pure (d + 1) (up A j v) := by
  intro s hs
  rw [up_apply_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split
  · rename_i hi
    have hcard := Finset.card_erase_add_one hi
    rw [h _ (by omega), smul_zero]
  · exact smul_zero _

lemma down_comm (j l : J) (v : Finset I → M) :
    down A j (down A l v) = down A l (down A j v) := by
  simp only [down_apply, map_sum, map_zsmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lower_comm, smul_comm]

lemma down_raise (j : J) (i : I) (v : Finset I → M) (s : Finset I) :
    down A j (raise i v) s - raise i (down A j v) s =
      A i j • (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  simp only [down_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← smul_sub, commutator]
  · intro k _ hk
    rw [lower_raise_comm hk, sub_self]

lemma down_up (j l : J) (v : Finset I → M) (s : Finset I) :
    down A j (up A l v) s - up A l (down A j v) s =
      ∑ i, A i l • A i j • (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  simp only [up_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, down_raise]

end OAI.NumberTheory.ABC.Polar.Cube
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_Moments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moment conditions for equivariant polarization

See `polar:moments` and `polar:signs` in §5.
-/

section
namespace OAI.NumberTheory.ABC.Polar

open Fintype

/-- Second and fourth moment conditions on the rows of an integral matrix. -/
structure Moments {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℤ) : Prop where
  second (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 2 = card I * ∑ j, v j ^ 2
  fourth (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j, v j ^ 2) ^ 2

/-- Existence of sign matrices satisfying the moment conditions. -/
def SignsStatement : Prop :=
  ∀ Q : ℕ, 2 ≤ Q → (∃ b : ℕ, Q = 2 ^ b) → ∀ (J : Type) [Fintype J] (n : ℕ),
    card J ≤ Q → Q ^ 2 ∣ n →
    ∃ A : Fin n → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_LinearLaplacian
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

theorem raise_adjoint (i : I) (v w : Finset I → ℝ) :
    v ⬝ᵥ raise i w = lower i v ⬝ᵥ w := by
  simp only [dotProduct, raise_apply, lower_apply, ite_mul, mul_ite, mul_zero, zero_mul]
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  refine Finset.sum_bij' (fun s _ ↦ s.erase i) (fun s _ ↦ insert i s)
    (by simp) (by simp) ?_ ?_ ?_
  · exact fun _ hs ↦ Finset.insert_erase (Finset.mem_filter.mp hs).2
  · exact fun _ hs ↦ Finset.erase_insert (Finset.mem_filter.mp hs).2
  · intro s hs
    rw [Finset.insert_erase (Finset.mem_filter.mp hs).2]

variable (A : I → J → ℤ)

theorem up_adjoint (j : J) (v w : Finset I → ℝ) :
    v ⬝ᵥ up A j w = down A j v ⬝ᵥ w := by
  simp only [up_apply, down_apply, dotProduct_sum, sum_dotProduct, dotProduct_smul,
    smul_dotProduct, raise_adjoint]

variable [Fintype J]

/-- Quadratic form corresponding to the commutator matrix at `s`. -/
noncomputable def Q (s : Finset I) (v : J → ℝ) : ℝ :=
  ∑ i, (if i ∈ s then (-1 : ℤ) else 1) • (∑ j, (A i j : ℝ) * v j) ^ 2

theorem Q_zero (s : Finset I) : Q A s 0 = 0 := by simp [Q]

/-- The sum of the commutator quadratic forms over the cube is also
the pairing of the 1-form with the commutators. -/
theorem sum_Q (y : J → Finset I → ℝ) :
    ∑ s, Q A s (fun j ↦ y j s) =
      ∑ j, ∑ l, y j ⬝ᵥ (down A j (up A l (y l)) - up A l (down A j (y l))) := by
  unfold dotProduct
  simp only [Pi.sub_apply, down_up]
  -- Put RHS sums in the order s,j,l,i
  simp_rw [Finset.mul_sum]
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- also i before j,l
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  unfold Q
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pow_two, Finset.sum_mul_sum, Finset.smul_sum, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ac_rfl

/-- A closed 1-form is annihilated by `d*d`; its Laplacian is thus
just the gradient of its formal divergence. The divergence here means
the *adjoint* of the gradient (no minus sign). -/
theorem laplacian (y : J → Finset I → ℝ)
    (hc : ∀ j l, down A j (y l) = down A l (y j)) :
    ∑ j, y j ⬝ᵥ down A j (∑ l, up A l (y l)) =
      (∑ s, Q A s (fun j ↦ y j s)) +
      ∑ j, ∑ l, down A l (y j) ⬝ᵥ down A l (y j) := by
  rw [sum_Q]
  simp only [map_sum, dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dotProduct_sub, up_adjoint, hc j l, sub_add_cancel]

/-- Commutator positivity. Use the second moment for the uniform-sign
part and the fourth moment to control exceptions. -/
theorem Q_pos [Nonempty I] (h : Moments A) (s : Finset I)
    (hs : 100 * s.card ≤ card I) (v : J → ℝ) (hv : v ≠ 0) :
    0 < Q A s v := by
  let b := ∑ j, v j ^ 2
  let x i := ∑ j, (A i j : ℝ) * v j
  have hb : 0 < b := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  have hsum :
      (10 * b * ∑ i, x i ^ 2) - (∑ i, x i ^ 4) -
        (∑ i, if i ∈ s then 100 * b ^ 2 else (0 : ℝ)) ≤
      10 * b * Q A s v := by
    change _ ≤ 10 * b * ∑ i, (if i ∈ s then (-1 : ℤ) else 1) • x i ^ 2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    conv => rhs; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split
    · rw [neg_smul, one_smul]
      linear_combination sq_nonneg (10 * b - x i ^ 2)
    · rw [one_smul]
      linear_combination sq_nonneg (x i ^ 2)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, show (∑ i, x i ^ 2) = card I * b from h.second v] at hsum
  have hcard : 100 * (s.card : ℝ) ≤ card I := by exact_mod_cast hs
  have h4 : (∑ i, x i ^ 4) ≤ 3 * (card I : ℝ) * b ^ 2 := h.fourth v
  apply pos_of_mul_pos_right _ (show 0 ≤ 10 * b by positivity)
  have hp : 0 < 6 * (card I : ℝ) * b ^ 2 := by positivity
  linear_combination hsum + h4 + b ^ 2 * hcard + hp

/-- Laplacian injectivity on closed 1-forms supported on a low layer. -/
theorem harmonic [Nonempty I] (h : Moments A) {d : ℕ} (hd : 100 * d ≤ card I)
    (y : J → Finset I → ℝ) (hy : ∀ j, Pure d (y j))
    (hc : ∀ j l, down A j (y l) = down A l (y j))
    (hz : ∀ j, down A j (∑ l, up A l (y l)) = 0) : y = 0 := by
  let z (s : Finset I) : J → ℝ := fun j ↦ y j s
  have pos (s) (hs : z s ≠ 0) : 0 < Q A s (z s) := by
    have hs' : s.card = d := by
      by_contra hne
      exact hs (funext fun j ↦ hy j s hne)
    exact Q_pos A h s (hs'.symm ▸ hd) (z s) hs
  have nn (s) : 0 ≤ Q A s (z s) := by
    by_cases hs : z s = 0
    · rw [hs, Q_zero]
    · exact (pos s hs).le
  funext j s
  by_contra hne
  have hpos : 0 < ∑ t, Q A t (z t) := Finset.sum_pos' (fun t _ ↦ nn t)
    ⟨s, Finset.mem_univ s, pos s (fun h0 ↦ hne (congrFun h0 j))⟩
  suffices 0 < ∑ j, y j ⬝ᵥ down A j (∑ l, up A l (y l)) by
    simp [hz] at this
  rw [laplacian A y hc]
  exact add_pos_of_pos_of_nonneg hpos (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_LinearPotential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Koszul exactness in degree one

We'll solve Dⱼ v = yⱼ (where Dⱼ is `down A j`) simultaneously
for all j, working in a finite-dimensional rational vector space.
Here y is a closed 1-form, i.e. satisfies the compatibility
conditions Dⱼ yₗ = Dₗ yⱼ, supported on one low layer of the cube.
By Laplacian positivity, the map from closed 1-forms to closed
1-forms given by divergence followed by gradient is injective.
Thus it's surjective and we can integrate y to v.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

variable {I J M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
variable (A : I → J → ℤ)

/-- Closed 1-forms supported on layer d. -/
def closed [Module ℚ M] (d : ℕ) : Submodule ℚ (J → Finset I → M) where
  carrier := {y | (∀ j, Pure d (y j)) ∧ (∀ j l, down A j (y l) = down A l (y j))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hx j s hs, hy j s hs]
    · intro j l
      simp [hx' j l, hy' j l]
  smul_mem' := by
    rintro q y ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hy j s hs]
    · intro j l
      simp [map_rat_smul, hy' j l]

variable [Fintype J]

def divergence : (J → Finset I → M) →+ (Finset I → M) where
  toFun y := ∑ l, up A l (y l)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]

lemma pure_divergence {d : ℕ} {y : J → Finset I → M} (hy : ∀ j, Pure d (y j)) :
    Pure (d + 1) (divergence A y) := by
  intro s hs
  change (∑ l, up A l (y l)) s = 0
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l _ ↦ pure_up A l (hy l) s hs

lemma map_divergence {N : Type*} [AddCommGroup N] (f : M →+ N)
    (y : J → Finset I → M) (s : Finset I) :
    f (divergence A y s) = divergence A (fun l t ↦ f (y l t)) s := by
  simp [divergence, Finset.sum_apply, map_up]

def lap : (J → Finset I → M) →+ (J → Finset I → M) where
  toFun y j := down A j (divergence A y)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp

variable [Module ℚ M]

lemma closed_lap {d : ℕ} (y : J → Finset I → M) (hy : y ∈ closed A d) :
    lap A y ∈ closed A d :=
  ⟨fun j ↦ pure_down A j (pure_divergence A hy.1), fun j l ↦ down_comm A j l _⟩

variable [Nonempty I]

lemma injective_lap (h : Moments A) {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    (y : J → Finset I → M) (hy : y ∈ closed A d) (hz : lap A y = 0) : y = 0 := by
  funext j s
  change y j s = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  -- Reduce to the real result via an arbitrary dual vector.
  let f : M →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp φ.toAddMonoidHom
  let x l t := f (y l t)
  have hx : x = 0 := by
    apply harmonic A h hd
    · intro l t ht
      exact show f (y l t) = 0 from (congrArg f (hy.1 l t ht)).trans (map_zero _)
    · intro i l
      funext t
      dsimp only [x]
      rw [← map_down, ← map_down, hy.2]
    · intro i
      funext t
      change down A i (divergence A x) t = 0
      have hdiv : divergence A x = fun u ↦ f (divergence A y u) :=
        funext fun _ ↦ (map_divergence A f y _).symm
      rw [hdiv, ← map_down]
      change f (lap A y i t) = 0
      rw [hz]
      exact map_zero _
  exact (Rat.castHom ℝ).injective (by rw [map_zero]; exact congrFun (congrFun hx j) s)

/-- Integrate a closed, homogeneous, low-degree 1-form. -/
theorem potential [FiniteDimensional ℚ M] (h : Moments A)
    {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    (y : J → Finset I → M) (hp : ∀ j, Pure d (y j))
    (hc : ∀ j l, down A j (y l) = down A l (y j)) :
    ∃ v, Pure (d + 1) v ∧ ∀ j, down A j v = y j := by
  let S := closed (M := M) A d
  let T : S →ₗ[ℚ] S := (lap A).toRatLinearMap.restrict (closed_lap A)
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (injective_lap A h hd x.val x.property (congrArg Subtype.val hx))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj ⟨y, hp, hc⟩
  exact ⟨divergence A x.val, pure_divergence A x.property.1,
    fun j ↦ congrFun (congrArg Subtype.val hx) j⟩

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_LinearRecurrence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Square-free retraction recurrence over ℚ

Construct the images of square-free monomials, layer by layer. If
`w(s)` is the image of the monomial for `s`, we need
(Dⱼ w)(s) = Xⱼ w(s) by the square-zero relations on the channel
generators. Knowing this through the previous layer means the desired
right sides on the next layer form a closed 1-form. Integrate.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

open MvPolynomial

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- Square-free retraction recurrence. -/
structure Solves {K : Type*} [CommRing K] (A : I → J → ℤ) (D : ℕ)
    (w : Finset I → MvPolynomial J K) : Prop where
  homog (s : Finset I) : (w s).IsHomogeneous s.card
  equation (j : J) (s : Finset I) (hs : s.card < D) : down A j w s = X j * w s

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_LinearReduction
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

section
variable {K L : Type*} [CommRing K] [CommRing L] {w : Finset I → MvPolynomial J K}

lemma Solves.scale (hw : Solves A D w) (a : K) :
    Solves A D (fun s ↦ C a * w s) where
  homog s := (hw.homog s).C_mul _
  equation j s hs := by
    have h := map_down A (AddMonoidHom.mulLeft (C a)) j w s
    rw [hw.equation j s hs] at h
    exact h.symm.trans (mul_left_comm _ _ _)

lemma Solves.reduce (hw : Solves A D w) (f : K →+* L) :
    Solves A D (fun s ↦ map f (w s)) where
  homog s := (hw.homog s).map f
  equation j s hs := by
    rw [← map_down, hw.equation j s hs, _root_.map_mul, map_X]

lemma Solves.reflect {f : K →+* L} (hf : Function.Injective f)
    (hw : Solves A D (fun s ↦ map f (w s))) :
    Solves A D w where
  homog s := IsHomogeneous.of_map hf (hw.homog s)
  equation j s hs := by
    apply map_injective f hf
    rw [map_down, hw.equation j s hs, _root_.map_mul, map_X]

end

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
-- module Solutions.OAIQ844VE.ABC_Polar_LinearSquare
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

section Basis

variable (w : Finset I → MvPolynomial J K)

theorem extend_monomial (m : I →₀ ℕ) (a : K) :
    extend w (monomial m a) = a • val w m := by
  have he : monomial m a = a • basisMonomials I K m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [he, map_smul, extend, Module.Basis.constr_basis]

theorem extend_one : extend w 1 = w ∅ := by
  rw [show (1 : MvPolynomial I K) = monomial 0 1 from rfl, extend_monomial]
  simp [val]

variable [DecidableEq I]

theorem val_succ (i : I) (m : I →₀ ℕ) :
    val w (m + Finsupp.single i 1) = if ∀ k, m k ≤ 1 then
      (if i ∈ m.support then 0 else w (insert i m.support)) else 0 := by
  have h : (∀ k, (m + Finsupp.single i 1 : I →₀ ℕ) k ≤ 1) ↔ (∀ k, m k ≤ 1) ∧ i ∉ m.support := by
    simp only [Finsupp.add_apply, Finsupp.mem_support_iff, not_not]
    constructor
    · intro h
      refine ⟨fun k ↦ le_trans (Nat.le_add_right ..) (h k), ?_⟩
      simpa using h i
    · rintro ⟨h, hi⟩ k
      by_cases hik : i = k
      · subst k; simp [hi]
      · simpa [Finsupp.single_apply, hik] using h k
  simp only [val, h, ite_and]
  rw [Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero]
  simp

end Basis

omit [Fintype I] in
theorem card_eq {m : I →₀ ℕ} (hm : ∀ i, m i ≤ 1) :
    m.support.card = Finsupp.weight (fun _ ↦ (1 : ℕ)) m := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have h : m i = 1 := le_antisymm (hm i)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  rw [h, one_smul]

variable [DecidableEq I] {A : I → J → ℤ} {D : ℕ} {w : Finset I → MvPolynomial J K}

theorem extend_homog (hw : Solves A D w) {g : MvPolynomial I K} {d : ℕ}
    (hg : IsWeightedHomogeneous (fun _ ↦ 1) g d) :
    IsWeightedHomogeneous (fun _ ↦ 1) (extend w g) d := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial m a hm =>
    rw [extend_monomial]
    apply Homogeneous.smul
    unfold val
    split
    · rename_i hs
      rw [← hm, ← card_eq hs]
      exact hw.homog _
    · exact isWeightedHomogeneous_zero ..

end

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_LinearStatement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polarization: linear retraction interface (§5)

Replacement for `polar:linear`. See also the triangular retraction
interface for mathematical background.
-/

section
namespace OAI.NumberTheory.ABC.Polar

open Fintype Filter

/-- Basic simultaneous retraction for linear forms modulo all large
primes. Also records that the columns of `A` are independent mod `p`. -/
def LineRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq J]
    {A : I → J → ℤ}, Moments A →
    ∀ {q : ℕ}, 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∃ b : J → I → ZMod p, ∀ j l,
        ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0) ∧
      Nonempty (LineRetraction (fun i j ↦ (A i j : ZMod p)) (card I * q / 10000) q)

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_Repeat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Repeating rows preserves the moment conditions.
-/

section
namespace OAI.NumberTheory.ABC.Polar

open Fintype

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] {A : I → J → ℤ}

lemma Moments.reindex (h : Moments A) (e : T ≃ I) : Moments (fun t ↦ A (e t)) where
  second v := by
    rw [card_congr e, ← h.second]
    exact e.sum_comp (fun i ↦ (∑ j, (A i j : ℝ) * v j) ^ 2)
  fourth v := by
    rw [card_congr e]
    exact (e.sum_comp (fun i ↦ (∑ j, (A i j : ℝ) * v j) ^ 4)).le.trans (h.fourth v)

lemma Moments.replicate (h : Moments A) : Moments (fun i : T × I ↦ A i.2) where
  second v := by
    rw [sum_prod_type]
    simp only [h.second, Finset.sum_const, Finset.card_univ, card_prod, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  fourth v := by
    rw [sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, card_prod, nsmul_eq_mul, Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (h.fourth v) (Nat.cast_nonneg (card T))).trans_eq ?_
    ring

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_Linear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear retraction theorem
-/

namespace OAI.NumberTheory.ABC.Polar

open Fintype Filter

section Inverse

variable {I J : Type*} [Fintype I] [Fintype J] {A : I → J → ℤ}

lemma polar_aux {f : I → ℝ} {g : I → ℝ} {v w : J → ℝ} {c : ℝ}
    (hfg : ∑ i, (f i + g i) ^ 2 = c * ∑ j, (v j + w j) ^ 2)
    (hf : ∑ i, f i ^ 2 = c * ∑ j, v j ^ 2)
    (hg : ∑ i, g i ^ 2 = c * ∑ j, w j ^ 2) :
    ∑ i, f i * g i = c * ∑ j, v j * w j := by
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at hfg
  linear_combination hfg / 2 - hf / 2 - hg / 2

lemma mixed (h : Moments A) (v w : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) * (∑ j, (A i j : ℝ) * w j) =
    (card I : ℝ) * ∑ j, v j * w j := by
  refine polar_aux ?_ (h.second v) (h.second w)
  simpa only [mul_add, Finset.sum_add_distrib] using h.second (fun j ↦ v j + w j)

variable [DecidableEq J]

lemma orthogonal (h : Moments A) (j l : J) :
    ∑ i, A i j * A i l = (card I : ℤ) * if j = l then 1 else 0 := by
  apply (Int.cast_injective (α := ℝ))
  simpa [eq_comm (a := l) (b := j)] using
    mixed h (fun k ↦ if k = j then 1 else 0) (fun k ↦ if k = l then 1 else 0)

lemma inverse [Nonempty I] (h : Moments A) (p : ℕ) [Fact p.Prime] (hp : card I < p) :
    ∃ b : J → I → ZMod p, ∀ j l,
      ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0 := by
  have hi : (card I : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp
      (fun hd ↦ hp.not_ge (Nat.le_of_dvd Fintype.card_pos hd))
  refine ⟨fun j i ↦ (card I : ZMod p)⁻¹ * A i j, fun j l ↦ ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [inv_mul_eq_iff_eq_mul₀ hi]
  simpa using congrArg (fun n : ℤ ↦ (n : ZMod p)) (orthogonal h j l)

end Inverse

end OAI.NumberTheory.ABC.Polar
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_RetractionAPI
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Using a triangular retraction

`Retraction.aeval_mul` gives the module identity for any homogeneous input,
and `TriRetraction.kill_channel` turns the individual variable caps into
vanishing above the channel degree bound sqP.
-/

section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar
variable {I J : Type*}

namespace Retraction
variable {K : Type*} [CommSemiring K]
  {wI : I → ℕ} {wJ : J → ℕ} {E : J → MvPolynomial I K}
  {D : ℕ} {cap : I → ℕ} (r : Retraction wI wJ E D cap)

/-- Extend `intertwines` to arbitrary homogeneous `f`. -/
lemma aeval_mul (hE : ∀ j, IsWeightedHomogeneous wI (E j) (wJ j))
    {f : MvPolynomial J K} {g : MvPolynomial I K} {m n : ℕ}
    (hf : IsWeightedHomogeneous wJ f m) (hg : IsWeightedHomogeneous wI g n)
    (hD : m + n ≤ D) :
    r.L (aeval E f * g) = f * r.L g := by
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => simp
  | C => rw [aeval_C, algebraMap_eq, C_mul', C_mul', map_smul]
  | add _ _ _ _ _ hp hq => rw [map_add, add_mul, add_mul, map_add, hp hD, hq hD]
  | mul_X _ _ i hp ih =>
    rw [mul_comm _ (X i), map_mul (aeval E), aeval_X, mul_assoc,
      r.intertwines i ((Homogeneous.aeval hp hE).mul hg) (by omega), ih (by omega), mul_assoc]

/-- The caps imply vanishing on monomials outside the box. -/
lemma kill_support {g : MvPolynomial I K}
    (hg : ∀ d ∈ g.support, ∃ i, cap i ≤ d i) :
    r.L g = 0 := by
  rw [g.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨i, hi⟩ := hg d hd
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi), monomial_add_single,
    mul_comm, r.kill]

end Retraction

/-- If one channel is over weight sqP, at least one of the caps is reached. -/
lemma TriRetraction.kill_channel {p s D q : ℕ}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)}
    (r : TriRetraction E D q) (i : I)
    {g : MvPolynomial (I × Fin s) (ZMod p)}
    (hg : ∀ d ∈ g.support, s * q * p ^ (s - 1) < ∑ h : Fin s, d (i, h) * p ^ h.val) :
    r.L g = 0 := by
  apply r.kill_support
  intro d hd
  by_contra! h
  apply (hg d hd).not_ge
  calc
    _ ≤ ∑ _ : Fin s, q * p ^ (s - 1) := Finset.sum_le_sum fun a _ => by
        calc
          _ ≤ genCap p q (i, a) * p ^ a.val := Nat.mul_le_mul_right _ (h _).le
          _ = q * p ^ (s - 1) := by
            unfold genCap
            rw [mul_assoc, ← pow_add]
            exact congrArg (fun k => q * p ^ k) (Nat.sub_add_cancel (by omega))
    _ = _ := by simp [mul_assoc]

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_RetractionDigit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splicing two operators on polynomials, by digits

For positive t write a monomial uniquely as a low monomial (all exponents
<t) times a t-expanded monomial (all exponents divisible by t); think of
writing each exponent as low + t * high. Apply different rules on these
two factors, e.g. a substitution on the low part and a linear map on the
high part. We give the resulting linear map and investigate what is needed
for it to intertwine multiplication by a particular variable.

This is used in the triangular retraction proof in place of the digit
degeneration in §5 of the manuscript.
-/

section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar.Digit

variable {I J K : Type*} [CommSemiring K]

def lo (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· % t) (Nat.zero_mod t)

def hi (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· / t) (Nat.zero_div t)

lemma split {t : ℕ} (ht : 0 < t) (d : I →₀ ℕ) :
    ∃ l h, (∀ i, l i < t) ∧ d = l + t • h :=
  ⟨lo t d, hi t d, fun _ => Nat.mod_lt _ ht, by
    ext i; simp [lo, hi, Nat.mod_add_div]⟩

variable (t : ℕ) (u : I → MvPolynomial J K)
  (L : MvPolynomial I K →ₗ[K] MvPolynomial J K)

/-- Splice a substitution and a linear map. See `splice_mul_expand`. -/
def splice : MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K fun d =>
    aeval u (monomial (lo t d) (1 : K)) * expand t (L (monomial (hi t d) 1))

variable {t}

lemma splice_monomial_one (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t) (h : I →₀ ℕ) :
    splice t u L (monomial (l + t • h) 1) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h 1)) := by
  have hlo : lo t (l + t • h) = l := by
    ext; simp [lo, Nat.mod_eq_of_lt (hl _)]
  have hhi : hi t (l + t • h) = h := by
    ext; simp [hi, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (hl _)]
  rw [show monomial (l + t • h) (1 : K) = basisMonomials I K (l + t • h)
    by rw [coe_basisMonomials]]
  rw [splice, Module.Basis.constr_basis, hlo, hhi]

lemma splice_monomial (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (h : I →₀ ℕ) (c : K) :
    splice t u L (monomial (l + t • h) c) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h c)) := by
  have hscale (d : I →₀ ℕ) : monomial d c = c • monomial d (1 : K) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hscale, map_smul, splice_monomial_one u L ht hl,
    hscale h, map_smul, map_smul, mul_smul_comm]

variable {wI : I → ℕ} {wJ : J → ℕ}

lemma expand_homog {g : MvPolynomial I K} {a : ℕ}
    (hg : IsWeightedHomogeneous wI g a) :
    IsWeightedHomogeneous wI (expand t g) (t * a) := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    rw [expand_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, hd, smul_eq_mul])

lemma splice_homog (ht : 0 < t) (hu : ∀ i, IsWeightedHomogeneous wJ (u i) (wI i))
    (hL : ∀ {f a}, IsWeightedHomogeneous wI f a → IsWeightedHomogeneous wJ (L f) a)
    {g : MvPolynomial I K} {b : ℕ} (hg : IsWeightedHomogeneous wI g b) :
    IsWeightedHomogeneous wJ (splice t u L g) b := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    rw [splice_monomial u L ht hl, ← hd, map_add, map_nsmul, smul_eq_mul]
    exact (Homogeneous.aeval (isWeightedHomogeneous_monomial _ _ _ rfl) hu).mul
      (expand_homog (hL (isWeightedHomogeneous_monomial _ _ _ rfl)))

lemma low_carry {l : I →₀ ℕ} (hl : ∀ i, l i < t) (i : I) :
    (∀ k, (l + Finsupp.single i 1 : I →₀ ℕ) k < t) ∨
      ∃ l' : I →₀ ℕ, (∀ k, l' k < t) ∧
        l + Finsupp.single i 1 = l' + Finsupp.single i t := by
  classical
  by_cases h : l i + 1 < t
  · left
    intro k
    by_cases hk : k = i
    · simpa [hk] using h
    · simpa [Finsupp.single_eq_of_ne hk] using hl k
  · right
    have h' : l i + 1 = t := by have := hl i; omega
    refine ⟨l.erase i, ?_, ?_⟩
    · intro k; rw [Finsupp.erase_apply]; split <;> have := hl k <;> omega
    · ext k
      by_cases hk : k = i
      · simp [hk, h']
      · simp [Finsupp.single_eq_of_ne hk, hk]

end OAI.NumberTheory.ABC.Polar.Digit
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_RetractionDilate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dilating a linear-form retraction

If L retracts the system of linear forms Aᵗx (mod p), with cap q, we
construct a retraction with caps and intertwining range scaled by t,
any power of p. Roughly, after a coordinate change to make these forms
coordinate variables, apply L on the t-th power subring; extend by a
simple substitution rule on the low-exponent part. `Digit.splice` and
`Digit.splice_X_mul` take care of the low digits and the carries.

Instead of completing the linearly independent forms to a basis, we use
the split embedding ψ(x)=x+Bᵗ(y−Aᵗx) into the ring on x,y (where BA=1).
This sends Aᵗx to y. The splitting π substitutes y→Aᵗx.

We keep weights as parameters in the downstream use but work in ordinary
degree here.
-/

noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar

variable {I J K : Type*} [Fintype I] [CommRing K]

lemma linForm_homog (A : I → J → K) (j : J) (w : ℕ) :
    IsWeightedHomogeneous (fun _ => w) (linForm A j) w :=
  IsWeightedHomogeneous.sum _ _ _ (fun _ _ => Homogeneous.smul (isWeightedHomogeneous_X ..) _)

namespace Split
open Sum

variable (A : I → J → K)

def π : MvPolynomial (I ⊕ J) K →ₐ[K] MvPolynomial I K :=
  aeval (Sum.elim X (linForm A))

lemma π_inr (j : J) : π A (X (inr j)) = linForm A j := by simp [π]

lemma π_inl (g : MvPolynomial I K) : π A (rename inl g) = g := by
  have : (π A).comp (rename inl) = .id _ _ := by ext; simp [π]
  exact DFunLike.congr_fun this g

lemma π_homog {w n : ℕ} {g : MvPolynomial (I ⊕ J) K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (π A g) n := by
  apply Homogeneous.aeval hg
  rintro (i | j)
  · exact isWeightedHomogeneous_X ..
  · exact linForm_homog ..

def error (j : J) : MvPolynomial (I ⊕ J) K :=
  X (inr j) - rename inl (linForm A j)

lemma π_error (j : J) : π A (error A j) = 0 := by rw [error, map_sub, π_inr, π_inl, sub_self]

variable [Fintype J] (b : J → I → K)

def ψ : MvPolynomial I K →ₐ[K] MvPolynomial (I ⊕ J) K :=
  aeval (fun i => X (inl i) + ∑ j, b j i • error A j)

lemma ψ_homog {w n : ℕ} {g : MvPolynomial I K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (ψ A b g) n := by
  apply Homogeneous.aeval hg
  intro i
  refine (isWeightedHomogeneous_X ..).add (IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_)
  exact Homogeneous.smul (Homogeneous.sub (isWeightedHomogeneous_X ..)
    (Homogeneous.rename (linForm_homog A j w) (fun _ => rfl))) _

lemma ψ_X (i : I) : ψ A b (X i) = X (inl i) + ∑ j, b j i • error A j :=
  aeval_X _ _

lemma π_ψ (g : MvPolynomial I K) : π A (ψ A b g) = g := by
  have : (π A).comp (ψ A b) = .id _ _ := by
    ext i : 1
    rw [AlgHom.comp_apply, ψ_X, map_add, map_sum]
    simp only [map_smul, π_error, smul_zero, Finset.sum_const_zero, add_zero]
    simp [π]
  exact DFunLike.congr_fun this g

lemma ψ_form [DecidableEq J]
    (hb : ∀ j k, ∑ i, b j i * A i k = if j = k then 1 else 0) (j : J) :
    ψ A b (linForm A j) = X (inr j) := by
  have hb' (k : J) : ∑ i, A i j * b k i = if k = j then 1 else 0 := by
    rw [← hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [linForm, map_sum]
  simp only [map_smul, ψ_X, smul_add, Finset.smul_sum, smul_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, hb', ite_smul, error, linForm]

end Split

open _root_.OAI.NumberTheory.ABC.Polar.Split Sum

variable {p : ℕ} [Fact p.Prime]

lemma expand_eq (k : ℕ) (f : MvPolynomial J (ZMod p)) :
    f ^ (p ^ k) = expand (p ^ k) f := by
  have h : iterateFrobenius (ZMod p) p k = RingHom.id _ := by exact Subsingleton.elim _ _
  rw [← map_iterateFrobenius_expand, h, map_id]

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_RetractionExtend
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extending a linear map to a larger variable set

Given an injection of index sets ι : I → Ω and a linear map
L : K[I] → K[Ω], let `extend ι L` apply L to each polynomial
coefficient in the outside variables, multiplying each result by
the corresponding outside monomial. We include lemmas about how
this interacts with gradings (including a scale factor between the
small and large variable sets).
-/

section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar.OpExtension
variable {I Ω K : Type*} [CommSemiring K]
local notation "S" => MvPolynomial I K
local notation "R" => MvPolynomial Ω K

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight tmul_mul_tmul)
variable (ι : I → Ω) (L : MvPolynomial I K →ₗ[K] MvPolynomial Ω K)

/-- Send slot variables to the left tensor factor, other variables to the right. -/
def separate : R →ₐ[K] S ⊗[K] R :=
  aeval (Function.extend ι (fun i => includeLeft («S» := K) (X i)) (fun j => includeRight (X j)))

lemma separate_rename (hι : Function.Injective ι) (g : S) :
    separate (K := K) ι (rename ι g) = g ⊗ₜ[K] (1 : R) := by
  have : (separate (K := K) ι).comp (rename ι) = includeLeft := by
    ext i : 1
    rw [AlgHom.comp_apply, rename_X, separate, aeval_X, hι.extend_apply]
  exact DFunLike.congr_fun this g

lemma separate_outside {h : R} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    separate (K := K) ι h = (1 : S) ⊗ₜ[K] h := by
  let e := rename («R» := K) (Subtype.val : ↥((Set.range ι)ᶜ) → Ω)
  have : (separate ι).comp e = includeRight.comp e := by
    ext j : 1
    dsimp [e]
    rw [rename_X, separate, aeval_X, Function.extend_apply' _ _ _ j.property]
    rfl
  rw [supported_eq_range_rename] at hh
  obtain ⟨g, rfl⟩ := hh
  exact DFunLike.congr_fun this g

/-- Apply L coefficientwise. See `extend_rename_mul`. -/
def extend (ι : I → Ω) (L : S →ₗ[K] R) : R →ₗ[K] R :=
  TensorProduct.lift ((LinearMap.mul K R).comp L) ∘ₗ (separate ι).toLinearMap

lemma extend_rename_mul (hι : Function.Injective ι) (g : S)
    {h : R} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    extend ι L (rename ι g * h) = L g * h := by
  rw [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι, separate_outside ι hh,
    tmul_mul_tmul, mul_one, one_mul, TensorProduct.lift.tmul]
  rfl

lemma extend_one (hι : Function.Injective ι) (hL : L 1 = 1) :
    extend ι L 1 = 1 := by
  simpa only [map_one, hL, mul_one] using extend_rename_mul ι L hι 1 (one_mem _)

lemma extend_mul_outside {h : R} (hh : h ∈ supported K (Set.range ι)ᶜ) (f : R) :
    extend ι L (h * f) = h * extend ι L f := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_outside ι hh]
  induction separate (K := K) ι f with
  | zero => first | simp | rfl
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | tmul g q =>
    rw [tmul_mul_tmul, one_mul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact mul_left_comm (L g) h q

lemma extend_kill (hι : Function.Injective ι) {x : S}
    (hL : ∀ g, L (x * g) = 0) (f : R) :
    extend ι L (rename ι x * f) = 0 := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι]
  induction separate (K := K) ι f with
  | zero => first | simp | rfl
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | tmul g q =>
    rw [tmul_mul_tmul, TensorProduct.lift.tmul]
    change L (x * g) * _ = _
    rw [hL, zero_mul]

variable {w : Ω → ℕ} {wi : I → ℕ} {s : ℕ}

/--
Induct on homogeneous f by reducing to products of slot and outside
polynomials; slot degree may be scaled.
-/
lemma separate_induction (hscale : ∀ i, w (ι i) = s * wi i)
    (P : R → ℕ → Prop)
    (zero : ∀ n, P 0 n)
    (add : ∀ f g n, P f n → P g n → P (f + g) n)
    (mul : ∀ (g : S) a (h : R) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (rename ι g * h) (s * a + b))
    {f : R} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    P f n := by
  suffices ∀ (g : S) a (h : R) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (f * (rename ι g * h)) (n + (s * a + b)) from by
    simpa using this 1 0 1 0 (isWeightedHomogeneous_one K wi)
      (isWeightedHomogeneous_one K w) (one_mem _)
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => intros; rw [zero_mul]; exact zero _
  | add _ _ _ _ _ hp hq =>
    intro g a h b hg hh hs
    rw [add_mul]
    exact add _ _ _ (hp _ _ _ _ hg hh hs) (hq _ _ _ _ hg hh hs)
  | C k =>
    intro g a h b hg hh hs
    simpa only [map_mul, rename_C, mul_assoc, zero_add] using
      mul _ _ _ _ (hg.C_mul k) hh hs
  | mul_X _ _ x _ hp =>
    intro g a h b hg hh hs
    rw [mul_assoc, add_assoc]
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hx
      rw [hscale, ← add_assoc (s * _), ← mul_add, ← rename_X (f := ι) i,
        ← mul_assoc (rename ι (X i)), ← map_mul]
      exact hp _ _ _ _ ((isWeightedHomogeneous_X ..).mul hg) hh hs
    · have hm : X x ∈ supported K (Set.range ι)ᶜ :=
        Algebra.subset_adjoin ⟨_, hx, rfl⟩
      rw [mul_left_comm (X x), add_left_comm (w x)]
      exact hp _ _ _ _ hg ((isWeightedHomogeneous_X ..).mul hh) (mul_mem hm hs)

lemma extend_homog (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → IsWeightedHomogeneous w (L g) (s * a))
    {f : R} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    IsWeightedHomogeneous w (extend ι L f) n := by
  refine separate_induction ι hscale
    (fun f n => IsWeightedHomogeneous w (extend ι L f) n) ?_ ?_ ?_ hf
  · intro; rw [map_zero]; exact isWeightedHomogeneous_zero ..
  · intro _ _ _ hp hq; rw [map_add]; exact hp.add hq
  · intro _ _ _ _ hg hh hs
    rw [extend_rename_mul ι L hι _ hs]
    exact (hL hg).mul hh

lemma extend_intertwines (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    {x : S} {y : R} {f : R} {n : ℕ} (hf : IsWeightedHomogeneous w f n)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → s * a ≤ n → L (x * g) = y * L g) :
    extend ι L (rename ι x * f) = y * extend ι L f := by
  refine separate_induction ι hscale
    (fun f m => m ≤ n → extend ι L (rename ι x * f) = y * extend ι L f)
    ?_ ?_ ?_ hf le_rfl
  · simp
  · intro _ _ _ hp hq hm
    rw [mul_add, map_add, hp hm, hq hm, map_add, mul_add]
  · intro _ _ _ _ hg _ hs hm
    rw [← mul_assoc, ← map_mul, extend_rename_mul ι L hι _ hs,
      extend_rename_mul ι L hι _ hs, hL hg (by omega), mul_assoc]

end OAI.NumberTheory.ABC.Polar.OpExtension
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_RetractionSlot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing the perturbation at one generator weight

Suppose we have variables of various positive weights. Fix a slot of
variables all of the same weight s, and suppose M_j are linear forms
on that slot equipped with a retraction as in `LineRetraction`.
We also have polynomials E_j, perturbations of M_j by errors e_j
using variables outside the slot.

We get a linear **endomorphism** on the full polynomial ring that

* intertwines E_j with M_j,
* kills the slot powers targeted by the original retraction,
* commutes with multiplication by outside polynomials.

To build it, we apply the retraction to that slot, obtaining auxiliary
variables y_j, then substitute y_j → M_j − e_j.
-/

section
noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar

variable {I J Ω K : Type*} [CommRing K]

/-- Positive weights detect whether a homogeneous polynomial uses
a variable of weight at least the polynomial's degree: this can only
happen via that single monomial, at equality. -/
lemma supported_of_high_vars {w : Ω → ℕ} (hw : ∀ x, 0 < w x) {v : Set Ω}
    {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n)
    (hv : ∀ x ∈ v, n ≤ w x)
    (hc : ∀ x ∈ v, n = w x → g.coeff (Finsupp.single x 1) = 0) :
    g ∈ supported K vᶜ := by
  rw [mem_supported]
  intro x hx hxv
  obtain ⟨d, hd, hdx⟩ := (mem_vars_iff_mem_support x).mp hx
  obtain ⟨a, rfl⟩ : ∃ a, d = Finsupp.single x 1 + a :=
    exists_add_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hdx)))
  rw [mem_support_iff] at hd
  have h := hg hd
  rw [map_add, Finsupp.weight_single, one_smul] at h
  have h0 : Finsupp.weight w a = 0 := by have := hv x hxv; omega
  have ha : a = 0 := by
    have hw' := nonTorsionWeight_of (fun x => (hw x).ne')
    exact Finsupp.ext ((weightedDegree_eq_zero_iff hw').mp h0)
  rw [ha, add_zero] at hd
  exact hd (hc x hxv (by omega))

variable [Fintype I]

lemma coeff_insert {ι : I → Ω} (hι : Function.Injective ι)
    (A : I → J → K) (i : I) (j : J) :
    (rename ι (linForm A j)).coeff (Finsupp.single (ι i) 1) = A i j := by
  classical
  simp [linForm, coeff_sum, coeff_smul, coeff_X, Finsupp.single_left_inj, hι.eq_iff]

/-- Endomorphism removing a perturbation, acting in a single slot.
`ι` identifies the slot variables; `s` is their weight. -/
structure SlotOp (ι : I → Ω) (w : Ω → ℕ) (s : ℕ)
    (A : I → J → K) (E : J → MvPolynomial Ω K) (D c : ℕ) where
  F : MvPolynomial Ω K →ₗ[K] MvPolynomial Ω K
  one : F 1 = 1
  homog {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n) :
    IsWeightedHomogeneous w (F g) n
  intertwines (j : J) {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n)
      (hD : s + n ≤ D) :
    F (E j * g) = rename ι (linForm A j) * F g
  kill (i : I) (g : MvPolynomial Ω K) : F (X (ι i) ^ c * g) = 0
  outside {h : MvPolynomial Ω K} (hh : h ∈ supported K (Set.range ι)ᶜ)
      (g : MvPolynomial Ω K) :
    F (h * g) = h * F g

open OpExtension

/-- A retraction for the linear forms yields an operator removing any
homogeneous perturbation fixing linear coefficients in this slot. -/
lemma slotOp_nonempty {ι : I → Ω} (hι : Function.Injective ι)
    {w : Ω → ℕ} (hw : ∀ x, 0 < w x) {s : ℕ} (hs : 0 < s)
    (hwι : ∀ i, w (ι i) = s)
    {A : I → J → K} {E : J → MvPolynomial Ω K}
    (hE : ∀ j, IsWeightedHomogeneous w (E j) s)
    (hA : ∀ i j, (E j).coeff (Finsupp.single (ι i) 1) = A i j)
    {D c : ℕ} (r : LineRetraction A (D / s) c) :
    Nonempty (SlotOp ι w s A E D c) := by
  let M (j) := rename ι (linForm A j)
  have hM (j) : IsWeightedHomogeneous w (M j) s :=
    Homogeneous.rename (linForm_homog A j s) hwι
  let e (j) := E j - M j
  have he (j) : IsWeightedHomogeneous w (e j) s := Homogeneous.sub (hE j) (hM j)
  have hout (j) : e j ∈ supported K (Set.range ι)ᶜ := by
    apply supported_of_high_vars hw (he j)
    · rintro _ ⟨i, rfl⟩; exact (hwι i).ge
    · rintro _ ⟨i, rfl⟩ _
      exact (coeff_sub _ _ _ _).trans (sub_eq_zero.mpr ((hA i j).trans
        (coeff_insert hι A i j).symm))
  let y (j) := M j - e j
  have hy (j) : IsWeightedHomogeneous w (y j) s := Homogeneous.sub (hM j) (he j)
  let L := (aeval y).toLinearMap ∘ₗ r.L
  have hscale (i) : w (ι i) = s * (fun _ : I => 1) i := by simp [hwι]
  refine ⟨⟨extend ι L, ?_, ?_, ?_, ?_, fun hh g => extend_mul_outside ι L hh g⟩⟩
  · apply extend_one ι L hι
    change aeval y (r.L 1) = _
    rw [r.one, map_one]
  · intro g n hg
    apply extend_homog ι L hι (wi := fun _ => 1) hscale _ hg
    intro f a hf
    have hre : IsWeightedHomogeneous (fun _ => s) (r.L f) (s * a) :=
      Homogeneous.reweight (r.homog hf) (AddMonoidHom.mulLeft s) (fun _ => (mul_one s).symm)
    exact Homogeneous.aeval hre hy
  · intro j g n hg hD
    have hlin : extend ι L (M j * g) = y j * extend ι L g := by
      apply extend_intertwines ι L hι (wi := fun _ => 1) hscale hg
      intro f a hf ha
      have hd : 1 + a ≤ D / s := (Nat.le_div_iff_mul_le hs).mpr (by
        rw [mul_comm, mul_add, mul_one]; omega)
      change aeval y (r.L _) = _
      rw [r.intertwines j hf hd, map_mul, aeval_X]
      rfl
    have heq : E j = M j + e j := (add_sub_cancel ..).symm
    have hye : y j + e j = M j := sub_add_cancel ..
    rw [heq, add_mul, map_add, hlin, extend_mul_outside ι L (hout j),
      ← add_mul, hye]
  · intro i g
    rw [← rename_X, ← map_pow]
    apply extend_kill ι L hι
    intro f
    change aeval y (r.L _) = _
    rw [r.kill, map_zero]

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_RetractionTriangular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open MvPolynomial

namespace OAI.NumberTheory.ABC.Polar
namespace Triangular

variable {I J : Type} [Fintype I] {p s : ℕ}

local notation "PI" => MvPolynomial (I × Fin s) (ZMod p)
local notation "PJ" => MvPolynomial (J × Fin s) (ZMod p)

/-- Injection indexing the variables of slot h. -/
def slot (h : Fin s) (i : I) : I × Fin s := (i, h)

variable (A : I → J → ZMod p)

/-- The linear forms at slot h. -/
def linear (x : J × Fin s) : PI :=
  rename (slot x.2) (linForm A x.1)

variable (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p))

/-- Hybrid system. -/
def system (m : ℕ) (x : J × Fin s) : PI :=
  if x.2.val < m then E x else linear A x

/-- Retraction at an intermediate step. -/
structure PartialRetraction (D q m : ℕ) where
  L : PI →ₗ[ZMod p] PJ
  one : L 1 = 1
  homog {g : PI} {n : ℕ} (hg : IsWeightedHomogeneous (genWeight p) g n) :
    IsWeightedHomogeneous (genWeight p) (L g) n
  intertwines (x : J × Fin s) {g : PI} {n : ℕ}
      (hg : IsWeightedHomogeneous (genWeight p) g n)
      (hD : genWeight p x + n ≤ D) :
    L (system A E m x * g) = X x * L g
  kill (x : I × Fin s) (hx : x.2.val < m) (g : PI) :
    L (X x ^ genCap p q x * g) = 0

variable [Fact p.Prime]

omit [Fintype I] in
lemma outside_X (h : Fin s) (x : I × Fin s) (hx : x.2 ≠ h) :
    X x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  rw [X_mem_supported]
  rintro ⟨i, rfl⟩
  exact hx rfl

lemma outside_system
    (hE : ∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h : Fin s) (x : J × Fin s) (hx : x.2 ≠ h) :
    system A E h.val x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  unfold system
  split
  · rename_i hlt
    have hw (i : I) : genWeight p x < genWeight p (slot h i) :=
      Nat.pow_lt_pow_right (Fact.out (p := p.Prime)).one_lt hlt
    apply supported_of_high_vars _ (hE x)
    · rintro _ ⟨i, rfl⟩; exact (hw i).le
    · rintro _ ⟨i, rfl⟩ heq; exact absurd heq (hw i).ne
    · intro; exact pow_pos (Fact.out (p := p.Prime)).pos _
  · simp only [linear, linForm, map_sum, map_smul, rename_X]
    exact sum_mem fun i _ => (supported _ _).smul_mem (outside_X h (slot x.2 i) hx) _

end Triangular

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_Signs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sign matrices

Sign-matrix existence of `polar:signs`, §5 (not including the
observation about choosing Q). We use the binary BCH construction as
in that proof (which cites Alon–Babai–Itai). Only even moments are needed:
the columns are signs indexed by `x` in a finite field of characteristic
two, corresponding to characters with frequencies `(x, x^3)`. Products
of four such columns sum to zero by character orthogonality and the
Sidon property, whenever one index occurs only once. This suffices for
the second and fourth moment conditions: in `Signs.criterion` we verify
by induction adding one column at a time, observing that the mixed
terms with an odd number of factors from that column sum to zero.
-/

namespace OAI.NumberTheory.ABC.Polar
namespace Signs

open Fintype

section Criterion

variable {I J : Type*} [Fintype I]

/-- A sufficient condition: vanishing of fourth mixed moments with
an index occurring just once. -/
theorem criterion (a : I → J → ℝ) (ha : ∀ i j, a i j ^ 2 = 1)
    (hz : ∀ r j k l, r ≠ j → r ≠ k → r ≠ l →
      ∑ i, a i r * a i j * a i k * a i l = 0)
    (v : J → ℝ) (s : Finset J) :
    ∑ i, (∑ j ∈ s, a i j * v j) ^ 2 = card I * ∑ j ∈ s, v j ^ 2 ∧
    ∑ i, (∑ j ∈ s, a i j * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j ∈ s, v j ^ 2) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert r s hr ih =>
    let x i := ∑ j ∈ s, a i j * v j
    have nr {j} (hj : j ∈ s) : r ≠ j := fun h ↦ hr (h.symm ▸ hj)
    have step (b : I → ℝ) (hb : ∀ j ∈ s, ∑ i, b i * a i j = 0) :
        ∑ i, b i * x i = 0 := by
      simp only [x, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul, hb j hj, zero_mul]
    have sum_zero : ∑ i, a i r * x i = 0 := by
      refine step _ (fun j hj ↦ ?_)
      rw [← hz r j j j (nr hj) (nr hj) (nr hj)]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [mul_assoc (a i r * _), ← pow_two, ha, mul_one]
    have cube_zero : ∑ i, a i r * x i ^ 3 = 0 := by
      simp only [pow_succ, pow_zero, one_mul, ← mul_assoc]
      refine step _ (fun j hj ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ j)]
      refine step _ (fun k hk ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ k)]
      exact step _ (fun l hl ↦ hz r j k l (nr hj) (nr hk) (nr hl))
    simp only [Finset.sum_insert hr]
    obtain ⟨h2, h4⟩ := ih
    change (∑ i, x i ^ 2) = _ at h2
    change (∑ i, x i ^ 4) ≤ _ at h4
    change (∑ i, (a i r * v r + x i) ^ 2) = _ ∧
      (∑ i, (a i r * v r + x i) ^ 4) ≤ _
    constructor
    · have id (i : I) : (a i r * v r + x i) ^ 2 =
          v r ^ 2 + 2 * v r * (a i r * x i) + x i ^ 2 := by
        linear_combination (v r ^ 2) * ha i r
      simp only [id, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_zero, h2]
      ring
    · have id (i : I) : (a i r * v r + x i) ^ 4 =
          v r ^ 4 +
          4 * v r ^ 3 * (a i r * x i) +
          6 * v r ^ 2 * x i ^ 2 +
          4 * v r * (a i r * x i ^ 3) +
          x i ^ 4 := by
        linear_combination ((a i r ^ 2 + 1) * v r ^ 4 + 4 * a i r * v r ^ 3 * x i +
          6 * v r ^ 2 * x i ^ 2) * ha i r
      simp only [id, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_zero, cube_zero, h2]
      have hp : 0 ≤ 2 * (card I : ℝ) * v r ^ 4 := by positivity
      linear_combination h4 + hp

end Criterion

section BCH

variable {F : Type*} [Field F] [CharP F 2]

lemma sidon (a b c d : F) (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d)
    (hs : a + b + c + d = 0) :
    a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 ≠ 0 := by
  have h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = (a + b) * (a + c) * (a + d) := by
    rw [← CharTwo.add_eq_zero.mp hs]
    clear hb hc hd hs
    grind only
  rw [h]
  exact mul_ne_zero (mul_ne_zero (CharTwo.add_eq_zero.not.mpr hb)
    (CharTwo.add_eq_zero.not.mpr hc)) (CharTwo.add_eq_zero.not.mpr hd)

/-- Use the additive character attached to the absolute trace.
Compare Mathlib `AddChar.FiniteField.primitiveChar`; here we
target ℤ and use trace surjectivity. -/
lemma exists_char [Finite F] : ∃ χ : AddChar F ℤ, χ.IsPrimitive := by
  let : Algebra (ZMod 2) F := ZMod.algebra _ _
  let ψ := AddChar.zmodChar 2 (show (-1 : ℤ) ^ 2 = 1 by norm_num)
  let f := Algebra.trace (ZMod 2) F
  refine ⟨ψ.compAddMonoidHom f.toAddMonoidHom,
    AddChar.IsPrimitive.of_ne_one (AddChar.ne_one_iff.mpr ?_)⟩
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 2) F 1
  refine ⟨x, ?_⟩
  change ψ ((Algebra.trace (ZMod 2) F) x) ≠ 1
  rw [hx]
  rw [AddChar.zmodChar_apply]
  decide

lemma bch [Fintype F] {J : Type*} [Fintype J] (x : J ↪ F) :
    ∃ A : F × F → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A := by
  classical
  obtain ⟨χ, hχ⟩ := exists_char (F := F)
  let A (i : F × F) (j : J) := χ (i.1 * x j + i.2 * x j ^ 3)
  have hsq (i : F × F) (j : J) : A i j ^ 2 = 1 := by
    rw [pow_two]
    unfold A
    rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  refine ⟨A, fun i j ↦ ?_, ?_⟩
  · rcases sq_eq_one_iff.mp (hsq i j) with h | h <;> simp [h]
  have hcrit := criterion (fun i j ↦ (A i j : ℝ))
    (fun i j ↦ by exact_mod_cast hsq i j)
  suffices hz : ∀ r j k l, r ≠ j → r ≠ k → r ≠ l →
      ∑ i, (A i r : ℝ) * A i j * A i k * A i l = 0 from
    ⟨fun v ↦ (hcrit hz v Finset.univ).1, fun v ↦ (hcrit hz v Finset.univ).2⟩
  intro r j k l hj hk hl
  norm_cast
  let a := x r + x j + x k + x l
  let b := x r ^ 3 + x j ^ 3 + x k ^ 3 + x l ^ 3
  have hprod (i : F × F) : A i r * A i j * A i k * A i l = χ (i.1 * a) * χ (i.2 * b) := by
    simp only [A, ← AddChar.map_add_eq_mul]
    congr 1
    dsimp [a, b]
    ring
  simp_rw [hprod]
  rw [sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [AddChar.sum_mulShift a hχ, AddChar.sum_mulShift b hχ]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := sidon _ _ _ _ (x.injective.ne hj)
      (x.injective.ne hk) (x.injective.ne hl) ha
    simp [hb]
  · simp [ha]

end BCH
end Signs

open Fintype

/-- Sign matrices with controlled second and fourth moments. -/
theorem signs : SignsStatement := by
  rintro Q hQ ⟨b, rfl⟩ J _ n hJ ⟨t, ht⟩
  let F := GaloisField 2 b
  let : Fintype F := Fintype.ofFinite _
  have hF : card F = 2 ^ b := card_eq_nat_card.trans
    (GaloisField.card 2 b (by rintro rfl; simp at hQ))
  obtain ⟨x⟩ : Nonempty (J ↪ F) :=
    Function.Embedding.nonempty_of_card_le (hJ.trans_eq hF.symm)
  obtain ⟨A, ha, hm⟩ := Signs.bch x
  let e : Fin n ≃ Fin t × F × F := Fintype.equivOfCardEq (by
    simp only [card_prod, Fintype.card_fin, ht, hF]
    ring)
  exact ⟨fun i ↦ A (e i).2, fun _ _ ↦ ha _ _, hm.replicate.reindex e⟩

end OAI.NumberTheory.ABC.Polar
end

section
-- module Solutions.OAIQ844VE.ABC_Rational_ProbesDigits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit polynomials

A nonnegative integer below exp(n h) can be recovered by an integer
polynomial of degree budget n on inputs of size at most exp(h) + 1,
using distinct coordinates for the base and digits respectively,
with base ⌈exp h⌉ and n digits. The same polynomial works for all h
and all such integers, and its coefficient 1-norm is at most n.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

namespace Digits

open MvPolynomial Real

variable {σ : Type*} {n : ℕ}

/-- Read a number from base and digit coordinates, units digit first. -/
def poly (b : σ) (d : Fin n → σ) : MvPolynomial σ ℤ :=
  ∑ j, X (d j) * X b ^ j.val

lemma degree (b : σ) (d : Fin n → σ) :
    (poly b d).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul ..).trans
    ((add_le_add le_rfl (totalDegree_pow ..)).trans ?_)
  rw [totalDegree_X, totalDegree_X, mul_one, add_comm]
  exact j.isLt

end Digits

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_PolyAction_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

/-- Index of monomials in `σ` of degree at most `d`. -/
@[ext]
structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d

variable {σ τ : Type*} {d : ℕ}

namespace Mon

instance instZero : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩

@[simp] lemma val_zero : (0 : Mon σ d).val = 0 := rfl

theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext

def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩

instance instFintypeOfFinite [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm

instance instDecidableEq [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq

end Mon

/-- Column of monomial evaluations up to degree `d`. -/
def evalVec {R : Type*} [CommMonoid R] (d : ℕ) (x : σ → R) : Mon σ d → R :=
  fun m => m.val.prod (fun i n => x i ^ n)

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_PolyAction_Coords
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

lemma degree_opt (m : Option σ →₀ ℕ) : m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)

/-- Homogenize a monomial by including one extra variable. -/
def Mon.homogEquiv : Mon σ d ≃ {m : Option σ →₀ ℕ // m.degree = d} where
  toFun m := ⟨m.val.optionElim (d - m.val.degree), by
    rw [degree_opt, Finsupp.some_optionElim, Finsupp.optionElim_apply_none,
      Nat.sub_add_cancel m.le]⟩
  invFun m := ⟨m.val.some, by
    exact le_trans (Nat.le_add_left _ (m.val none))
      ((degree_opt m.val).symm.trans m.property).le⟩
  left_inv m := Mon.ext (Finsupp.some_optionElim _ _)
  right_inv m := Subtype.ext <| by
    change m.val.some.optionElim (d - m.val.some.degree) = m.val
    rw [show d - m.val.some.degree = m.val none by
          have := (degree_opt m.val).symm.trans m.property
          omega, Finsupp.optionElim_some]

@[simp] lemma Mon.homogEquiv_apply (m : Mon σ d) :
    (Mon.homogEquiv m).val = m.val.optionElim (d - m.val.degree) :=
  rfl

theorem Mon.card [Fintype σ] :
    Fintype.card (Mon σ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (Mon.homogEquiv.trans (Sym.equivNatSum (Option σ) d).symm),
      Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card σ + 1 + d - 1 = d + Fintype.card σ by omega, Nat.choose_symm_add]

variable {R S : Type*}

section

variable [CommMonoid R] [CommMonoid S]

@[simp] lemma evalVec_apply_zero (x : σ → R) : evalVec d x 0 = 1 := by
  simp [evalVec]

end

open MvPolynomial

variable [CommSemiring R] [CommSemiring S]

variable [Finite σ]

/-- Polynomial from coordinates. -/
def fromCoeffs : (Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m, monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl

lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Rational_ProbesDimensions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe dimensions

Monomials of bounded total degree on the axes index the rows in
one block, and similarly the columns. This gives a polynomial growth
bound in T, and (using a ratio of binomial coefficients) an aspect
bound independent of T. Blocks have a uniform bound on degree / T
over all the codes.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Probes

open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)

lemma ascFactorial_bound {a b k : ℕ} (hk : 0 < k)
    (h : a ≤ k * b) (n : ℕ) :
    a.ascFactorial n ≤ k ^ n * b.ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ, pow_succ', Nat.ascFactorial_succ, mul_mul_mul_comm k]
    refine Nat.mul_le_mul ?_ ih
    rw [mul_add]
    exact Nat.add_le_add h (Nat.le_mul_of_pos_left _ hk)

open Real

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Split_Displacement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {K σ : Type*} [CommRing K]

def P (p s : ℕ) : ℝ := (p : ℝ) ^ (s-1)

theorem P_nonneg : 0 ≤ P p s := pow_nonneg (Nat.cast_nonneg _) _

theorem P_pos [Fact p.Prime] : 0 < P p s :=
  pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

end OAI.NumberTheory.ABC.Split
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_BoxArithmetic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Box expansion: estimates for one step size

We only need the case of very long Witt vectors and very large
starting box scale. Then the step increment `d = L/(8s)` is small
compared to the scale `L`, but large compared to `s` and the log of
the number of moves. Here we record elementary scale inequalities
useful for the group geometry.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open Real

theorem one_plus_exp_le {x : ℝ} (hx : 0 ≤ x) : 1 + exp x ≤ exp (1 + x) :=
  calc
    _ ≤ (1 + 1) * exp x := by linarith only [one_le_exp hx]
    _ ≤ _ := by rw [exp_add]; gcongr; exact add_one_le_exp 1

theorem ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ exp (1 + x) :=
  calc
    _ ≤ 1 + exp x := by rw [add_comm]; exact (Nat.ceil_lt_add_one (exp_pos x).le).le
    _ ≤ _ := one_plus_exp_le hx

theorem budget_length {s : ℕ} (hs : (1000 : ℝ) ≤ s) :
    ((s : ℝ) + 1) ^ 2 * 8 ^ s ≤ exp ((s : ℝ) ^ 2) := by
  calc
    _ ≤ (exp s) ^ 2 * (exp 7) ^ s := by
      gcongr
      · exact add_one_le_exp s
      · simpa only [show (7 : ℝ) + 1 = 8 from by norm_num] using add_one_le_exp 7
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      gcongr
      push_cast
      nlinarith

theorem budget_card {s L : ℝ} (hs : 1000 ≤ s) (hL : 1 ≤ L) :
    (s + 1) ^ 2 * (1 + s * L) ≤ 4 * s ^ 3 * L := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hs
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hL
  rw [← sub_nonneg]
  ring_nf
  positivity

structure Scales (s : ℕ) (L d : ℝ) : Prop where
  s_ge : (1000 : ℝ) ≤ s
  L_eq : L = 8 * s * d
  d_ge : 100 * (s : ℝ) ^ 2 ≤ d

namespace Scales
variable {s : ℕ} {L d : ℝ}

theorem of_ge (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) :
    Scales s L (L / (8 * s)) := by
  have h : (1000 : ℝ) ≤ s := by exact_mod_cast hs
  have hs' : (0 : ℝ) < s := by linarith only [h]
  refine ⟨h, by field_simp, ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 800 * (s : ℝ) ^ 3 := by ring
    _ ≤ s * (s : ℝ) ^ 3 := by gcongr; linarith only [h]
    _ = (s : ℝ) ^ 4 := by ring
    _ ≤ L := hL

variable (h : Scales s L d)
include h

theorem d_ge' : 100 * (s : ℝ) ≤ d :=
  le_trans (by nlinarith only [h.s_ge]) h.d_ge

theorem d_nonneg : 0 ≤ d :=
  le_trans (by positivity) h.d_ge'

theorem large_gap : 8000 * d ≤ L := by
  rw [h.L_eq]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.s_ge]) h.d_nonneg

theorem L_one : 1 ≤ L := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]

theorem L_nonneg : 0 ≤ L := zero_le_one.trans h.L_one

theorem gap_size : 1 + (L + d) ≤ 2 * L := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]

theorem conj_budget :
    (s : ℝ) + ((s : ℝ) + L / 4 + (-L + L / 4)) + L / 4 ≤ -d := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]

theorem boundary_budget (w : ℝ) :
    (⌈exp (d / 2)⌉₊ : ℝ) * ((s : ℝ) + 1) ^ 2 * 2 *
      exp ((s : ℝ) - d + w) ≤ exp w := by
  calc
    _ ≤ exp (1 + d / 2) * exp s ^ 2 * exp 1 * exp ((s : ℝ) - d + w) := by
      gcongr
      · exact ceil_exp_le (by linarith only [h.d_nonneg])
      · exact add_one_le_exp s
      · linarith only [add_one_le_exp 1]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
      gcongr
      push_cast
      linarith only [h.d_ge', h.s_ge]

theorem prefix_budget {n : ℕ} (hn : (n : ℝ) ≤ exp ((s : ℝ) ^ 2)) :
    (1 + n * (((s : ℝ) + 1) * exp (1 + d))) ^ (s + 1) ≤ exp (L / 4) := by
  calc
    _ ≤ (1 + exp ((s : ℝ) ^ 2) * (exp s * exp (1 + d))) ^ (s + 1) := by
      gcongr
      exact add_one_le_exp s
    _ ≤ exp (1 + ((s : ℝ) ^ 2 + ((s : ℝ) + (1 + d)))) ^ (s + 1) := by
      rw [← exp_add, ← exp_add]
      gcongr
      have := h.d_nonneg
      apply one_plus_exp_le
      positivity
    _ ≤ _ := by
      rw [← exp_nat_mul]
      gcongr
      rw [h.L_eq]
      push_cast
      -- extra margin covers the log of the word length
      obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le h.d_ge
      obtain ⟨x, hx, he⟩ := exists_nonneg_add_of_le h.s_ge
      rw [← he, ← sub_nonneg]
      ring_nf
      positivity

end Scales
end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_Core
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport primitives

Shared definitions for Section 7 of "Witt jets, the abc conjecture, and uniform heights
on marked curves".  Includes:

* `discrepancy x y R`: the defect of a transport matrix, as a matrix on packet coordinates;
* `red`: reduction of an integer matrix modulo a prime;
* `RowCost`: logarithmic row-sum bound at infinity;
* `Match`, `EvenFibers`: utilities for synchronizing the indexing of lists of masks.

We work directly with integer transport matrices of nonzero determinant. With this
convention only the archimedean term of the height can be nonzero. We do not insist
that a (separately built) transport in the opposite direction be given by the inverse
matrix.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

variable {ι κ τ G V B K : Type}

/-- The lists agree up to permutation outside a small exceptional set. -/
def Match [Fintype ι] (x y : ι → G) (ℓ : ℝ) : Prop :=
  ∃ e : Equiv.Perm ι, (Nat.card {i // x i ≠ y (e i)} : ℝ) ≤ ℓ * Fintype.card ι

end OAI.NumberTheory.ABC.Transport
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_Match
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching empirical distributions by a permutation

§7. Loss here is the fraction unmatched. In transport this directly
bounds the leakage of transporting along the permutation.
-/

section

namespace OAI.NumberTheory.ABC.Transport

variable {ι α β : Type} [Fintype ι]

namespace Match

open Function

variable {x y : ι → α} {a : ℝ}

theorem symm (h : Match x y a) : Match y x a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  let E : {i // y i ≠ x (e.symm i)} ≃ {i // x i ≠ y (e i)} :=
    e.symm.subtypeEquiv fun _ => by rw [e.apply_symm_apply]; exact ne_comm
  simpa only [Nat.card_congr E] using he

theorem map (h : Match x y a) (f : α → β) :
    Match (fun i => f (x i)) (fun i => f (y i)) a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) he⟩
  exact Nat.card_le_card_of_injective _
    (Subtype.impEmbedding _ _ (fun _ => mt (congrArg f))).injective

/-- A partial matching on the good set suffices when `x` is injective. -/
theorem of_partial (hx : Injective x) (bad : ι → Prop)
    (hbad : (Nat.card {i // bad i} : ℝ) ≤ a * Fintype.card ι)
    (h : ∀ i, ¬ bad i → ∃ j, y j = x i) : Match x y a := by
  choose f hf using fun i : {i // ¬ bad i} => h i.val i.property
  have inj : Injective f := by
    intro i j he
    apply Subtype.ext
    apply hx
    rw [← hf i, ← hf j, he]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair _ _ Subtype.val_injective inj
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) hbad⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro i hne
  by_contra hb
  let j : {i // ¬ bad i} := ⟨i, hb⟩
  apply hne
  change x j.val = y (e j.val)
  rw [he, hf]

end Match

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Drive_AGL
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine matrices

Pairs of an invertible matrix and a column vector, representing `x ↦ A x + b`.
Used for arithmetic path translations, labeling auxiliary sheets, etc.
-/

section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence

/-- Affine matrix; acts in column convention. -/
@[ext]
structure AGL (ι R : Type*) [DecidableEq ι] [Fintype ι] [CommRing R] where
  lin : GL ι R
  offset : ι → R

namespace AGL

variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]

/-- Act by the affine matrix. -/
def act (g : AGL ι R) (x : ι → R) : ι → R :=
  g.lin.val *ᵥ x + g.offset

instance instMul : Mul (AGL ι R) := ⟨fun g h => ⟨g.lin * h.lin, g.act h.offset⟩⟩
instance instOne : One (AGL ι R) := ⟨⟨1, 0⟩⟩
instance instInv : Inv (AGL ι R) := ⟨fun g => ⟨g.lin⁻¹, -(g.lin⁻¹.val *ᵥ g.offset)⟩⟩

section
variable (g h : AGL ι R)

@[simp] lemma lin_mul : (g * h).lin = g.lin * h.lin := rfl
@[simp] lemma lin_one : (1 : AGL ι R).lin = 1 := rfl
@[simp] lemma lin_inv : g⁻¹.lin = g.lin⁻¹ := rfl

@[simp] lemma offset_mul : (g * h).offset = g.act h.offset := rfl
@[simp] lemma offset_one : (1 : AGL ι R).offset = 0 := rfl
lemma offset_inv : g⁻¹.offset = -(g.lin⁻¹.val *ᵥ g.offset) := rfl

@[simp] lemma act_zero : g.act 0 = g.offset := by simp [act]
@[simp] lemma act_one (x : ι → R) : (1 : AGL ι R).act x = x := by simp [act]
lemma act_mul (x : ι → R) : (g * h).act x = g.act (h.act x) := by
  simp [act, mulVec_add, add_assoc]

end

instance instGroup : Group (AGL ι R) where
  one_mul g := AGL.ext (by simp) (by simp)
  mul_one g := AGL.ext (by simp) (by simp)
  mul_assoc g h i := AGL.ext (by simp [mul_assoc]) (by simp [act_mul])
  inv_mul_cancel g := AGL.ext (by simp) (by simp [act, offset_inv])

/-- Embed the linear group. -/
def linear : GL ι R →* AGL ι R where
  toFun A := ⟨A, 0⟩
  map_one' := rfl
  map_mul' A B := AGL.ext rfl (by simp)

@[simp] lemma lin_linear (A : GL ι R) : (linear A).lin = A := rfl
@[simp] lemma offset_linear (A : GL ι R) : (linear A).offset = 0 := rfl
@[simp] lemma act_linear (A : GL ι R) (x) : (linear A).act x = A.val *ᵥ x := by simp [act]

/-- Translation. -/
def shift (x : ι → R) : AGL ι R := ⟨1, x⟩

section
variable (x y : ι → R)

@[simp] lemma lin_shift : (shift x).lin = 1 := rfl
@[simp] lemma offset_shift : (shift x).offset = x := rfl
@[simp] lemma act_shift : (shift x).act y = y + x := by simp [act]

@[simp] lemma shift_zero : shift (0 : ι → R) = 1 := rfl

end

/-- Change of scalars. -/
def map (f : R →+* S) : AGL ι R →* AGL ι S where
  toFun g := ⟨GeneralLinearGroup.map f g.lin, f ∘ g.offset⟩
  map_one' := AGL.ext (by simp) (by ext; simp)
  map_mul' g h := AGL.ext (by simp) (by
    funext i
    simp [act, RingHom.map_mulVec])

section

variable (f : R →+* S) (g : AGL ι R)

@[simp] lemma lin_map : (map f g).lin = GeneralLinearGroup.map f g.lin := rfl
@[simp] lemma offset_map : (map f g).offset = f ∘ g.offset := rfl

@[simp] lemma map_linear (A : GL ι R) :
    map f (linear A) = linear (GeneralLinearGroup.map f A) :=
  AGL.ext rfl (by ext; simp)

@[simp] lemma map_shift (x : ι → R) : map f (shift x) = shift (f ∘ x) :=
  AGL.ext (by simp) rfl

@[simp] lemma map_id : map (RingHom.id R) g = g := rfl

end

end AGL
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_AGL_Tile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tiles for affine unitriangular actions

In `AGL ι (ZMod V)`, given a block order on `ι` and widths `w i ∣ V`, tile by
the integral upper affine box of widths `w i` (in row `i`). Namely we give
an integral affine coordinate `tile` in the box, which intertwines left
multiplication whenever the product remains in the box.

Construction: within each coset, factor a modular upper affine element as
`P = tile * Z⁻¹`, `Z` upper affine with slots in row `i` divisible by `w i`.
The factorization is unique by triangularity (solve `P*Z=tile` one column
at a time, bottom-up). Existence follows by counting.

* `OAI.NumberTheory.Transcendence.AGL.Tiling.tile_mul`: local equivariance in the tile.
* `.step`: equivariance on interior and preservation of (shallower) interior.
* `.rare_not_interior`: most points are interior if the margins are small
  relative to the widths.
* `.turnkey`, `.exists_adequate`: widths and margins giving both the rarity
  and the equivariance for given walk parameters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix

open Function

namespace AGL
open Matrix

variable {ι α R S : Type*}

section Slot
variable [Preorder α]

/-- Location of a free entry in an upper affine matrix. -/
def isSlot (b : ι → α) (i : ι) : Option ι → Prop
  | some j => b i < b j
  | none => True

@[ext]
structure Slot (b : ι → α) where
  i : ι
  j : Option ι
  h : isSlot b i j

end Slot

variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]

/-- Entry of an affine matrix. Column `none` is the offset. -/
def entry (g : AGL ι R) (i : ι) : Option ι → R
  | some j => g.lin.val i j
  | none => g.offset i

@[simp] theorem entry_some (g : AGL ι R) (i j : ι) : g.entry i (some j) = g.lin.val i j := rfl
@[simp] theorem entry_none (g : AGL ι R) (i : ι) : g.entry i none = g.offset i := rfl

end AGL

/-! ## Counting boundary slots -/

/-- Exceptional set of proportion at most `1 / A` (for finite types, `A > 0`). -/
def Rare {X : Type*} (A : ℕ) (p : X → Prop) : Prop :=
  A * Nat.card (Subtype p) ≤ Nat.card X

namespace Rare

variable {X Y : Type*} {A B : ℕ} {p q : X → Prop}

theorem mono [Finite X] (h : Rare A p) (hq : ∀ x, q x → p x) : Rare A q :=
  (Nat.mul_le_mul_left _ (Nat.card_mono (s := q) (t := p) (Set.toFinite _) (fun _ => hq _))).trans h

protected theorem equiv (h : Rare A p) (e : Y ≃ X) : Rare A (fun y => p (e y)) := by
  let e' : {y // p (e y)} ≃ Subtype p := e.subtypeEquiv fun _ => Iff.rfl
  unfold Rare
  rw [Nat.card_congr e', Nat.card_congr e]
  exact h

theorem fst (h : Rare A p) (Y : Type*) : Rare A (fun z : X × Y => p z.1) := by
  let e : {z : X × Y // p z.1} ≃ Subtype p × Y :=
    ⟨fun z => (⟨z.1.1, z.2⟩, z.1.2), fun z => ⟨(z.1.1, z.2), z.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Rare, Nat.card_congr e, Nat.card_prod, Nat.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem eval {Z : Y → Type*} {y : Y} {r : Z y → Prop} (h : Rare A r) :
    Rare A (fun f : (y' : Y) → Z y' => r (f y)) := by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)

end Rare

/-! ## Bounds including the inverse -/

open Matrix

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_BoxWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Efficient words for larger masks

Construct each mask as a product of short elementary moves. There
are two components:

* A unitriangular element is a product of one transvection per root,
  with parameter the corresponding entry, by taking rows in
  descending order.
* A transvection at a root of height `w` with parameter in
  `[0, M^w]` can be written as a word of length `8^w` (we allow
  padding) in simple-root transvections with parameter in
  `[-M, M]`. Here we recurse directly using the base-`M` quotient
  and remainder. Write the parameter as `q*M + 1*r`, and realize the
  two products as two commutators. We do not optimize the word length.

We use powers of sets for word length control.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open scoped Pointwise

variable {s : ℕ}

/-- Extract prefix masks once membership in a power has been shown.
Allowing trailing identities makes later inductions easier. -/
theorem prefixes {α : Type*} [Monoid α] (S : Set α) (hone : 1 ∈ S)
    {x : α} {n : ℕ} (h : x ∈ S ^ n) :
    ∃ F : ℕ → α, F 0 = 1 ∧ F n = x ∧
      (∀ k, F k ∈ S ^ n) ∧ ∀ k, ∃ z ∈ S, F (k + 1) = F k * z := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Set.mem_one] at h
    refine ⟨fun _ => 1, rfl, h.symm, fun _ => Set.one_mem_pow hone, fun _ => ?_⟩
    exact ⟨1, hone, (one_mul _).symm⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨F, h0, hn, he, hs⟩ := ih hb
    let F' : ℕ → α
      | 0 => 1
      | k + 1 => a * F k
    refine ⟨F', rfl, congrArg (a * ·) hn, ?_, ?_⟩
    · rintro (_ | k)
      · exact Set.one_mem_pow hone
      rw [pow_succ']
      exact Set.mul_mem_mul ha (he k)
    · rintro (_ | k)
      · exact ⟨a, ha, by simp [F', h0]⟩
      obtain ⟨z, hz, hF⟩ := hs k
      exact ⟨z, hz, by simp [F', hF, mul_assoc]⟩

end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_BoxMain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mask box geometry: conclusion

For a word provided by `Word`, we have control on all its prefixes,
by `Dilation`. Therefore small offset moves are still small after
conjugation by any prefix and admit matching permutations (`Boundary`).
This gives the geometry needed for one step of box expansion in §7.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Transport

open scoped Pointwise
open Real BoxAux

variable {s : ℕ} {L d : ℝ}

theorem size_letter (sc : Scales s L d) {t : ℤ}
    (h : t.natAbs ≤ ⌈exp (L + d)⌉₊) :
    |(t : ℝ)| ≤ exp (1 + (L + d)) :=
  le_trans (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr h)
    (ceil_exp_le (add_nonneg sc.L_nonneg sc.d_nonneg))

theorem leak_eq : -L / (16 * s) = -(L / (8 * s) / 2) := by
  ring

theorem step_eq :
    (1 + 1 / (8 * (s : ℝ))) * L = L + L / (8 * s) := by ring

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_ExpansionSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A budget problem on the path of boxes

We will use a geometric grid of log box scales. At step `i` we must choose
an interpolation parameter `σ`. The choice must ensure the node offsets
fit and the leakage and height bounds sum over the grid.

This file records the inequalities we need, isolating this purely real
scheduling problem from the construction of integral transports. Constants
match our interfaces for integer Hermite interpolation and for a path in
unitriangular matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Expansion

open Real (exp log)

/-- Grid location. -/
def level (s L : ℝ) (i : ℕ) : ℝ := (1 + 1 / (8*s)) ^ i * L

/-- Maximum leakage for matching boxes at one stage of an elementary move. -/
def strip (s X : ℝ) : ℝ := exp (-X / (16*s))

/-- Budgeted leakage of one elementary move, with matching
steps on both sides of the Hermite change of nodes. -/
def fee (s a X σ : ℝ) : ℝ :=
  strip s X + 10 * s^3 * σ / a + strip s X

/-- Budgeted row log-height of one elementary move (`m` nodes,
`ν` samples per node). -/
def charge (X m ν : ℝ) : ℝ :=
  10 * m * ν * log (2 + m + exp (2 * X))

/-- Feasibility of funding a step from scale `X` to the next,
with budgets `q*h` and `ℓ` for log-height and leakage respectively.
Here `N` stands for the number of elementary moves. -/
structure Funded (s a X σ h ℓ : ℝ) : Prop where
  scale : s^4 ≤ X
  pos : 0 < σ
  small : σ ≤ a / (2 * s^3)
  tiny : σ ≤ 1
  offsets : 12 * s^2 / σ^2 ≤ exp (X/4)
  height {N q m ν : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) (hq : 0 ≤ q)
      (hm : 0 ≤ m) (hν : 0 ≤ ν) (hnodes : m ≤ 12 * s^2 / σ^2)
      (hsamples : ν ≤ σ * q) : N * charge X m ν ≤ q * h
  leakage {N : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ ℓ

/-- Stepwise and total budgets for the chosen interpolation parameters. -/
def PathBudgets (s a L : ℝ) (j : ℕ) (σ h ℓ : ℕ → ℝ) : Prop :=
  (∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) ∧
  (∑ i ∈ Finset.range j, h i) ≤ level s L j * exp L ∧
  (∑ i ∈ Finset.range j, ℓ i) ≤ exp (-L / (64*s))

/-- Budgets for a path beginning at scale `L` and taking `j` steps. -/
def Scheduled (s a L : ℝ) (j : ℕ) : Prop :=
  ∃ σ h ℓ : ℕ → ℝ, PathBudgets s a L j σ h ℓ

/-- Budgets with a lower bound on each interpolation parameter. -/
def ScheduledWithLowerBound (s a L : ℝ) (j : ℕ) : Prop :=
  ∃ σ h ℓ : ℕ → ℝ,
    (∀ i < j, strip s L * Real.sqrt (level s L i / level s L j) ≤ σ i) ∧
    PathBudgets s a L j σ h ℓ

end OAI.NumberTheory.ABC.Transport.Expansion
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_ExpansionScheduleProof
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

lemma level_succ (s L : ℝ) (i : ℕ) :
    level s L (i+1) = (1 + 1 / (8*s)) * level s L i := by
  unfold level
  rw [pow_succ', mul_assoc]

def overhead (s L : ℝ) : ℝ := exp (L / (128*s))

structure Large (s R L : ℝ) : Prop where
  s_min : 10^6 ≤ s
  bound : s ≤ R
  initial : R^8 ≤ L

namespace Large

variable {s R L : ℝ} (H : Large s R L)

include H

lemma s_one : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 10^6).trans H.s_min
lemma s_pos : 0 < s := zero_lt_one.trans_le H.s_one
lemma R_one : 1 ≤ R := H.s_one.trans H.bound
lemma R_pos : 0 < R := H.s_pos.trans_le H.bound

lemma log_overhead_large :
    1000 * R^4 ≤ L / (128*s) := by
  have hs := H.s_pos
  have hR := H.R_pos
  have h : 128000 ≤ R^3 := calc
    _ ≤ 10^6 := by norm_num
    _ ≤ R := H.s_min.trans H.bound
    _ ≤ R^3 := le_self_pow₀ H.R_one (by decide)
  rw [le_div_iff₀ (by positivity)]
  calc
    1000 * R^4 * (128*s) = 128000 * R^4 * s := by ring
    _ ≤ R^3 * R^4 * R := by gcongr; exact H.bound
    _ = R^8 := by ring
    _ ≤ L := H.initial

lemma base_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ L / (128*s) := by
  refine le_trans ?_ H.log_overhead_large
  gcongr
  exact (pow_le_pow_right₀ H.s_one hk).trans (pow_le_pow_left₀ H.s_pos.le H.bound _)

lemma overhead_large :
    1000 * R^4 ≤ overhead s L :=
  H.log_overhead_large.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

lemma overhead_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ overhead s L :=
  (H.base_bound hk).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

lemma overhead_one : 1 ≤ overhead s L := by
  have := H.overhead_bound (show 0 ≤ 4 by decide)
  norm_num at this
  exact (by norm_num : (1:ℝ) ≤ 1000).trans this

lemma word_bound : exp (s^2) ≤ overhead s L := by
  rw [overhead, Real.exp_le_exp]
  exact (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 1000)).trans
    (H.base_bound (by decide))

lemma L_min : 2 ≤ L := calc
  (2:ℝ) ≤ s := (by norm_num : (2:ℝ) ≤ 10^6).trans H.s_min
  _ ≤ R := H.bound
  _ ≤ R^8 := le_self_pow₀ H.R_one (by decide)
  _ ≤ L := H.initial

lemma L_pos : 0 < L := zero_lt_two.trans_le H.L_min

lemma strip_suppresses :
    strip s L * overhead s L ≤ 1 := by
  rw [strip, overhead, ← Real.exp_add, Real.exp_le_one_iff]
  have hs := H.s_pos
  field_simp
  linarith [H.L_pos]

lemma leak_budget :
    overhead s L ^ 3 * strip s L ≤ exp (-L / (64*s)) := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  linarith [H.L_pos]

lemma charge_budget :
    overhead s L ^ 3 / strip s L ≤ exp L := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  nlinarith [H.L_pos, H.s_one]

/- Pointwise constraints and one-step bills. We use overhead² at one
scale (one factor pays coarse algebraic constants, one pays word length),
reserving a third overhead factor to pay for summation. -/

lemma sigma_small {a σ : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : σ ≤ 2 * strip s L) : σ ≤ a / (2 * s^3) := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have hd : 0 < strip s L := Real.exp_pos _
  rw [le_div_iff₀ (by positivity), ← div_le_one apos]
  calc
    σ * (2 * s^3) / a = σ * (2 * s^3) * (1 / a) := by ring
    _ ≤ 2 * strip s L * (2 * s^3) * (1 / a) := by gcongr
    _ ≤ 2 * strip s L * (2 * R^3) * R := by gcongr
    _ = strip s L * (4 * R^4) := by ring
    _ ≤ strip s L * (1000 * R^4) := by gcongr; norm_num
    _ ≤ strip s L * overhead s L :=
        mul_le_mul_of_nonneg_left H.overhead_large hd.le
    _ ≤ 1 := H.strip_suppresses

lemma offsets {X σ : ℝ} (hX : L ≤ X) (hσ : strip s X ≤ σ) :
    12 * s^2 / σ^2 ≤ exp (X/4) := by
  have hs := H.s_pos
  have hd : 0 < strip s X := Real.exp_pos _
  calc
    12 * s^2 / σ^2 ≤ 1000 * s^2 / strip s X ^ 2 := by gcongr; norm_num
    _ ≤ overhead s L / strip s X ^ 2 := by
        gcongr
        exact H.overhead_bound (by decide)
    _ ≤ exp (X/4) := by
        rw [overhead, strip, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
        push_cast
        field_simp
        nlinarith [H.s_one, H.L_pos.trans_le hX]

lemma leakage {a X σ N : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : strip s X ≤ σ) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ overhead s L ^ 2 * σ := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have dpos : 0 < strip s X := Real.exp_pos _
  have spos := dpos.trans_le hσ
  have fpos : 0 < fee s a X σ := by unfold fee; positivity
  have opos : 0 < overhead s L := Real.exp_pos _
  have he : 3 + 10 * R^4 ≤ overhead s L := by
    refine le_trans ?_ H.overhead_large
    linarith [one_le_pow₀ H.R_one (n := 4)]
  calc
    _ ≤ overhead s L * fee s a X σ + overhead s L * strip s X :=
      add_le_add (mul_le_mul_of_nonneg_right (hcap.trans H.word_bound) fpos.le)
        (le_mul_of_one_le_left dpos.le H.overhead_one)
    _ = overhead s L * (3 * strip s X + 10 * s^3 * σ * (1 / a)) := by
        unfold fee
        ring
    _ ≤ overhead s L * (3 * σ + 10 * R^3 * σ * R) := by gcongr
    _ = overhead s L * (3 + 10 * R^4) * σ := by ring
    _ ≤ overhead s L * overhead s L * σ := by gcongr
    _ = overhead s L ^ 2 * σ := by rw [sq]

lemma charge_le {X σ q m ν : ℝ}
    (hX : L ≤ X) (hσ : strip s X ≤ σ) (hq : 0 ≤ q) (hm : 0 ≤ m) (hν : 0 ≤ ν)
    (hnodes : m ≤ 12 * s^2 / σ^2) (hsamples : ν ≤ σ * q) :
    charge X m ν ≤ overhead s L * q * (X / σ) := by
  have hx := H.L_min.trans hX
  have xpos := zero_lt_two.trans_le hx
  have hm' : m ≤ exp (2*X) := by
    refine (hnodes.trans (H.offsets hX hσ)).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hlog : log (2 + m + exp (2 * X)) ≤ 3 * X := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ 3 * exp (2 * X) := by linarith [Real.add_one_le_exp (2*X)]
      _ ≤ exp X * exp (2 * X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
      _ = exp (3 * X) := by rw [← Real.exp_add]; ring_nf
  have spos : 0 < σ := (show 0 < strip s X from Real.exp_pos _).trans_le hσ
  have bound : 360 * s^2 ≤ overhead s L :=
    (mul_le_mul_of_nonneg_right (by norm_num : (360:ℝ) ≤ 1000) (sq_nonneg _)).trans
      (H.overhead_bound (by decide))
  calc
    charge X m ν ≤ 10 * m * ν * (3 * X) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 10 * (12 * s^2 / σ^2) * (σ * q) * (3 * X) := by gcongr
    _ = 360 * s^2 * q * (X / σ) := by field_simp <;> ring
    _ ≤ overhead s L * q * (X / σ) := by gcongr

lemma funded {a X Y w : ℝ}
    (apos : 0 < a) (ha : 1 / a ≤ R)
    (hX : L ≤ X) (hY : X ≤ Y) (hw : w = sqrt (X / Y)) :
    Funded s a X (strip s X + strip s L * w)
      (overhead s L ^ 2 * (Y / strip s L) * w)
      (overhead s L ^ 2 * (strip s X + strip s L * w)) := by
  let σ := strip s X + strip s L * w
  have xs := H.L_pos.trans_le hX
  have ys := xs.trans_le hY
  have ds : 0 < strip s L := Real.exp_pos _
  have dx : 0 < strip s X := Real.exp_pos _
  have wp : 0 < w := hw.symm ▸ Real.sqrt_pos.2 (by positivity)
  have wu : w ≤ 1 := by rw [hw, Real.sqrt_le_one]; exact (div_le_one ys).mpr hY
  have hs := H.s_pos
  have hσ : strip s X ≤ σ := le_add_of_nonneg_right (by positivity)
  have sp := dx.trans_le hσ
  have σu : σ ≤ 2 * strip s L := by
    rw [two_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right ds.le wu)
    unfold strip
    gcongr

  refine ⟨?_, sp, H.sigma_small apos ha σu, ?_, H.offsets hX hσ, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hs.le H.bound 4).trans
      ((pow_le_pow_right₀ H.R_one (show 4 ≤ 8 by decide)).trans (H.initial.trans hX))
  · have ov : 2 ≤ overhead s L := by
      have := H.overhead_bound (show 0 ≤ 4 by decide)
      norm_num at this
      linarith
    refine σu.trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ov ds.le).trans H.strip_suppresses
  · intro N q m ν hN hcap hq hm hν hnodes hsamples
    -- The square-root term in σ pays enough even when X is huge.
    have rat : X / σ ≤ Y / strip s L * w := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ sp ds]
      have ws : w^2 = X / Y := hw.symm ▸ Real.sq_sqrt (by positivity)
      have eq : Y * w^2 = X := by rw [ws]; field_simp
      calc
        X * strip s L = Y * w * (strip s L * w) := by linear_combination -strip s L * eq
        _ ≤ Y * w * σ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dx.le) (by positivity)
    have op : 0 < overhead s L := Real.exp_pos _
    have cap := hcap.trans H.word_bound
    calc
      _ ≤ N * (overhead s L * q * (X / σ)) :=
        mul_le_mul_of_nonneg_left (H.charge_le hX hσ hq hm hν hnodes hsamples) hN
      _ ≤ overhead s L * (overhead s L * q * (Y / strip s L * w)) := by gcongr
      _ = _ := by ring
  · intro N _ hcap
    exact H.leakage apos ha hσ hcap

/- Summing over scales: strip errors decay by a factor of 2, and
the square-root terms grow geometrically with last term 1. -/

lemma level_mono : Monotone (level s L) := by
  have hs := H.s_pos
  intro i j hij
  unfold level
  apply mul_le_mul_of_nonneg_right _ H.L_pos.le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hij

lemma le_level (i : ℕ) : L ≤ level s L i := by
  have := H.level_mono (Nat.zero_le i)
  simpa only [level, pow_zero, one_mul] using this

lemma strip_step (i : ℕ) :
    2 * strip s (level s L (i+1)) ≤ strip s (level s L i) := by
  have hs := H.s_pos
  have h : 128 * s^2 ≤ level s L i := by
    refine (le_trans ?_ (H.base_bound (show 2 ≤ 4 by decide))).trans ?_
    · gcongr; norm_num
    · exact (div_le_self H.L_pos.le
        (one_le_mul_of_one_le_of_one_le (by norm_num) H.s_one)).trans (H.le_level i)
  rw [level_succ]
  calc
    _ ≤ exp 1 * strip s ((1 + 1 / (8*s)) * level s L i) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [strip, strip, ← Real.exp_add, Real.exp_le_exp]
      field_simp
      linarith

lemma sum_strip (j : ℕ) :
    (∑ i ∈ Finset.range j, strip s (level s L i)) ≤ 2 * strip s L := by
  let f (i : ℕ) := 2 * strip s (level s L i)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f i - f (i+1)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold f
      linarith [H.strip_step i]
    _ = f 0 - f j := Finset.sum_range_sub' f j
    _ ≤ _ := by
      unfold f
      rw [show level s L 0 = L from by simp [level]]
      exact sub_le_self _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)

lemma sqrt_step (Y : ℝ) (i : ℕ) :
    sqrt (level s L i / Y) ≤
      32*s * sqrt (level s L (i+1) / Y) - 32*s * sqrt (level s L i / Y) := by
  have hs := H.s_pos
  have a : 1 + 1 / (32*s) ≤ sqrt (1 + 1 / (8*s)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    field_simp
    linarith [H.s_one]
  have b : 1 ≤ 32*s * sqrt (1 + 1 / (8*s)) - 32*s := by
    rw [← le_sub_iff_add_le'] at a
    rw [div_le_iff₀ (by positivity)] at a
    linarith
  rw [level_succ, mul_div_assoc, Real.sqrt_mul (by positivity)]
  rw [← mul_assoc, ← sub_mul]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) b

lemma sum_sqrt (j : ℕ) :
    (∑ i ∈ Finset.range j, sqrt (level s L i / level s L j)) ≤ 32*s := by
  have hs := H.s_pos
  let f (i : ℕ) := 32*s * sqrt (level s L i / level s L j)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f (i+1) - f i) :=
      Finset.sum_le_sum (fun i _ => H.sqrt_step _ i)
    _ = f j - f 0 := Finset.sum_range_sub f j
    _ ≤ 32*s := by
      unfold f
      rw [div_self (H.L_pos.trans_le (H.le_level j)).ne', Real.sqrt_one, mul_one]
      exact sub_le_self _ (by positivity)

lemma schedule {a : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R) (j : ℕ) :
    ScheduledWithLowerBound s a L j := by
  let Y := level s L j
  let w (i : ℕ) := sqrt (level s L i / Y)
  let σ (i : ℕ) := strip s (level s L i) + strip s L * w i
  have yp : 0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp : 0 < strip s L := Real.exp_pos _
  have wo : (∑ i ∈ Finset.range j, w i) + 2 ≤ overhead s L := by
    refine le_trans ?_ (H.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have hw : (∑ i ∈ Finset.range j, w i) ≤ 32*s := H.sum_sqrt j
    linarith [H.s_one]
  refine ⟨σ, fun i => overhead s L ^ 2 * (Y / strip s L) * w i,
    fun i => overhead s L ^ 2 * σ i, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_add_of_nonneg_left (Real.exp_pos _).le
  · intro i hi
    exact H.funded apos ha (H.le_level i) (H.level_mono hi.le) rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ overhead s L ^ 2 * (Y / strip s L) * overhead s L := by
        gcongr; linarith
      _ = Y * (overhead s L ^ 3 / strip s L) := by ring
      _ ≤ Y * exp L := mul_le_mul_of_nonneg_left H.charge_budget yp.le
  · rw [← Finset.mul_sum]
    have hσ : (∑ i ∈ Finset.range j, σ i) ≤ overhead s L * strip s L := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * strip s L + strip s L * ∑ i ∈ Finset.range j, w i := by
          gcongr
          exact H.sum_strip j
        _ = ((∑ i ∈ Finset.range j, w i) + 2) * strip s L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right wo dp.le
    refine le_trans ?_ H.leak_budget
    rw [pow_succ _ 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ (sq_nonneg _)

end Large

/-- The budgets can be chosen with a lower bound on each interpolation parameter. -/
theorem scheduled_with_lower_bound {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    ScheduledWithLowerBound s a L j :=
  Large.schedule ⟨hs, hsR, hL⟩ apos ha j

/-- The required budgets exist, with explicit thresholds. -/
theorem scheduled {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    Scheduled s a L j := by
  obtain ⟨σ, h, ℓ, _, budgets⟩ := scheduled_with_lower_bound hs apos hsR ha hL j
  exact ⟨σ, h, ℓ, budgets⟩

end OAI.NumberTheory.ABC.Transport.Expansion
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_Shuttle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport with flexible indexing

Final API for Section 7.1. A `Shuttle` between lists can carry us between any of
their expansions of suitable common length. Construct it from one concrete `Ride`
using `Shuttle.of_ride`. Compose shuttles via `Shuttle.trans`.

`Routing.Shuttle` extends the construction to other transport relations and
height budgets. Effective abc uses it to control folding modulo primes.
-/

section

namespace OAI.NumberTheory.ABC.Transport

/-- Abstract laws for transport budgets, sufficient to assemble box expansion.
`ride x y h ℓ` is a certificate, at height budget `h` and leakage budget `ℓ`,
to move between lists `x` and `y`. Height budgets can be multidimensional.
In the ordinary transport instance (`Routing.plain`), `ride` is simply `Ride`. -/
structure Routing (G H : Type) [Mul G] [AddCommMonoid H] [Preorder H] where
  ride {ι : Type} [Fintype ι] (x y : ι → G) (h : H) (ℓ : ℝ) : Prop
  mono {ι : Type} [Fintype ι] {x y : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → h ≤ h' → ℓ ≤ ℓ' → ride x y h' ℓ'
  symm {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ride y x h ℓ
  trans {ι : Type} [Fintype ι] {x y z : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → ride y z h' ℓ' → ride x z (h + h') (ℓ + ℓ')
  reindex {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ∀ e f : κ ≃ ι, ride (x ∘ e) (y ∘ f) h ℓ
  of_match {ι : Type} [Fintype ι] {x y : ι → G} {ℓ : ℝ} :
    Match x y ℓ → ride x y 0 ℓ
  batch {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι × κ → G} {h : H} {ℓ : ℝ} :
    (∀ i, ride (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) → ride x y h ℓ
  leftTranslate {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    (∀ a b c : G, a * b * c = a * (b * c)) → ride x y h ℓ →
      ∀ g : G, ride (g * x ·) (g * y ·) h ℓ

section General

variable {G H ι κ τ : Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h' : H} {ℓ ℓ' : ℝ} {D E : ℕ}

variable {R : Routing G H}

theorem Routing.refl (R : Routing G H) (x : ι → G) : R.ride x x 0 0 :=
  R.of_match ⟨.refl _, by simp⟩

end General

/-! ## Specialization to integer transport matrices -/

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_ExpansionPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the transport path (§7.4)

For one step of the geometric grid, a word of simple-root moves reaches
each mask in the larger box. We index simultaneously by smaller and larger
box masks `g` and `u`, with an extra index for Hermite samples.

To follow the word to `u`, always start from `g`. By choice of the word,
the distribution at any prefix is insensitive (up to small matching
loss) to appending a short simple-root move. Thus, at each letter we may
temporarily append the node offsets required by the Hermite ride.

Finally, match the endpoints (`g * u`) to the larger box itself,
insensitive to left multiplication by `g`.

Iteration uses the budgets from `Schedule`. The word argument applies
to any routing, including the folded transports in effective abc.
-/

namespace OAI.NumberTheory.ABC.Transport.Expansion

open Filter
open Real (exp log)

section Word

variable {C : Type} [AddCommMonoid C] [Preorder C]

lemma batch_right {H : Type} [Group H] {R : Routing H C}
    {A B : Type} [Fintype A] [Fintype B]
    {x y : A × B → H} {h : C} {ℓ : ℝ}
    (hb : ∀ b, R.ride (fun a => x (a,b)) (fun a => y (a,b)) h ℓ) :
    R.ride x y h ℓ := by
  have r : R.ride (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    R.batch hb
  exact R.reindex r (Equiv.prodComm A B) (Equiv.prodComm A B)

end Word

end OAI.NumberTheory.ABC.Transport.Expansion
end

section
-- module Solutions.OAIQ844VE.Transcendence_Hermite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hermite interpolation in characteristic zero

The confluent Vandermonde system has independent rows and columns:
a polynomial of degree less than the number of jet conditions
is uniquely determined by the data and any data is realized.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Hermite

open Polynomial

variable {K ι : Type*} [Field K] [Fintype ι]

theorem sum_multiplicity_le (p : K[X]) {x : ι → K} (hx : Function.Injective x) :
    ∑ i, p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset, p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _

end OAI.NumberTheory.Transcendence.Hermite
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_HermiteMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral Hermite transport matrix

This is the node-change matrix for §7 (`transport:hermite`) with a
per-node change of input basis, to keep it integral.

Taylor sampling determines a polynomial of degree less than the total number
of sample slots, over any field, provided the nodes are distinct. For each
input slot we exhibit an integral polynomial of such degree: its samples vanish
at every other input node, and the samples for its own node give an invertible
triangular block. Our matrix consists of the samples of these polynomials at
the *output* nodes; in other words this implements the node change of the manuscript
after independent mixing at each input node.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

/-- A node number and Taylor order. -/
abbrev Slot (m ν : ℕ) := Fin m × Fin ν

variable {R : Type*} [CommRing R] {m ν : ℕ}

/-- Nodes `x + j`; `x` is the shift. Sample at these nodes through order `ν - 1`. -/
def sample (x : R) : R[X] →ₗ[R] (Slot m ν → R) :=
  LinearMap.pi fun j => (lcoeff R j.2.val).comp (taylor (x + j.1.val))

/-- Integral node-local basis polynomial. -/
def fundamental (R : Type*) [CommRing R] (j : Slot m ν) : R[X] :=
  (X - C (j.1.val : R)) ^ j.2.val *
    ∏ k ∈ Finset.univ.erase j.1, (X - C (k.val : R)) ^ ν

/-- The Hermite transport matrix from nodes starting at 0 to nodes starting at `x`. -/
def matrix (x : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => sample x (fundamental R j) i

lemma sample_apply (x : R) (f : R[X]) (j : Slot m ν) :
    sample x f j = (taylor (x + j.1.val) f).coeff j.2.val := rfl

variable {K : Type*} [Field K]

lemma zero_of_sample_zero
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (x : K) (f : K[X]) (hd : f.degree < (↑(m * ν) : WithBot ℕ))
    (hf : sample (m := m) (ν := ν) x f = 0) :
    f = 0 := by
  by_contra hn
  rw [degree_eq_natDegree hn, Nat.cast_lt] at hd
  have hinj' : Function.Injective (fun j : Fin m => x + (j.val : K)) :=
    fun _ _ e => hinj (add_left_cancel e)
  have ha := OAI.NumberTheory.Transcendence.Hermite.sum_multiplicity_le f hinj'
  refine (ha.trans_lt hd).not_ge ?_
  calc
    m * ν = ∑ _j : Fin m, ν := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      by_contra! hc
      have hz := congrFun hf (j, ⟨_, hc⟩)
      exact hn ((taylor_eq_zero _ _).mp (trailingCoeff_eq_zero.mp hz))

lemma matrix_map {S : Type*} [CommRing S] (x : R) (φ : R →+* S) :
    (matrix (m := m) (ν := ν) x).map φ = matrix (φ x) := by
  ext i j
  simp only [matrix, Matrix.map_apply, Matrix.of_apply, sample_apply, ← coeff_map,
    map_taylor, fundamental, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_prod, map_X, _root_.map_add, map_natCast φ, map_C]

lemma slot_bound (j : Slot m ν) : j.2.val + (m - 1) * ν < m * ν := by
  have hm : 0 < m := j.1.pos
  calc
    _ < ν + (m - 1) * ν := Nat.add_lt_add_right j.2.isLt _
    _ = _ := by rw [← one_add_mul, show 1 + (m - 1) = m by omega]

lemma fundamental_degree (j : Slot m ν) :
    (fundamental R j).degree < ↑(m * ν) := by
  have hx (i h : ℕ) : ((X - C (i : R)) ^ h).natDegree ≤ h :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left h (natDegree_X_sub_C_le (i : R)))
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  refine lt_of_le_of_lt ?_ (slot_bound j)
  exact natDegree_mul_le.trans (Nat.add_le_add (hx ..)
    ((natDegree_prod_le ..).trans <| (Finset.sum_le_sum fun i _ => hx i.val ν).trans (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)))

/-- Linear independence via dual functionals separating pivots of any given weight
while killing vectors of strictly higher weight. -/
lemma independent_triangle {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module K M]
    {v : ι → M} (w : ι → ℕ) (d : ι → M →ₗ[K] K)
    (diag : ∀ i, d i (v i) ≠ 0) (off : ∀ i j, i ≠ j → w i ≤ w j → d i (v j) = 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  induction i using (measure w).wf.induction with
  | h i ih =>
    have hi := congrArg (d i) h
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_] at hi
    · exact (mul_eq_zero.mp hi).resolve_right (diag i)
    · intro j _ hj
      rcases lt_or_ge (w j) (w i) with hj' | hj'
      · rw [ih j hj', zero_mul]
      · rw [off i j (Ne.symm hj) hj', mul_zero]

/-- Taylor sampling restricted by degree. -/
def sampleLT (x : R) : degreeLT R (m * ν) →ₗ[R] (Slot m ν → R) :=
  (sample x).comp (degreeLT R (m * ν)).subtype

lemma ker_sampleLT (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (sampleLT (ν := ν) (m := m) x).ker = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun f h =>
    Subtype.ext (zero_of_sample_zero hinj x _ (mem_degreeLT.mp f.2) h)

end OAI.NumberTheory.ABC.Transport.Hermite
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_HermiteHeight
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

lemma factor {x A B k : ℝ} {p : ℝ[X]} (hp : Bound x p B)
    (h : 1 + |x - k| ≤ A) :
    Bound x ((X - C k) * p) (A * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  intro d
  rw [taylor_mul, map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub,
    add_mul, coeff_add, coeff_C_mul]
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [add_mul, one_mul, abs_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
  cases d with
  | zero => simpa using hB
  | succ d => simpa only [coeff_X_mul] using hp d

lemma factor_pow {x A k : ℝ} {p : ℝ[X]} {b : ℕ} (hp : Bound x p (A ^ b))
    (h : 1 + |x - k| ≤ A) (r : ℕ) :
    Bound x ((X - C k) ^ r * p) (A ^ (r + b)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, pow_succ']
    exact factor ih h

lemma fundamental_bound {x A : ℝ} (h : ∀ i : Fin m, 1 + |x - i.val| ≤ A)
    (j : Slot m ν) :
    Bound x (fundamental ℝ j) (A ^ (m * ν)) := by
  have prod (s : Finset (Fin m)) :
      Bound x (∏ i ∈ s, (X - C (i.val : ℝ)) ^ ν) (A ^ (s.card * ν)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero]
      intro d
      rw [taylor_one, coeff_C]
      split <;> simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
      exact factor_pow ih (h i) ν
  intro d
  refine (factor_pow (prod _) (h j.1) j.2.val d).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_right₀ ((le_add_of_nonneg_right (abs_nonneg _)).trans (h j.1))
    (slot_bound j).le

lemma matrix_height (t : ℤ) (i : Slot m ν) :
    ∑ j : Slot m ν, |((matrix t i j : ℤ) : ℝ)| ≤
      Real.exp (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) := by
  let A := 2 + (m : ℝ) + |(t : ℝ)|
  have hA : 2 ≤ A :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  have h (k : Fin m) : 1 + |(t : ℝ) + i.1.val - k.val| ≤ A := by
    have bd (j : Fin m) : (j.val : ℝ) < m := Nat.cast_lt.mpr j.isLt
    dsimp [A]
    rw [← le_sub_iff_add_le', abs_le]
    constructor
    · linarith only [bd k, Nat.cast_nonneg (α := ℝ) i.1.val, neg_le_abs (t : ℝ)]
    · linarith only [bd i.1, Nat.cast_nonneg (α := ℝ) k.val, le_abs_self (t : ℝ)]
  have unit (j : Slot m ν) : |((matrix t i j : ℤ) : ℝ)| ≤ A ^ (m * ν) := by
    change |(matrix t).map (Int.castRingHom ℝ) i j| ≤ _
    rw [matrix_map]
    exact fundamental_bound h j _
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hA _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  refine (mul_le_mul_of_nonneg_right size (pow_nonneg hpos.le _)).trans ?_
  rw [← pow_add, show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log hpos]
  exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hA) (by omega)

end OAI.NumberTheory.ABC.Transport.Hermite
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_HermiteLeakage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

open Module (finrank)

/-- A line of packets with sections and polynomial lifting at 0.
`η` is a bound for the relative increase in packet dimension needed
to accommodate Taylor coefficients of the lifts. -/
structure Line (K V B : Type) [Field K] [Fintype V]
    [Fintype B] [DecidableEq B] (ν D : ℕ) (η : ℝ) where
  F : ℤ → Matrix V B K
  π : Matrix B V K
  left_inv (z) : π * F z = 1
  plus : ℤ → Submodule K (V → K)
  sub (z) : LinearMap.range (F z).mulVecLin ≤ plus z
  size (z) : (finrank K (plus z) : ℝ) ≤ (1 + η) * Fintype.card B
  w : B → V → K[X]
  degree (b v) : (w b v).natDegree ≤ D
  constantCoeff (b v) : (w b v).coeff 0 = F 0 v b
  samples (b) (z : ℤ) (h : ℕ) : h < ν →
    (fun v => (taylor (z : K) (w b v)).coeff h) ∈ plus z

namespace Line

variable {K V B : Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D : ℕ} {η : ℝ} (L : Line K V B ν D η)

lemma col_mem (z : ℤ) (b : B) : (L.F z).col b ∈ L.plus z :=
  L.sub z ⟨_, (L.F z).mulVec_single_one b⟩

lemma project_col (z : ℤ) (b : B) :
    L.π.mulVecLin ((L.F z).col b) = Pi.single b 1 := by
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, L.left_inv,
    Matrix.one_mulVec]

variable (m : ℕ)

/-- Stack samples slot-by-slot for vector-valued polynomials. -/
def stack (t : ℤ) :
    (V → degreeLT K (m * ν)) →ₗ[K] (Slot m ν → V → K) :=
  LinearMap.pi fun i => LinearMap.pi fun v =>
    (LinearMap.proj i).comp ((sampleLT (t : K)).comp (LinearMap.proj v))

omit [Fintype V] in
lemma stack_apply (t : ℤ) (f : V → degreeLT K (m * ν)) (i : Slot m ν) (v : V) :
    stack m t f i v = sample (t : K) (f v) i := rfl

omit [Fintype V] in
lemma stack_ker (t : ℤ) (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (stack (ν := ν) (K := K) (V := V) m t).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  funext v
  exact LinearMap.ker_eq_bot'.mp (ker_sampleLT hinj (t : K)) (f v)
    (funext fun i => congrFun (congrFun hf i) v)

/-- Slotwise sum of enlarged packets. -/
def plusSpace (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  Submodule.pi Set.univ fun i => L.plus (t + i.1.val)

/-- Sampled after translation; required to be in `plusSpace` before translation. -/
def transported (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  ((L.plusSpace m 0).comap (stack m 0)).map (stack m t)

lemma plusSpace_size (t : ℤ) :
    (finrank K (L.plusSpace m t) : ℝ) ≤ ↑(m * ν) * ((1 + η) * Fintype.card B) := by
  let f : (L.plusSpace m t) →ₗ[K] ((i : Slot m ν) → L.plus (t + i.1.val)) :=
    LinearMap.pi fun i =>
      ((LinearMap.proj i).comp (L.plusSpace m t).subtype).codRestrict _ fun x =>
        Submodule.mem_pi.mp x.2 i (Set.mem_univ _)
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  refine (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hi)).trans ?_
  rw [Module.finrank_pi_fintype, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _ => L.size _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Slot]

lemma transported_size (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    finrank K (L.transported m t) ≤ finrank K (L.plusSpace m 0) := by
  have := Module.Finite.equiv (degreeLTEquiv K (m * ν)).symm
  refine (Submodule.finrank_map_le ..).trans (LinearMap.finrank_le_finrank_of_injective
    (f := (stack m 0).restrict (fun _ h => h)) ?_)
  intro _ _ h
  exact Subtype.ext (LinearMap.ker_eq_bot.mp (stack_ker m 0 hinj) (congrArg Subtype.val h))

/-- Shift the lifts by monomials, keeping total degree below the sample count. -/
def family (j : Fin (m * ν - D) × B) (v : V) : degreeLT K (m * ν) :=
  ⟨X ^ j.1.val * L.w j.2 v, mem_degreeLT.mpr <|
    degree_le_natDegree.trans_lt <| Nat.cast_lt.mpr <| natDegree_mul_le.trans_lt <| by
      rw [natDegree_X_pow]
      exact (Nat.add_le_add_left (L.degree _ _) _).trans_lt (by have := j.1.isLt; omega)⟩

lemma family_mem (t : ℤ) (j : Fin (m * ν - D) × B) :
    stack m t (L.family m j) ∈ L.plusSpace m t := by
  refine Submodule.mem_pi.mpr fun i _ => ?_
  let z : ℤ := t + i.1.val
  have eq : stack m t (L.family m j) i =
      ∑ d ∈ Finset.HasAntidiagonal.antidiagonal i.2.val, (taylor (z : K) (X ^ j.1.val)).coeff d.1 •
        (fun v => (taylor (z : K) (L.w j.2 v)).coeff d.2) := by
    funext v
    simp only [stack_apply, sample_apply, family, taylor_mul, coeff_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, z, Int.cast_add, Int.cast_natCast]
  rw [eq]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (L.samples _ _ _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  exact lt_of_le_of_lt ((Nat.le_add_left _ _).trans_eq this) i.2.isLt

/-- Joint space bounding the columns of the discrepancy. -/
def joint (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  L.transported m t ⊔ L.plusSpace m t

def project : (Slot m ν → V → K) →ₗ[K] (Slot m ν → B → K) :=
  L.π.mulVecLin.compLeft _

lemma project_joint (t : ℤ) : (L.joint m t).map (L.project m) = ⊤ := by
  apply top_unique
  intro y _
  refine ⟨(fun i => (L.F (t + i.1.val)).mulVec (y i)),
    Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ => L.sub _ ⟨_, rfl⟩), ?_⟩
  funext i
  change L.π.mulVec ((L.F _).mulVec (y i)) = y i
  rw [Matrix.mulVec_mulVec, L.left_inv, Matrix.one_mulVec]

end Line
end OAI.NumberTheory.ABC.Transport.Hermite
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_HermiteMain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the Hermite move

Apply the integral matrix and leakage lemmas from this directory with
aperture growth coming from strong packets; this proves `Hermite.Spec`.
Our node count is chosen via the aperture budget alone (rather than
defining it in terms of the multiplicity); only multiplicity grows with q.
-/

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Filter

variable {s m ν q : ℕ} {a σ : ℝ}

/-- The numerical conditions needed for applying the leakage bound. -/
structure Fits (s : ℕ) (a σ : ℝ) (q m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (s : ℝ)^3)
  large : (s : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : 4 * (s : ℝ)^2 * q ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν)

/-- Hermite parameters with an explicit lower bound on `q`. -/
lemma choose_parameters (hs : 2 ≤ s) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) (hq' : (s : ℝ)^3 ≤ σ * q) :
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ Fits s a σ q m ν := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := (by norm_num : (1 : ℝ) ≤ 2).trans hs2
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have hσ1 : σ ≤ 1 := hσ'.trans ((div_le_self ha.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs1))).trans ha1)
  have hq := hs2.trans ((le_self_pow₀ hs1 (by decide)).trans hq')
  let m := ⌈2 / σ^2⌉₊
  let ν := ⌊σ * q⌋₊
  have hm : 2 / σ^2 ≤ (m : ℝ) := Nat.le_ceil _
  have hν : σ * q / 2 ≤ (ν : ℝ) := by
    have hl : σ * q < (ν : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hq, hl]
  refine ⟨m, ν, Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm),
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hq]) hν),
    ?_, hσ, hσ', hq', Nat.floor_le (by positivity), ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [div_add_one (by positivity : σ^2 ≠ 0)]
    exact div_le_div_of_nonneg_right
      (by linarith only [pow_le_one₀ hσ.le hσ1 (n := 2), one_le_pow₀ hs1 (n := 2)])
      (by positivity)
  · calc
      4 * (s : ℝ)^2 * q = 2 * 2 * (s : ℝ)^2 * q := by norm_num
      _ ≤ 2 * s * (s : ℝ)^2 * q := by gcongr
      _ = (2 * (s : ℝ)^3 * σ / 1) * (2 / σ^2 * (σ * q / 2)) := by
        field_simp
      _ ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν) := by gcongr

end OAI.NumberTheory.ABC.Transport.Hermite
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Determinant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Further weight bounds

Weighted bounds for determinants, extracting p-th roots, and
restricting to base slots when degree is small. For §3.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ ι R : Type*} [CommRing R] {p s : ℕ}
variable {w : σ → ℝ} {f : MvPolynomial σ R} {d : ℝ}

section
variable [Fact p.Prime] [CharP R p] [IsDomain R]

theorem smul_mem_support_frobenius {m : σ →₀ ℕ} :
    p • m ∈ (f ^ p).support ↔ m ∈ f.support := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  rw [← map_frobenius_expand, mem_support_iff, coeff_map,
    coeff_expand_smul _ hp, frobenius_def, pow_ne_zero_iff hp, mem_support_iff]

end

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ844VE.ABC_Zero_Difference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterating an infinitesimal translation

Finite-difference trick for computing a p-th iterate from a p-fold
translation in characteristic p.
-/

section

namespace OAI.NumberTheory.ABC.Zero
open Polynomial fwdDiff

variable {A M R : Type*} [AddCommMonoid M] [CommRing R]

/-- Over a ring of characteristic p, p forward differences give
one forward difference in p times the original direction. -/
theorem iterate_diff_p (p : ℕ) [Fact p.Prime] [CharP R p] (h : M)
    (f : M → R) (x : M) :
    (Δ_[h])^[p] f x = f (x + p • h) - f x := by
  have hp : p.Prime := Fact.out
  rw [shift_eq_sum_fwdDiff_iter h f, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk'
    rw [nsmul_eq_mul,
      (CharP.cast_eq_zero_iff R p _).mpr
        (hp.dvd_choose_self hk' (Finset.mem_range.mp hk)),
      zero_mul]
  · intro bad; exact (bad (Finset.mem_range.mpr hp.pos)).elim

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ844VE.ABC_Zero_Statement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# High-index projection statements

The lemma on projection of points of high index (paper §3, `wit:zero`).
We use integer `A`, `δ = 1` and perfect field of characteristic `p`.
`BadBound` is the univariate consequence needed for the construction
of the probes. No algebraic closure is needed here.

For proofs see `ABC.Zero.Main`.
-/

section

namespace OAI.NumberTheory.ABC.Zero

open OAI.NumberTheory.ABC.Witt Filter

/-- Cost of a single-variable slot elimination. -/
def jump (a : ℕ) := (a + 1) * a

/-- Cost of reducing the level by one on `b` variables. -/
def rise (b a : ℕ) := 2 * (b + 1) * jump^[b] a

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ844VE.ABC_Zero_Root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# p-th powers from a frame of derivations

Purely algebraic input for the Frobenius root step (§3 high-index projection).
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.ABC.Zero

open MvPolynomial

variable {σ K : Type*} [Fintype σ] [Field K]
local notation "R" => MvPolynomial σ K

/-- Criterion for a polynomial to be a p-th power. -/
theorem root_of_pderiv (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (f : R) (h : ∀ i : σ, pderiv i f = 0) :
    ∃ g : R, g ^ p = f := by
  apply RingHom.mem_range (f := frobenius R p) |>.mp
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have dvd (i : σ) : p ∣ m i := by
    by_cases rz : m i = 0
    · rw [rz]; exact dvd_zero p
    have t := congrArg (fun q => MvPolynomial.coeff (m - Finsupp.single i 1) q) (h i)
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel rz,
      MvPolynomial.coeff_zero, ← Nat.cast_add_one]
      at t
    have val : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [val] at t
    exact (CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp t).resolve_left (mem_support_iff.mp hm))
  choose u hu using dvd
  let n := Finsupp.equivFunOnFinite.symm u
  have he : p • n = m := by
    ext i
    simpa [n] using (hu i).symm
  obtain ⟨c, hc⟩ := (frobeniusEquiv K p).surjective (f.coeff m)
  change c ^ p = _ at hc
  exact RingHom.mem_range.mpr ⟨monomial n c, by rw [frobenius_def, monomial_pow, he, hc]⟩

/-- Over a perfect field of positive characteristic, a polynomial killed
by derivations framing the tangent space at zero is a p-th power. -/
theorem root_of_frame [DecidableEq σ]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (D : σ → Derivation K R R)
    (hD : ∀ i j, constantCoeff (D i (X j)) = if i = j then 1 else 0)
    (f : R) (h : ∀ i : σ, D i f = 0) :
    ∃ g : R, g ^ p = f := by
  apply root_of_pderiv
  let M := Matrix.of (fun i j => D i (X j))
  have hn : M.det ≠ 0 := by
    have e : constantCoeff.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hD i j
    apply mt (congrArg constantCoeff)
    rw [map_zero, RingHom.map_det, e, Matrix.det_one]
    exact one_ne_zero
  intro i
  let L := ∑ j, M.adjugate i j • D j
  have hap (g : R) : L g = ∑ j, M.adjugate i j * D j g := by
    dsimp [L]
    induction Finset.univ (α := σ) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
        Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
  have he : L = M.det • pderiv i := by
    apply derivation_ext
    intro j
    rw [hap]
    change (M.adjugate * M) i j = _
    rw [M.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, Derivation.smul_apply,
      pderiv_X, Pi.single_apply]
    simp [eq_comm]
  have hz : L f = 0 := by simp [hap, h]
  rw [he, Derivation.smul_apply, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ844VE.ABC_Zero_Wronskian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A Wronskian over a domain

General algebra input for the elimination step in the high-index
projection estimate (§3). In particular no characteristic-zero hypothesis.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.ABC.Zero

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If a square determinant of consecutive derivative rows vanishes,
all the (even higher) derivative rows admit a common annihilator. -/
theorem wronskian_kernel [IsDomain S] (D : Derivation R S S) {n : ℕ}
    (v : ℕ → Fin n → S) (hv : ∀ i j, D (v i j) = v (i + 1) j)
    (hzero : (Matrix.of (fun i : Fin n => v i.val)).det = 0) :
    ∃ x : Fin n → S, x ≠ 0 ∧ ∀ i : ℕ, v i ⬝ᵥ x = 0 := by
  classical
  let M := Matrix.of (fun i : Fin n => v i.val)
  obtain ⟨y, hy, hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => y i ≠ 0))
    Fin.val (by simpa [Function.ne_iff, Finset.Nonempty] using hy)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
  -- Row k depends (over the fraction field) on rows i<k.
  let ann (x : Fin n → S) := ∀ i : ℕ, i ≤ k.val → v i ⬝ᵥ x = 0
  have dep (x : Fin n → S) (h : ∀ i : ℕ, i < k.val → v i ⬝ᵥ x = 0) : ann x := by
    have t : y ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_mulVec, hyM, zero_dotProduct]
    change ∑ i : Fin n, y i * (v i.val ⬝ᵥ x) = 0 at t
    rw [Finset.sum_eq_single k] at t
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact (mul_eq_zero.mp t).resolve_left hk
      · exact h i lt
    · intro i _ hi
      by_cases hz : y i = 0
      · rw [hz, zero_mul]
      · rw [h i.val (lt_of_le_of_ne (hmax i hz) (by omega)), mul_zero]
    · simp
  have leib (i : ℕ) (x : Fin n → S) :
      D (v i ⬝ᵥ x) = v i ⬝ᵥ (D ∘ x) + v (i + 1) ⬝ᵥ x := by
    simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, hv, Finset.sum_add_distrib,
      Function.comp_apply]
    simp [mul_comm]
  -- Thus the joint annihilator is stable under D.
  have stable (x : Fin n → S) (h : ann x) : ann (D ∘ x) := by
    apply dep
    intro i hi
    have e := leib i x
    rwa [h i hi.le, map_zero, h (i + 1) hi, add_zero, eq_comm] at e
  have all (i : ℕ) (x : Fin n → S) (h : ann x) : v i ⬝ᵥ x = 0 := by
    induction i generalizing x with
    | zero => exact h 0 (Nat.zero_le _)
    | succ i ih =>
      have e := leib i x
      rwa [ih x h, map_zero, ih _ (stable x h), zero_add, eq_comm] at e
  obtain ⟨x, hx, hxM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  exact ⟨x, hx, fun i => all i x (fun j hj => congrFun hxM ⟨j, lt_of_le_of_lt hj k.isLt⟩)⟩

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ844VE.ABC_Zero_Eliminate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elimination

One step of §3's projection lemma: start at level `k`, with a nonzero
polynomial of degree `a * p^k` or less and index ≥ `p^k` at the points
of interest. End at level `k - 1`, with `a` changed to
`rise (Fintype.card σ) a`. We **keep the full Witt length**.

First obtain a polynomial killed by the derivations in slot `k`,
at controlled cost in index, and raise it to a power (`eliminate_all`).
Second, cheaply obtain a polynomial killed by the base
derivations (`kill_base`). This lets us take a p-th root and
conclude (`descend`).
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {d r : ℝ}

local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

variable [CharP K p] {k l : Fin s} {a : ℕ}

theorem double_le_jump (a : ℕ) : a + a ≤ jump a := by
  cases a with
  | zero => simp [jump]
  | succ a =>
    rw [jump, ← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)

theorem double_iterate_le_rise (n a : ℕ) : 2 * jump^[n] a ≤ rise n a :=
  Nat.mul_le_mul_right _ (by omega)

end OAI.NumberTheory.ABC.Zero
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Zero_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projection of points of high index

Section 3, high-index projection lemma (`wit:zero`).
For the interface and specialization see `ABC.Zero.Statement`.
Proofs: `projection` and `badBound`. In particular:

* A nonzero scalar polynomial on finitely many Witt variables, length `s ≥ 1`,
  of degree at most `a * p^(s-1)`, cannot have index ≥ `p^(s-1)` at points
  whose bases are sufficiently generic: a nonzero ordinary polynomial of bounded
  degree vanishes on those bases. Here `a` is a natural number, the
  characteristic `p` is large in terms of `a`, `s` and the number of variables,
  and we work over a perfect field.
* The single-Witt-variable
  consequence bounds the number of distinct bases by `(8 * a) ^ (2 ^ s)`.
* Thus we use the manuscript's `δ = 1`; the existence result for
  other thresholds `δ > 0` would follow by taking a fixed power first.
  For a single variable our degree recursion at `δ = 1` agrees with
  (`wit:recursion`) for the integral initial `a`. We do not target
  the specific quantitative recursion for general `δ`.

## Proof overview

Degree and index as in §2: use polynomial weights, cost `p^k` for
each variable's slot `k`, with degree bound an upper weight bound
and high index at `z` a lower weight bound after translating by `z`.
Invariant derivatives are defined using formal Witt translation
(`ABC.Witt.Translate`). They commute, and lower degree and cost
index according to weight (`ABC.Witt.TranslateBounds`).

Our proof of (`wit:zero`) follows the manuscript's strategy (determinant
elimination and then extraction of p-th powers) but makes some changes:
rather than successively shortening the Witt length, we retain all
slots, but decrease the working level `k` from `s-1` to zero. We work
with tangent derivations `D` (particular invariant derivatives), one
for each variable-slot pair, instead of ordinary coordinate expansions.

* `Tangent`: Iterating such a derivation p times gives the one for the
  next slot, when there is one. We prove this with the finite difference
  operator (`Difference`): its p-th iterate, for a translation by
  the pure-slot pulse with value `t`, has `t^p` coefficient corresponding
  to p-fold composed derivation; on the other hand it's one difference for
  the translation by p times that pulse, i.e. by a pulse in the next slot
  with value `t^p`. Also, if all base tangents kill a polynomial then
  it's a p-th power: all tangents kill it by the iterate identity, and
  they give a frame at zero (`Root`).
* `Eliminate`: Suppose at level `k > 0` we have a nonzero polynomial
  of degree ≤ `a * p^k` with index ≥ `p^k` on points of interest.
  To eliminate a variable's level-`k` tangent `Q`, take `D` one level
  below, so `Q = D^[p]`. We pass from a polynomial `f` to the
  Wronskian (for `D`) of the sequence `Q^[j] f` through last nonzero.
  This is killed by `Q` (column shift) and nonzero (`Wronskian`:
  if zero then all higher derivative rows share a common annihilator;
  impossible since the rows for orders divisible by `p` give a triangular
  invertible matrix over the fraction field). This determinant uses a
  bounded number of rows/columns due to degree. Its first column retains the
  index bound up to a cost proportional to `p^(k-1)`. See also
  `Bounds` for elementary weight bounds.
  After all variables the polynomial has all level-`k` tangents killed
  and index ≥ `p^k/2` if `p` is large. Raise it to the power
  `2 * (b+1)`, for `b` variables. Next apply base tangents repeatedly
  while the polynomial stays nonzero. Since their `p^k` iterates kill
  this polynomial, this costs ≤ `b * p^k` in index. We can then take
  a p-th root. Now we are at level `k-1`, index ≥ `p^(k-1)`,
  degree ≤ `rise b a * p^(k-1)`.
* This file: iterate down to level zero. The resulting degree bound
  implies the polynomial depends only on bases; this solves the
  projection problem. For one variable, count roots.

Each step during the descent is a polynomial identity or bound at
fixed `p`, with explicit dependence on constants. The sufficiently-large-`p`
threshold is taken uniformly, even with coefficients depending on `p`.
-/

section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial

variable {σ K : Type*} [Fintype σ] [Field K]
variable {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]

theorem le_jump_iter (n a : ℕ) : a ≤ jump^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))

theorem le_rise_iter (b n a : ℕ) : a ≤ (rise b)^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans (le_trans (le_jump_iter b _) (le_trans ?_ (double_iterate_le_rise ..)))
    omega

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_GrowthComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Growth comparisons and standard part

For a nonnegative scale `H`, `Modest H x` means `x = O(H)`, `Little H x`
means `x = o(H)`, and `Minor H x` means `x ≤ o(H)`. `Limited` and `Tiny`
specialize boundedness and infinitesimality to scale one. `Unlimited x`
requires `x` to exceed every standard natural number.

The standard part `st x` defaults to zero outside the limited elements.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open ArchimedeanClass

variable {K : Type*}

/-- Positive unlimited (also used at a natural-number sort). -/
def Unlimited [LT K] [NatCast K] (x : K) := ∀ n : ℕ, (n : K) < x

section
variable [AddMonoidWithOne K] [Preorder K] {x y : K}

lemma Unlimited.pos (h : Unlimited x) : 0 < x := by simpa using h 0
lemma Unlimited.nonneg (h : Unlimited x) : 0 ≤ x := h.pos.le
lemma Unlimited.one_lt (h : Unlimited x) : 1 < x := by simpa using h 1

lemma Unlimited.mono (h : Unlimited x) (hxy : x ≤ y) : Unlimited y :=
  fun n => (h n).trans_le hxy

end

variable [Field K] [LinearOrder K]

def Limited [IsStrictOrderedRing K] (x : K) := ∃ n : ℕ, |x| ≤ (n : K)

def Modest [IsStrictOrderedRing K] (H x : K) := ∃ n : ℕ, |x| ≤ n * H
def Little [IsStrictOrderedRing K] (H x : K) := ∀ n : ℕ, n * |x| ≤ H
def Minor [IsStrictOrderedRing K] (H x : K) := ∀ n : ℕ, n * x ≤ H
variable [IsStrictOrderedRing K]

variable {H H' x y z : K}
variable {ι : Type*} {s : Finset ι} {f : ι → K}

lemma modest_iff_mk (hH : 0 ≤ H) : Modest H x ↔ mk H ≤ mk x := by
  simp only [Modest, mk_le_mk, abs_of_nonneg hH, nsmul_eq_mul]

@[simp] lemma modest_one_iff : Modest 1 x ↔ Limited x := by
  simp only [Modest, Limited, mul_one]

lemma limited_iff_mk : Limited x ↔ 0 ≤ mk x := by
  rw [← modest_one_iff, modest_iff_mk zero_le_one, mk_one]

lemma Unlimited.gt_abs (h : Unlimited x) (hy : Limited y) : |y| < x := by
  obtain ⟨n, hn⟩ := hy
  exact hn.trans_lt (h n)

lemma Unlimited.gt (h : Unlimited x) (hy : Limited y) : y < x :=
  (le_abs_self y).trans_lt (h.gt_abs hy)

/-! ## Modest -/

namespace Modest

lemma zero : Modest H 0 := ⟨0, by simp⟩
lemma self (hH : 0 ≤ H) : Modest H H := ⟨1, by simp [abs_of_nonneg hH]⟩

lemma of_abs_le (hx : Modest H x) (hy : |y| ≤ |x|) : Modest H y :=
  hx.imp fun _ => le_trans hy

lemma of_le (hx : Modest H x) (hy : 0 ≤ y) (hyx : y ≤ x) : Modest H y :=
  hx.of_abs_le (by rw [abs_of_nonneg hy]; exact hyx.trans (le_abs_self x))

lemma mono (hx : Modest H x) (h : H ≤ H') : Modest H' x :=
  hx.imp fun n hn => hn.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))

lemma abs (hx : Modest H x) : Modest H |x| := hx.of_abs_le (abs_abs x).le
lemma neg (hx : Modest H x) : Modest H (-x) := hx.of_abs_le (abs_neg x).le

lemma add (hx : Modest H x) (hy : Modest H y) : Modest H (x + y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  refine ⟨n + m, ?_⟩
  rw [Nat.cast_add, add_mul]
  exact (abs_add_le x y).trans (add_le_add hn hm)

lemma mul (hx : Modest H x) (hy : Modest H' y) : Modest (H * H') (x * y) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  refine ⟨n * m, ?_⟩
  rw [abs_mul, Nat.cast_mul, mul_mul_mul_comm (n : K) (m : K)]
  exact mul_le_mul hn hm (abs_nonneg y) ((abs_nonneg x).trans hn)


lemma mul_limited (hx : Modest H x) (hy : Limited y) : Modest H (x * y) := by
  simpa only [mul_one] using hx.mul (modest_one_iff.mpr hy)

lemma sum (h : ∀ i ∈ s, Modest H (f i)) : Modest H (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Modest H) (fun _ _ => add) zero h

end Modest


/-! ## Limited -/

lemma Limited.modest_one (hx : Limited x) : Modest 1 x := modest_one_iff.mpr hx

lemma Limited.modest_of_one_le (hx : Limited x) (hH : 1 ≤ H) : Modest H x :=
  hx.modest_one.mono hH

lemma Limited.mul_modest (hx : Limited x) (hy : Modest H y) : Modest H (x * y) := by
  rw [mul_comm]
  exact hy.mul_limited hx

namespace Limited

lemma zero : Limited (0 : K) := modest_one_iff.mp Modest.zero
lemma one : Limited (1 : K) := modest_one_iff.mp (Modest.self zero_le_one)
lemma natCast (n : ℕ) : Limited (n : K) := limited_iff_mk.mpr (mk_natCast_nonneg n)
lemma intCast (n : ℤ) : Limited (n : K) := limited_iff_mk.mpr (mk_intCast_nonneg n)
lemma ratCast (q : ℚ) : Limited (q : K) := limited_iff_mk.mpr (mk_ratCast_nonneg q)
lemma ofNat (n : ℕ) [n.AtLeastTwo] : Limited (ofNat(n) : K) := natCast n

lemma of_abs_le (hx : Limited x) (hy : |y| ≤ |x|) : Limited y :=
  modest_one_iff.mp (hx.modest_one.of_abs_le hy)

lemma of_le (hx : Limited x) (hy : 0 ≤ y) (hyx : y ≤ x) : Limited y :=
  modest_one_iff.mp (hx.modest_one.of_le hy hyx)

lemma abs (hx : Limited x) : Limited |x| := modest_one_iff.mp hx.modest_one.abs
lemma neg (hx : Limited x) : Limited (-x) := modest_one_iff.mp hx.modest_one.neg

lemma add (hx : Limited x) (hy : Limited y) : Limited (x + y) :=
  modest_one_iff.mp (hx.modest_one.add hy.modest_one)

lemma mul (hx : Limited x) (hy : Limited y) : Limited (x * y) :=
  modest_one_iff.mp (hx.modest_one.mul_limited hy)

lemma sum (h : ∀ i ∈ s, Limited (f i)) : Limited (∑ i ∈ s, f i) :=
  modest_one_iff.mp (Modest.sum (fun i hi => (h i hi).modest_one))

end Limited


/-! ## One-sided little-o -/

namespace Minor

lemma le (hx : Minor H x) : x ≤ H := by simpa using hx 1

lemma of_le (hx : Minor H x) (hy : y ≤ x) : Minor H y :=
  fun n => (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)).trans (hx n)

lemma add (hx : Minor H x) (hy : Minor H y) : Minor H (x + y) := by
  intro n
  have a := hx (2 * n)
  have b := hy (2 * n)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at a b
  rw [mul_add]
  linarith

end Minor

/-! ## Two-sided little-o -/

lemma Little.abs_minor (hx : Little H x) : Minor H |x| := hx
lemma Little.minor (hx : Little H x) : Minor H x := hx.abs_minor.of_le (le_abs_self x)

lemma Limited.little (hx : Limited x) (hH : Unlimited H) : Little H x :=
  fun n => (hH.gt ((Limited.natCast n).mul hx.abs)).le

/-! ## Standard part -/

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PrimitiveNormalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive normalization and reduction of homogeneous equations

This file proves the elementary valuation-theoretic facts for interpreting
the homogeneous contact test of the statement.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace HomogContact

variable {F : Type} [Field F] {ι : Type} {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-! ### Existence -/

/-- Normalize a finite-support vector at an entry of maximal valuation. -/
lemma normalize (v : Valuation F Γ) {u : ι → F} (s : Finset ι)
    (hs : Function.support u ⊆ s) (hn : (Function.support u).Nonempty) :
    ∃ i, u i ≠ 0 ∧ Primitive v (fun j => (u i)⁻¹ * u j) := by
  obtain ⟨j, hj⟩ := hn
  obtain ⟨i, -, hi⟩ := s.exists_max_image (v ∘ u) ⟨j, hs hj⟩
  have hpos : 0 < v (u i) :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hj)) (hi j (hs hj))
  have hne : u i ≠ 0 := (map_ne_zero v).mp hpos.ne'
  refine ⟨i, hne, fun k => ?_, i, by simp only [inv_mul_cancel₀ hne, map_one]⟩
  rw [map_mul, map_inv₀, inv_mul_le_one₀ hpos]
  by_cases h : u k = 0
  · rw [h, map_zero]
    exact hpos.le
  · exact hi k (hs h)

/-- Can normalize coefficient vectors even with scalars from the ground field. -/
theorem exists_primitiveScale (v : Valuation F Γ) (r : K →+* F)
    {p : MvPolynomial ι K} (hp : p ≠ 0) : ∃ a : K, PrimitiveScale v r p (r a) := by
  let u (m : ι →₀ ℕ) := r (p.coeff m)
  have hs : Function.support u = p.support := by
    ext m
    simp [u, MvPolynomial.mem_support_iff]
  have hne : (Function.support u).Nonempty := by
    rw [hs, Finset.coe_nonempty, MvPolynomial.support_nonempty]
    exact hp
  obtain ⟨m, -, hm⟩ := normalize v _ hs.subset hne
  exact ⟨(p.coeff m)⁻¹, by rw [map_inv₀]; exact hm⟩

/-! ### Independence of choices -/

variable {v : Valuation F Γ}

variable {r : K →+* F} {p : MvPolynomial ι K} {a b : F}

/-! ### Literal reduction -/

open MvPolynomial IsLocalRing

/-- The primitive coefficient-normalized equation has integral coefficients. -/
theorem PrimitiveScale.exists_lift (h : PrimitiveScale v r p a) :
    ∃ q : MvPolynomial ι v.valuationSubring, map v.valuationSubring.subtype q = C a * map r p := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  rw [coeff_C_mul, coeff_map]
  exact ⟨⟨_, h.1 m⟩, rfl⟩

variable {q : MvPolynomial ι v.valuationSubring}

lemma eval_lift (hq : map v.valuationSubring.subtype q = C a * map r p)
    (u : ι → v.valuationSubring) :
    v.valuationSubring.subtype (eval u q) = a * p.eval₂ r (v.valuationSubring.subtype ∘ u) := by
  rw [map_eval, hq, map_mul, eval_C, eval_map]

lemma PrimitiveScale.eval_le_one (h : PrimitiveScale v r p a) {u : ι → F}
    (hu : ∀ i, v (u i) ≤ 1) : v (a * p.eval₂ r u) ≤ 1 := by
  obtain ⟨q, hq⟩ := h.exists_lift
  let u' (i : ι) : v.valuationSubring := ⟨u i, hu i⟩
  change v (a * p.eval₂ r (v.valuationSubring.subtype ∘ u')) ≤ 1
  rw [← eval_lift hq]
  exact (eval u' q).property

end HomogContact

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Statements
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

/-- Geometric normal crossings, as in [CV]: crossings étale locally. -/
def HasNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)

def IsEffectiveCartier (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
    a ∈ (Γ(X, U))⁰ ∧ D.ideal U = Ideal.span {a}

def Canonical (π : X ⟶ sp k) (K : X.Modules) : Prop :=
  IsLine K ∧ ∃ (n : ℕ) (M : X.Modules),
    IsKaehlerDifferentialSheaf π M ∧ IsLocallyFreeOfRank M n ∧ IsExteriorPower M K n

def IsLogCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ K B, Canonical π K ∧ LineOf D B ∧ Nonempty (L ≅ tensor K B)

def logCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  Classical.epsilon (IsLogCanonicalBundle π D)

/-! ### Heights and counts -/

section Arithmetic
variable [NumberField k] {π : X ⟶ sp k} {L : X.Modules}

attribute [local instance] FieldOfDefinition.num

variable {F : Type} [Field F] [NumberField F] [Algebra k F]

/-- Use arbitrary bases at stalks, hence also in fibres. -/
abbrev StalkCoordinates (L : X.Modules) := ∀ x, stalk L x ≃ₗ[O x] O x

/-! ### Theorem A -/

end Arithmetic

/-! ### The exceptional locus -/

/-! ### Threshold -/

/-! ### Theorems B and C -/

attribute [local instance] FieldOfDefinition.num

/-! ### Setup

Further results to go with A, B, C; see `Setup` at the end.
-/

end OAI.NumberTheory.Vojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ProofSearchAlgorithms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two algorithms from a single proof search

A query carries either a prescribed constant or a request for a positive bound.
The answer gives a cut and a slack bound. The wrappers implement the two output
conventions and share a criterion for correctness and termination.
-/

section

namespace OAI.NumberTheory.EffectiveVojta

set_option synthInstance.maxSize 1000

namespace Algorithm

abbrev Answer := Cut × ℕ

attribute [local irreducible] Partrec Primrec

end Algorithm
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_CurvePeriods_Approx_Form
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximation for a form

We pass to germs along an ultrafilter. A too-good approximation
implies, by applying the subspace property degree by degree, an
impossible scaling inequality on the dimensions of graded pieces
of an auxiliary algebra.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form

open Filter Module

section Growth

open MvPolynomial

variable {k A ι : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Finite ι]

lemma finrank_box (d n : ℕ) :
    finrank k (restrictTotalDegree (Fin d) k n) ≤ (n+1)^d := by
  refine (Submodule.finrank_mono (restrictTotalDegree_le_restrictDegree _ _ n)).trans ?_
  unfold restrictDegree
  rw [finrank_eq_nat_card_basis (basisRestrictSupport _ _)]
  rw [← show Nat.card (Fin d → Fin (n+1)) = (n+1)^d by simp [Nat.card_eq_fintype_card]]
  exact Nat.card_le_card_of_injective (fun x i ↦ ⟨x.val i, Nat.lt_succ_of_le (x.property i)⟩)
    fun _ _ h ↦ Subtype.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))

end Growth

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_Free
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charts by free monoids

For a pre-log structure, we say given log elements form a free chart
if they present the logification (the map from the free pre-log monoid is strict).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Prelog

open Multiplicative

universe u v

variable {ι : Type v}

/-- Free commutative monoid, indexing monomials. -/
abbrev FreeM (ι : Type*) := Multiplicative (ι →₀ ℕ)

namespace FreeM

def gen (i : ι) : FreeM ι := ofAdd (Finsupp.single i 1)

variable {M : Type*} [CommMonoid M]

def lift (x : ι → M) : FreeM ι →* M where
  toFun k := k.toAdd.prod fun i n => x i ^ n
  map_one' := Finsupp.prod_zero_index
  map_mul' _ _ := Finsupp.prod_add_index' (fun i => pow_zero (x i)) (fun i => pow_add (x i))

lemma lift_fintype [Fintype ι] (x : ι → M) (k : FreeM ι) :
    lift x k = ∏ i, x i ^ k.toAdd i :=
  Finsupp.prod_pow _ _

@[simp]
lemma lift_gen (x : ι → M) (i : ι) : lift x (gen i) = x i :=
  (Finsupp.prod_single_index (h := fun i n => x i ^ n) (pow_zero _)).trans (pow_one _)
@[elab_as_elim]
lemma induction {motive : FreeM ι → Prop} (k : FreeM ι) (one : motive 1)
    (gen : ∀ i, motive (gen i))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) :
    motive k := by
  refine Finsupp.induction_linear (motive := fun n => motive (ofAdd n))
    k.toAdd one mul ?_
  intro i n
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [Finsupp.single_add]
    exact mul _ _ ih (gen i)

lemma hom_ext {f g : FreeM ι →* M} (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  refine MonoidHom.ext fun k => ?_
  induction k using induction with
  | one => simp
  | gen i => exact h i
  | mul a b ha hb => simp [ha, hb]

end FreeM

end OAI.NumberTheory.Transcendence.Prelog
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_MainPD
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principal PD ideals

A divided power structure on a principal ideal. It is determined by the divided powers
of the generator; all its axioms are polynomial identities (or existential polynomials)
in these. Thus it is stable under completely arbitrary base change. This is useful to extend
a PD ideal on a base to relative differential forms on any scheme, for Frobenius operations
in paper 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

/-- A generator of a principal ideal together with divided powers. -/
@[ext]
structure MainPD (A : Type*) [CommRing A] where
  π : A
  coeff : ℕ → A
  zero : coeff 0 = 1
  one : coeff 1 = π
  mem {n : ℕ} : n ≠ 0 → π ∣ coeff n
  mul (m n : ℕ) : coeff m * coeff n = Nat.choose (m + n) m * coeff (m + n)
  comp (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∃ a, coeff n = a * π ∧ a ^ m * coeff m = Nat.uniformBell m n * coeff (m * n)

namespace MainPD

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable (P : MainPD A)

/-- PD ideal. -/
def ideal : Ideal A := Ideal.span {P.π}

lemma mem_iff {x : A} : x ∈ P.ideal ↔ P.π ∣ x := Ideal.mem_span_singleton

lemma mem_iff' {x : A} : x ∈ P.ideal ↔ ∃ a, x = a * P.π :=
  by simp only [P.mem_iff, dvd_def, mul_comm P.π]

lemma π_mem : P.π ∈ P.ideal := P.mem_iff.2 dvd_rfl

/-- Divided powers. -/
def pow (n : ℕ) (x : A) : A := by
  classical
  exact if hx : x ∈ P.ideal then (P.mem_iff'.mp hx).choose ^ n * P.coeff n else 0

/-- Principal PD structure pushes along every ring map. -/
def map (f : A →+* B) : MainPD B where
  π := f P.π
  coeff n := f (P.coeff n)
  zero := by rw [P.zero, map_one]
  one := by rw [P.one]
  mem hn := map_dvd f (P.mem hn)
  mul _ _ := by rw [← map_mul, P.mul, map_mul, map_natCast]
  comp m {n} hn := by
    obtain ⟨a, ha, h⟩ := P.comp m hn
    exact ⟨f a, by rw [ha, map_mul], by rw [← map_pow, ← map_mul, h, map_mul, map_natCast]⟩

@[simp] lemma π_map (f : A →+* B) : (P.map f).π = f P.π := rfl
@[simp] lemma coeff_map (f : A →+* B) (n : ℕ) : (P.map f).coeff n = f (P.coeff n) := rfl
@[simp] lemma ideal_map (f : A →+* B) : (P.map f).ideal = P.ideal.map f := by
  simp [ideal, Ideal.map_span]
@[simp] lemma map_id : P.map (RingHom.id _) = P := rfl
@[simp] lemma map_map (f : A →+* B) (g : B →+* C) :
    (P.map f).map g = P.map (g.comp f) := rfl

end MainPD
end OAI.NumberTheory.Transcendence.Deep
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Core
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effectiveness via lazy realizability

Logic for working with algorithms: partial recursive functions on naturals,
on arbitrary (promised) domains and up to possibly many-valued specifications.
Supports higher-order functions, dependent types, quotients, data that have many
codes, etc. No choice of low-level encoding has to propagate beyond a
corresponding I/O lemma.

## Reading statements

* `ETask` is an algorithmic task; `Can A` means solvable.
* `A ⟶ₑ B`: reduce B to A, i.e. compute B given A. `A ∧ₑ B`: do both.
* `ALL x, A x`: single solution that works for all x. Does NOT give the
  algorithm a code for x! `SOME x, A x`: solve the task for some x.
* `getE x`: produce x, relative to a representation (`ERep`, typically
  inferred). `INPUT x, A x` is `ALL x, getE x ⟶ₑ A x`.
* `FIND x, p x`: produce some x satisfying p.
* `Eff x` is `Can (getE x)`, computability. For functions: computes outputs
  from inputs (uniformly). You can use proofs as inputs (domain promises),
  Prop as output (DECIDES a predicate; for r.e., use `semi`), even return
  an `ETask` (in which case read 'produce' as 'solve').

E.g., `Eff (fun (x : ℕ) (_ : Good x) => FIND y : ℕ, Spec x y)` means existence of
a partial recursive function on ℕ which on each good x returns some satisfactory y.

As usual with computability statements, take care which parameters the algorithm
must be uniform in; e.g., `∀ x : ℕ, Eff (f x)` for `f : ℕ → ℕ` is vacuous;
use `Eff f` or `Can (INPUT x, getE (f x))`.

## Semantics

A task specifies a success criterion on a *computation*, a `Part ℕ`. In
particular solving a task needn't involve halting, unless the specification
calls for it. Application inputs are provided as program numbers (to allow
laziness, dovetailing etc.; it is not required that the algorithm preserve
extensional equality).

`ALL`, `SOME` and `INPUT` support either unparenthesized arguments (possibly with
a common type), or parenthesized arguments and instance binders.
Like ∃ binder syntax, the type in a binder group is *duplicated*: avoid capture
(e.g. don't write `(x y : T x)`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Nat.Partrec (Code)
universe u v
variable {α : Sort u}

/-! ### Operational semantics -/

def ueval (i n : ℕ) : Part ℕ :=
  (Denumerable.ofNat Code i).eval n

theorem ueval_spec (i n : ℕ) :
    ueval i n = (Denumerable.ofNat Code i).eval n := by exact rfl

/-- Argument passed to a procedure. The redundant field `out` is for defeqs. -/
structure EArg where
  num : ℕ
  out : Part ℕ
  spec : ueval num 0 = out

/-- Call a procedure with an argument. -/
def callE (f : Part ℕ) (x : ℕ) : Part ℕ := f.bind fun i => ueval i x

theorem callE_spec (f : Part ℕ) (x : ℕ) :
    callE f x = f.bind (fun i => ueval i x) := by exact rfl

/-! ### Tasks -/

structure ETask where
  criterion : Part ℕ → Prop

section

def Solves (A : ETask) (r : Part ℕ) : Prop := A.criterion r

/-- Existence of a solution. Note every individual result (including divergence)
can be implemented by a program. -/
def Can (A : ETask) : Prop := ∃ r, Solves A r

/-- Produce x. -/
class ERep (α : Sort u) where
  task : α → ETask

def getE [ERep α] (x : α) : ETask := ERep.task x

def Eff [ERep α] (x : α) : Prop := Can (getE x)

def eArrow (A B : ETask) : ETask :=
  ⟨fun f => ∀ x : EArg, Solves A x.out → Solves B (callE f x.num)⟩

scoped infixr:25 " ⟶ₑ " => eArrow

def eBoth (A B : ETask) : ETask :=
  ⟨fun f => Solves A (callE f 0) ∧ Solves B (callE f 1)⟩

scoped infixr:35 " ∧ₑ " => eBoth

def eAll (tasks : α → ETask) : ETask :=
  ⟨fun r => ∀ x, Solves (tasks x) r⟩

def eSome (tasks : α → ETask) : ETask :=
  ⟨fun r => ∃ x, Solves (tasks x) r⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def eInput [ERep α] (tasks : α → ETask) : ETask :=
  eAll fun x => (OAI.NumberTheory.Transcendence.Effective.getE x ⟶ₑ tasks x)

/-- Require `p` to hold and do `A`. -/
def ensureE (p : Prop) (A : ETask) : ETask :=
  ⟨fun r => p ∧ Solves A r⟩

def eFind [ERep α] (p : α → Prop) : ETask :=
  eSome fun x => ensureE (p x) (getE x)

/-- No requirements. -/
def idleE : ETask := ⟨fun _ => True⟩

instance repProof (p : Prop) : ERep p := ⟨fun _ => idleE⟩

instance repNat : ERep ℕ :=
  ⟨fun n => ⟨fun r => r = Part.some n⟩⟩

/-- Decision problem: return 1 if true, 0 if false. -/
instance repProp : ERep Prop :=
  ⟨fun p => @ite ETask p (Classical.propDecidable _) (getE (1 : ℕ)) (getE (0 : ℕ))⟩

instance repFun {β : α → Type v} [ERep α] [∀ x, ERep (β x)] :
    ERep ((x : α) → β x) :=
  ⟨fun f => eInput fun x => getE (f x)⟩

end

open Lean


end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Data
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Standard representations and tasks

Products and dependent pairs componentwise; subtypes via ambient;
lists via length and indexed access.

`enumerate α` asks for a description of a type as effectively enumerable.
It supports semidecidable existential quantification and search.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v
variable {α : Type u} {β : Type v}

/-- Represent elements of α as elements of β. -/
@[implicit_reducible] def ERep.via {α : Sort u} {β : Sort v} [ERep β] (f : α → β) : ERep α :=
  ⟨fun x => getE (f x)⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Quotient representation. -/
@[implicit_reducible] def ERep.image {α : Sort u} {β : Sort v} [ERep α] (f : α → β) : ERep β :=
  ⟨fun y => (OAI.NumberTheory.Transcendence.Effective.eFind fun (x : α) => f x = y)⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance repSigma {β : α → Type v} [ERep α] [∀ x, ERep (β x)] :
    ERep (Σ x : α, β x) :=
  ⟨fun p => (OAI.NumberTheory.Transcendence.Effective.getE (Sigma.fst (β := fun (x : α) => β x) p) ∧ₑ OAI.NumberTheory.Transcendence.Effective.getE (Sigma.snd (β := fun (x : α) => β x) p))⟩

instance repFin (n : ℕ) : ERep (Fin n) := .via Fin.val

instance repList [ERep α] : ERep (List α) :=
  .via fun l => (⟨l.length, l.get⟩ : (Σ n : ℕ, Fin n → α))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Produce a list of all elements (possibly with duplicates). -/
def listAll (α : Type u) [ERep α] : ETask :=
  (OAI.NumberTheory.Transcendence.Effective.eFind fun (l : List α) => ∀ (x : α), x ∈ l)

def decEqE (γ : Type u) [ERep γ] : ETask := getE (@Eq γ)

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_MoreData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A convenient combined task for a finite type. -/

namespace OAI.NumberTheory.Transcendence.Effective

@[expose] noncomputable def finData (α : Type*) [ERep α] : ETask := decEqE α ∧ₑ listAll α

end OAI.NumberTheory.Transcendence.Effective
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Program
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Program synthesis kernel

A small set of rules for the eff tactics.

A judgment `Runs s e A` says program e solves task A at environment s.
Usually e is a metavariable in a smaller context (for uniformity).

Internally we use unwrapped proofs, i.e. `Solves A (e.run s)`. Unwrapped
proofs for functions can be applied by simple argument application (without
repeating the task), thanks to definitional equalities for the operational
semantics.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Nat.Partrec (Code)
open Encodable

universe u v

/-! ### Computability preliminaries -/

variable {α : Type u} [Primcodable α]

theorem partrec_ueval : Partrec₂ ueval := by
  have he : ueval = (fun i => (Denumerable.ofNat Code i).eval) :=
    funext fun i => funext (ueval_spec i)
  rw [he]
  exact Code.eval_part.comp ((Computable.ofNat Code).comp .fst) .snd

theorem partrec_callE {f : α → Part ℕ} {g : α → ℕ} (hf : Partrec f) (hg : Computable g) :
    Partrec (fun x => callE (f x) (g x)) :=
  (hf.bind (partrec_ueval.comp .snd (hg.comp .fst)).to₂).of_eq fun x =>
    (callE_spec (f x) (g x)).symm

theorem callE_some (i n : ℕ) : callE (Part.some i) n = ueval i n := by simp [callE_spec]

theorem ueval_encode (c : Code) (n : ℕ) : ueval (encode c) n = c.eval n := by simp [ueval_spec]


theorem exists_ueval {f : α → Part ℕ} (hf : Partrec f) :
    ∃ c : Code, ∀ x, c.eval (encode x) = f x := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp hf
  exact ⟨c, fun x => by simp [hc, Part.map_id']⟩

/-- S-m-n. -/
theorem closure_exists {f : α → ℕ → Part ℕ} (hf : Partrec₂ f) :
    ∃ g : α → ℕ, Computable g ∧ ∀ x n, ueval (g x) n = f x n := by
  obtain ⟨c,hc⟩ := exists_ueval hf
  refine ⟨fun x => encode (c.curry (encode x)),
    Computable.encode.comp
      (Code.primrec₂_curry.to_comp.comp (.const c) .encode),
    fun x n => ?_⟩
  rw [ueval_encode, Code.eval_curry]
  exact hc (x,n)

def closureCode {f : α → ℕ → Part ℕ} (hf : Partrec₂ f) : α → ℕ :=
  (closure_exists hf).choose

theorem computable_closureCode {f : α → ℕ → Part ℕ} (hf : Partrec₂ f) :
    Computable (closureCode hf) :=
  (closure_exists hf).choose_spec.1

theorem closureCode_spec {f : α → ℕ → Part ℕ} (hf : Partrec₂ f) (x : α) (n : ℕ) :
    ueval (closureCode hf x) n = f x n :=
  (closure_exists hf).choose_spec.2 x n

/-! ### Programs -/

def EToken : Type := ℕ

def EToken.number (t : EToken) : ℕ := t

abbrev EEnv := List ℕ

@[expose] def envNil : EEnv := []

@[expose] def envMore (s : EEnv) (t : EToken) : EEnv := t.number :: s

structure EProg where
  fn : EEnv → Part ℕ
  effective : Partrec fn

namespace EProg

@[expose] def run (e : EProg) (s : EEnv) : Part ℕ := e.fn s

theorem partrec (e : EProg) : Partrec e.run := e.effective

def delay (e : EProg) : EEnv → ℕ :=
  closureCode (e.partrec.comp (Computable.fst (β := ℕ))).to₂

theorem computable_delay (e : EProg) : Computable e.delay := computable_closureCode _

theorem delay_spec (e : EProg) (s : EEnv) : ueval (e.delay s) 0 = e.run s :=
  closureCode_spec (e.partrec.comp (Computable.fst (β := ℕ))).to₂ s 0

@[expose] def arg (e : EProg) (s : EEnv) : EArg :=
  ⟨e.delay s, e.run s, e.delay_spec s⟩

@[expose] def app (e f : EProg) : EProg :=
  ⟨fun s => callE (e.run s) (f.arg s).num,
   partrec_callE e.partrec f.computable_delay⟩

@[expose] def lift (e : EProg) : EProg :=
  ⟨fun s => e.run s.tail, e.partrec.comp Primrec.list_tail.to_comp⟩

def constNat (n : ℕ) : EProg := ⟨fun _ => Part.some n, Computable.const n⟩

def dummy : EProg := constNat 0

def here : EProg :=
  ⟨fun s => ueval (s.head?.getD 0) 0, partrec_ueval.comp
    (Computable.option_getD Primrec.list_head?.to_comp (.const 0)) (.const 0)⟩

@[expose] def first (e : EProg) : EProg :=
  ⟨fun s => callE (e.run s) 0, partrec_callE e.partrec (.const 0)⟩

@[expose] def second (e : EProg) : EProg :=
  ⟨fun s => callE (e.run s) 1, partrec_callE e.partrec (.const 1)⟩


end EProg

/-! ### Rules -/

open EProg

def Runs (s : EEnv) (e : EProg) (A : ETask) : Prop := Solves A (e.run s)

theorem Runs.unwrap {s} {e} {A} (h : Runs s e A) : Solves A (EProg.run e s) := h

def Can.prog {A} (h : Can A) : EProg :=
  ⟨fun _ => Classical.choose h, Partrec.const' _⟩

/-! ### Recursion -/

/-- Self-reference with a parameter: for some code `c`, `c x` runs `f x` with
an argument evaluating to `c x`. -/
theorem withSelf {f : ℕ → ℕ → Part ℕ} (hf : Partrec₂ f) :
    ∃ c : ℕ, ∀ x, ∃ d, ueval d 0 = ueval c x ∧ ueval c x = f x d := by
  have h : Partrec₂ (fun p : Code × ℕ => fun _ : ℕ => p.1.eval p.2) :=
    (Code.eval_part.comp (Computable.fst.comp .fst) (Computable.snd.comp .fst)).to₂
  obtain ⟨d, hd, hd'⟩ := closure_exists h
  have h' : Partrec₂ (fun (c : Code) x => f x (d (c,x))) :=
    (hf.comp .snd hd).to₂
  obtain ⟨c, hc⟩ := Code.fixed_point₂ h'
  refine ⟨encode c, fun x => ⟨d (c,x), ?_⟩⟩
  rw [hd', ueval_encode]
  exact ⟨rfl, congrFun hc x⟩


/-! ### I/O -/

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic computation: logical operations, tuples; recursion tactics

Effectiveness lemmas. Typically don't have to be invoked by name: just use
the `eff` tactic. See Tactic.lean for a guide.

Also adds `eff_destruct`, `eff_rec` for case splitting, recursion;
see below for usage.
-/

section

/-!
# Case splitting

`eff_destruct x with [] [y z]` splits on x in an eff goal (e.g. on a list:
nil or cons). Give one bracketed group of names per constructor in order,
one name per argument (`eff_intro` style).

Leaves goals for prerequisites (typically compute x); then the original
goal in each case, after substituting x. Use distinct names to avoid surprises
when substitution reorders the context. If you want to keep an equation
instead of substitution (or the target to split on is not a variable) use
`eff_destruct h : t with ...`.

With `eff_destruct!`, prerequisites are solved automatically (like `eff`).

This works off case split lemmas, `` lemmas delivering
`splitOnE x A` from prerequisites followed by an arrow input per
branch, wrapped with `eCase` and binding some parameters followed by a
last binder, an equation `x = ...`. See below for examples. Branches
don't *have* to correspond to constructors.
-/

namespace OAI.NumberTheory.Transcendence.Effective

@[expose] def splitOnE {α : Sort*} (_ : α) (A : ETask) : ETask := A
@[expose] def eCase (A : ETask) : ETask := A


universe u v

/-!
# Recursion

Use
```
eff_rec ih on x y z => m
```
to introduce binders (as `eff_intro`), and get induction hypothesis
`ih` for the same task with the condition that the measure m is smaller.
This condition goes after the specified binders (as an ALL).

* Measure can refer to variables for ALL and INPUT binders (not arrows).
* Give distinct names (context can be reordered by subst).
* Measure should have a type with a well-founded <. Or specify your own
  well-founded relation by adding `using ...` after m (give well-foundedness
  proof). The type and relation are fixed, not dependent on the binders.
* Set `pp.funBinderTypes` to see the condition binder in the pretty printer.
* Often useful to combine with `eff_destruct`.

Ultimately this rests on Kleene's recursion theorem.
-/

namespace Tactic
namespace Rec

/-- Laws for restricting to a measure predicate. -/
structure Measured (ι : Sort u) (A : ETask) (B : (ι → Prop) → ETask) : Prop where
  collect {r} : (∀ i, Solves (B (fun j => i = j)) r) → Solves A r
  restrict {r} (p) : (∀ i, p i → Solves (B (fun j => i = j)) r) → Solves (B p) r

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_recur :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Sort u) fun (ι : Sort u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (ι → ι → Prop) fun (r : ι → ι → Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@WellFounded ι r) fun (x : @WellFounded ι r) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll OAI.NumberTheory.Transcendence.Effective.ETask fun (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll ((ι → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask) fun (B : (ι → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.Tactic.Rec.Measured ι A B) fun (x : OAI.NumberTheory.Transcendence.Effective.Tactic.Rec.Measured ι A B) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eAll ι fun (i : ι) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (B fun (j : ι) ↦ r j i) (B fun (j : ι) ↦ @Eq ι i j)) A)) := by
  obtain ⟨c, hc⟩ := withSelf (f := fun n d => callE (ueval n 0) d)
    (partrec_callE (partrec_ueval.comp .fst (.const 0)) .snd).to₂
  refine ⟨Part.some c, ?_⟩
  intro ι r wf A B m step hstep
  rw [callE_some]
  obtain ⟨d, hd, h⟩ := hc step.num
  rw [step.spec] at h
  apply m.collect
  intro i
  induction i using wf.induction with
  | _ i ih =>
    rw [h]
    exact hstep i ⟨d, _, hd⟩ (m.restrict _ ih)

open Lean Meta Elab Lean.Elab.Tactic

end Rec
end Tactic

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_DataOps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computation with options, sums, natural numbers and Fin

More basics for `eff` (see Tactic.lean, Basic.lean).
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

namespace Tactic


end Tactic

/-! ### Option -/

/-! ### Sum -/

universe z

/-! ### More recursors -/

/-! ### Natural numbers -/

/-! ### Fin -/

@[reducible] noncomputable def ec78738_21225_1_0 :
    Nat → Nat → Prop :=
  @LT.lt.{0} Nat instLTNat

@[reducible] noncomputable def ec78738_21225_1_1 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec78738_21225_1_2 :
    [self : OfNat.{0} Nat (nat_lit 0)] → Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0)

@[reducible] noncomputable def ec78738_21225_1_3 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec78738_21225_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec78738_21225_1_3

@[reducible] noncomputable def ec78738_21225_1_5 :
    [self : HAdd.{0, 0, 0} Nat Nat Nat] → Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat

@[reducible] noncomputable def ec78738_21225_1_6 :
    AddZero.{0} Nat :=
  @AddZeroClass.toAddZero.{0} Nat ec78738_21225_1_1

@[reducible] noncomputable def ec78738_21225_1_7 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec78738_21225_1_10 :
    Nat → Nat → Prop :=
  fun (x1 x2 : Nat) ↦ ec78738_21225_1_0 x1 x2

@[reducible] noncomputable def ec78738_21225_1_11 :
    Add.{0} Nat :=
  @AddZero.toAdd.{0} Nat ec78738_21225_1_6

@[reducible] noncomputable def ec78738_21225_1_12 :
    Zero.{0} Nat :=
  @AddZero.toZero.{0} Nat ec78738_21225_1_6

@[reducible] noncomputable def ec78738_21225_1_13 :
    Nat → Nat → Nat :=
  @ec78738_21225_1_5 (@instHAdd.{0} Nat instAddNat)

@[reducible] noncomputable def ec78738_21225_1_14 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Nat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{0} (Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin n)

@[reducible] noncomputable def ec78738_21225_1_17 :
    Nat → Nat → Nat :=
  @ec78738_21225_1_5 (@instHAdd.{0} Nat ec78738_21225_1_11)

@[reducible] noncomputable def ec78738_21225_1_18 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Nat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) n) fun [inst : @NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) n] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin n) (@OfNat.ofNat.{0} (Fin n) (nat_lit 0) (@Fin.instOfNat n inst (nat_lit 0)))

@[reducible] noncomputable def ec78738_21225_1_21 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (ι : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (ι → ι → Prop) fun (r : ι → ι → Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@WellFounded.{1} ι r) fun (x : @WellFounded.{1} ι r) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} OAI.NumberTheory.Transcendence.Effective.ETask fun (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((ι → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask) fun (B : (ι → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (OAI.NumberTheory.Transcendence.Effective.Tactic.Rec.Measured.{1} ι A B) fun (x : OAI.NumberTheory.Transcendence.Effective.Tactic.Rec.Measured.{1} ι A B) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eAll.{1} ι fun (i : ι) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (B fun (j : ι) ↦ r j i) (B fun (j : ι) ↦ @Eq.{1} ι i j)) A

@[reducible] noncomputable def ec78738_21225_1_22 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec78738_21225_1_21 OAI.NumberTheory.Transcendence.Effective.Tactic.Rec.can_recur.{1}

@[reducible] noncomputable def ec78738_21225_1_23 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Nat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin n → Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Fin n) (fun (a : Fin n) ↦ Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) (OAI.NumberTheory.Transcendence.Effective.repFin n) fun (x : Fin n) ↦ OAI.NumberTheory.Transcendence.Effective.repFin (ec78738_21225_1_13 n ec78738_21225_1_7)) (@Fin.castSucc n)

@[reducible] noncomputable def ec78738_21225_1_40 :
    Nat → Nat :=
  fun (n : Nat) ↦ ec78738_21225_1_13 n ec78738_21225_1_7

@[reducible] noncomputable def ec78738_21225_1_42 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Nat :=
  fun (n : Nat) ↦ @Fin.val (ec78738_21225_1_40 n)

@[reducible] noncomputable def ec78738_21225_1_44 :
    (n : Nat) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec78738_21225_1_40 n)) :=
  fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repFin (ec78738_21225_1_40 n)

@[reducible] noncomputable def ec78738_21225_1_45 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Fin (ec78738_21225_1_40 n) → Prop :=
  fun (n : Nat) ↦ @Eq.{1} (Fin (ec78738_21225_1_40 n))

@[reducible] noncomputable def ec78738_21225_1_47 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin n)

@[reducible] noncomputable def ec78738_21225_1_48 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n x)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin n) ↦ h (@Fin.succ n x)

@[reducible] noncomputable def ec78738_21225_1_50 :
    (n : Nat) → (Fin (ec78738_21225_1_40 n) → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{1} (Fin (ec78738_21225_1_40 n)) (ec78738_21225_1_44 n)

@[reducible] noncomputable def ec78738_21225_1_51 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin (ec78738_21225_1_40 n)) (ec78738_21225_1_44 n)

@[reducible] noncomputable def ec78738_21225_1_52 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} ((x : Fin (ec78738_21225_1_40 n)) → P x) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, u} (Fin (ec78738_21225_1_40 n)) P (ec78738_21225_1_44 n) h

@[reducible] noncomputable def ec78738_21225_1_54 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin (ec78738_21225_1_40 n)) → P i) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u + 1} ((i : Fin (ec78738_21225_1_40 n)) → P i) (ec78738_21225_1_52.{u} n P h)

@[reducible] noncomputable def ec78738_21225_1_58 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} ((x : Fin n) → P (@Fin.castSucc n x) → P (@Fin.succ n x)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, u} (Fin n) (fun (i : Fin n) ↦ P (@Fin.castSucc n i) → P (@Fin.succ n i)) (OAI.NumberTheory.Transcendence.Effective.repFin n) fun (x : Fin n) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u + 1, u} (P (@Fin.castSucc n x)) (fun (a : P (@Fin.castSucc n x)) ↦ P (@Fin.succ n x)) (h (@Fin.castSucc n x)) fun (x_1 : P (@Fin.castSucc n x)) ↦ ec78738_21225_1_48.{u} n P h x

@[reducible] noncomputable def ec78738_21225_1_59 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u + 1} ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) (ec78738_21225_1_58.{u} n P h)

@[reducible] noncomputable def ec78738_21225_1_60 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec78738_21225_1_61 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n x)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ ec78738_21225_1_48.{u} n P h

@[reducible] noncomputable def ec78738_21225_1_62 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec78738_21225_1_60 token)

@[reducible] noncomputable def ec78738_21225_1_66 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (s : (i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) ↦ ec78738_21225_1_59.{u} n P h s

@[reducible] noncomputable def ec78738_21225_1_71 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_62 token token_1

@[reducible] noncomputable def ec78738_21225_1_72 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n x)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ ec78738_21225_1_61.{u} n P h

@[reducible] noncomputable def ec78738_21225_1_73 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec78738_21225_1_71 token token_1)

@[reducible] noncomputable def ec78738_21225_1_80 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (s : (i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) ↦ ec78738_21225_1_66.{u} n P h s

@[reducible] noncomputable def ec78738_21225_1_85 :
    Nat → Nat → Prop :=
  fun (h : Nat) ↦ @Eq.{1} Nat h

@[reducible] noncomputable def ec78738_21225_1_87 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_73 token token_1

@[reducible] noncomputable def ec78738_21225_1_88 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n x)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ ec78738_21225_1_72.{u} n P h

@[reducible] noncomputable def ec78738_21225_1_90 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (s : (i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) ↦ ec78738_21225_1_80.{u} n P h s

@[reducible] noncomputable def ec78738_21225_1_94 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_51 n i

@[reducible] noncomputable def ec78738_21225_1_95 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Fin (ec78738_21225_1_40 n) → Prop :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_45 n i

@[reducible] noncomputable def ec78738_21225_1_96 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Nat :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_42 n i

@[reducible] noncomputable def ec78738_21225_1_97 :
    (n : Nat) → (i : Fin (ec78738_21225_1_40 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) i (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ @Fin.pred n i

@[reducible] noncomputable def ec78738_21225_1_99 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_87 token token_1 token_2

@[reducible] noncomputable def ec78738_21225_1_100 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n x)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ ec78738_21225_1_88.{u} n P h

@[reducible] noncomputable def ec78738_21225_1_102 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (s : (i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) ↦ ec78738_21225_1_90.{u} n P h s

@[reducible] noncomputable def ec78738_21225_1_104 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec78738_21225_1_99 token token_1 token_2)

@[reducible] noncomputable def ec78738_21225_1_107 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec78738_21225_1_99 token token_1 token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec78738_21225_1_111 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) (j : Fin n) ↦ OAI.NumberTheory.Transcendence.Effective.ensureE (ec78738_21225_1_45 n (@Fin.succ n j) i) (ec78738_21225_1_47 n j)

@[reducible] noncomputable def ec78738_21225_1_112 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.eFind.{1} (Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin n) fun (j : Fin n) ↦ ec78738_21225_1_45 n (@Fin.succ n j) i

@[reducible] noncomputable def ec78738_21225_1_114 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_94 n i

@[reducible] noncomputable def ec78738_21225_1_115 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_111 n i

@[reducible] noncomputable def ec78738_21225_1_116 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Fin (ec78738_21225_1_40 n) → Prop :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_95 n i

@[reducible] noncomputable def ec78738_21225_1_117 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_112 n i

@[reducible] noncomputable def ec78738_21225_1_118 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Nat :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_96 n i

@[reducible] noncomputable def ec78738_21225_1_119 :
    (n : Nat) → (i : Fin (ec78738_21225_1_40 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) i (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_97 n i

@[reducible] noncomputable def ec78738_21225_1_122 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n x)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ ec78738_21225_1_100.{u} n P h

@[reducible] noncomputable def ec78738_21225_1_123 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_107 token token_1 token_2

@[reducible] noncomputable def ec78738_21225_1_127 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (s : (i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) ↦ ec78738_21225_1_102.{u} n P h s

@[reducible] noncomputable def ec78738_21225_1_129 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_104 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_132 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec78738_21225_1_129 token token_1 token_2 token_3)

@[reducible] noncomputable def ec78738_21225_1_135 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_132 token token_1 token_2 token_3 ec78738_21225_1_4

@[reducible] noncomputable def ec78738_21225_1_139 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_132 token token_1 token_2 token_3 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec78738_21225_1_143 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Fin (ec78738_21225_1_40 n) → Prop :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_116 n i

@[reducible] noncomputable def ec78738_21225_1_144 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_114 n i

@[reducible] noncomputable def ec78738_21225_1_146 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_115 n i

@[reducible] noncomputable def ec78738_21225_1_147 :
    (n : Nat) → (i : Fin (ec78738_21225_1_40 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) i (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_119 n i

@[reducible] noncomputable def ec78738_21225_1_148 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n x)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ ec78738_21225_1_122.{u} n P h

@[reducible] noncomputable def ec78738_21225_1_150 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_123 token token_1 token_2

@[reducible] noncomputable def ec78738_21225_1_159 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_135 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_160 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_132 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_161 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (s : (i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) ↦ ec78738_21225_1_127.{u} n P h s

@[reducible] noncomputable def ec78738_21225_1_162 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_129 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_163 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_139 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_168 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_150 token token_1 token_2

@[reducible] noncomputable def ec78738_21225_1_169 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_159 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_172 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_163 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_176 :
    (n : Nat) → (i : Fin (ec78738_21225_1_40 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) i (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_147 n i

@[reducible] noncomputable def ec78738_21225_1_177 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_146 n i

@[reducible] noncomputable def ec78738_21225_1_178 :
    (n : Nat) → Fin (ec78738_21225_1_40 n) → Fin (ec78738_21225_1_40 n) → Prop :=
  fun (n : Nat) (i : Fin (ec78738_21225_1_40 n)) ↦ ec78738_21225_1_143 n i

@[reducible] noncomputable def ec78738_21225_1_179 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_150 token token_1 token_2

@[reducible] noncomputable def ec78738_21225_1_181 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n x)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ ec78738_21225_1_148.{u} n P h

@[reducible] noncomputable def ec78738_21225_1_182 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_163 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_189 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (s : (i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) ↦ ec78738_21225_1_161.{u} n P h s

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse limits for spreading

A `Tower I` is a diagram of schemes indexed by a preorder, typically with top (apex).
For applications `I` has directed nonempty stages (all indices other than top),
and we take a good tower: qcqs, affine transition maps, apex limiting.
`stages I` is the filter on `I` for "eventually" (tails, *including* apex).
For example take `I = WithTop ℕ`, or one of its tails.

A morphism property `Spreads` if for a cartesian family of fp maps, holding at
the apex implies holding eventually.
-/

section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

/-- A diagram of schemes indexed contravariantly by a preorder. -/
structure Tower (I : Type u) [Preorder I] where
  obj : I → Scheme.{u}
  map : ∀ {i j : I}, i ≤ j → (obj j ⟶ obj i)
  map_refl (i : I) : map (le_refl i) = 𝟙 _
  map_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    map hjk ≫ map hij = map (hij.trans hjk)

variable {I J : Type u} [Preorder I] [Preorder J]

namespace Tower

attribute [simp] map_refl
attribute [reassoc (attr := simp)] map_comp

variable (X Y : Tower I) {Z : Tower I}

/-- Precompose. -/
@[implicit_reducible] def reindex (r : J → I) (hr : Monotone r) : Tower J where
  obj j := X.obj (r j)
  map h := X.map (hr h)
  map_refl _ := X.map_refl _
  map_comp _ _ := X.map_comp _ _

@[simp] lemma reindex_obj (r : J → I) (hr : Monotone r) (j : J) :
    (X.reindex r hr).obj j = X.obj (r j) := rfl

@[simp] lemma reindex_map (r : J → I) (hr : Monotone r) {i j} (h : i ≤ j) :
    (X.reindex r hr).map h = X.map (hr h) := rfl

/-- Constant tower. -/
@[implicit_reducible] def const (I : Type u) [Preorder I] (A : Scheme.{u}) : Tower I where
  obj _ := A
  map _ := 𝟙 A
  map_refl _ := rfl
  map_comp _ _ := Category.id_comp _

@[simp] lemma const_obj (A : Scheme.{u}) (i : I) : (const I A).obj i = A := rfl
@[simp] lemma const_map (A : Scheme.{u}) {i j : I} (h : i ≤ j) :
    (const I A).map h = 𝟙 A := rfl

/-- A natural transformation. -/
def Natural (f : ∀ i, X.obj i ⟶ Y.obj i) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), X.map h ≫ f i = f j ≫ Y.map h

/-- A cartesian natural transformation. -/
def Cartesian (f : ∀ i, X.obj i ⟶ Y.obj i) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), IsPullback (X.map h) (f j) (f i) (Y.map h)

section
variable {X Y} {f : ∀ i, X.obj i ⟶ Y.obj i} {g : ∀ i, Y.obj i ⟶ Z.obj i} {i j : I}

@[reassoc] lemma Natural.w (hf : X.Natural Y f) (h : i ≤ j) :
    X.map h ≫ f i = f j ≫ Y.map h := hf h

@[reassoc] lemma Cartesian.w (hf : X.Cartesian Y f) (h : i ≤ j) :
    X.map h ≫ f i = f j ≫ Y.map h := (hf h).w

lemma Cartesian.natural (hf : X.Cartesian Y f) : X.Natural Y f :=
  fun _ _ h ↦ hf.w h

lemma Natural.comp (hf : X.Natural Y f) (hg : Y.Natural Z g) :
    X.Natural Z (fun i => f i ≫ g i) := by
  intro i j h
  rw [hf.w_assoc h, hg.w h, Category.assoc]

lemma Natural.cartesian (hf : X.Natural Y f)
    (hg : Y.Cartesian Z g) (hfg : X.Cartesian Z (fun i => f i ≫ g i)) :
    X.Cartesian Y f :=
  fun _ _ h ↦ (hfg h).of_bot (hf h) (hg h)

lemma Natural.cartesian_of_comp_eq (hf : X.Natural Y f)
    (hg : Y.Cartesian Z g) {a : ∀ i, X.obj i ⟶ Z.obj i} (ha : X.Cartesian Z a)
    (e : ∀ i, f i ≫ g i = a i) :
    X.Cartesian Y f :=
  hf.cartesian hg ((funext e).symm ▸ ha)

lemma cartesian_id (X : Tower I) : X.Cartesian X (fun _ => 𝟙 _) :=
  fun _ _ _ ↦ .of_vert_isIso ⟨by simp⟩

lemma Natural.reindex (hf : X.Natural Y f) (r : J → I) (hr : Monotone r) :
    (X.reindex r hr).Natural (Y.reindex r hr) (fun i => f (r i)) :=
  fun _ _ h ↦ hf (hr h)

lemma Cartesian.reindex (hf : X.Cartesian Y f) (r : J → I) (hr : Monotone r) :
    (X.reindex r hr).Cartesian (Y.reindex r hr) (fun i => f (r i)) :=
  fun _ _ h ↦ hf (hr h)

end

end Tower

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Base
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Good towers: reindexing, cartesian change, morphism descent -/

section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower
universe u
variable {I J : Type u} [Preorder I] [Preorder J] [OrderTop I] [OrderTop J]

variable (X : Tower I)

section

variable {i : I}

/-- Tail of indices including apex. -/
@[ext] structure After (hi : i ≠ ⊤) where
  val : I
  le : i ≤ val

namespace After
variable {hi : i ≠ ⊤}

instance instPreorder : Preorder (After hi) := .lift val

lemma le_iff {a b : After hi} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

lemma mono : Monotone (val (hi := hi)) := fun _ _ h => h

instance instOrderTop : OrderTop (After hi) where
  top := ⟨⊤, le_top⟩
  le_top _ := le_iff.mpr le_top

instance instOrderBot : OrderBot (After hi) where
  bot := ⟨i, le_rfl⟩
  bot_le a := a.le

@[simp] lemma val_top : (⊤ : After hi).val = ⊤ := rfl
@[simp] lemma val_bot : (⊥ : After hi).val = i := rfl

@[simp] lemma val_eq_top {a : After hi} : a.val = ⊤ ↔ a = ⊤ :=
  ⟨fun h => After.ext h, fun h => congrArg val h⟩

lemma ne {a : After hi} (ha : a ≠ ⊤) : a.val ≠ ⊤ := fun h => ha (After.ext h)

lemma bot_ne : (⊥ : After hi) ≠ ⊤ := fun h => hi (congrArg val h)

end After

end

end OAI.NumberTheory.Transcendence.Spread.Tower
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Rings
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct limits of rings and corresponding towers -/

section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread
universe u
variable {I J : Type u} [Preorder I] [Preorder J]

/-- Covariant system of rings. -/
structure RingTower (I : Type u) [Preorder I] where
  obj : I → CommRingCat.{u}
  map : ∀ {i j : I}, i ≤ j → (obj i ⟶ obj j)
  map_refl (i : I) : map (le_refl i) = 𝟙 _
  map_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    map hij ≫ map hjk = map (hij.trans hjk)

namespace RingTower

attribute [simp] map_refl
attribute [reassoc (attr := simp)] map_comp

variable (R : RingTower I)

@[simp] lemma map_map {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : R.obj i) :
    R.map hjk (R.map hij x) = R.map (hij.trans hjk) x :=
  ConcreteCategory.congr_hom (R.map_comp ..) x

end RingTower

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Examples
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Example towers

* `fg`: algebra as union of finitely generated subalgebras
* `alg`: field extension as union of intermediate fields, finite-dimensional
  in case of an algebraic extension (e.g. algebraic numbers from number fields)
* `localizeAlong`: sequence of localizations away from single elements
* `localize`: localization at a submonoid
* `factorial`: localize away from `n!` (e.g. approximating a number field
  by localizations of the ring of integers)
-/

section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Spread.RingTower

universe u

section Alg

variable {K : Type*} [Field K] {L : Type u} [Field L] [Algebra K L]
variable {I : Type u} [Preorder I] (s : I → IntermediateField K L) (hs : Monotone s)

variable (K L)

lemma finite_alg [Algebra.IsAlgebraic K L] (i : Finset L) :
    FiniteDimensional K (IntermediateField.adjoin K (i : Set L)) :=
  IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _

end Alg

end OAI.NumberTheory.Transcendence.Spread.RingTower
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Divisors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log structure from labels

`OAI.NumberTheory.Transcendence.LogSch.ofDivisors D` has as monoid the functions locally generating
monomials in the labelled ideals `D`. No hypotheses on the ideals needed for the
definitions/maps here; later mostly used with SNC divisors, then with better chart results.
In particular, unlike the full divisorial log structure, this has the intended monoid
even in families over non-normal bases.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology

namespace OAI.NumberTheory.Transcendence.LogSch

open AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{0}} {ι κ : Type*} (D : ι → X.IdealSheafData) {x : X}

/-- Submonoid of monomial ideals. -/
abbrev monomials := Submonoid.closure (Set.range D)

lemma mem_monomials (i : ι) : D i ∈ monomials D :=
  Submonoid.subset_closure (Set.mem_range_self _)

end OAI.NumberTheory.Transcendence.LogSch
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_DivisorProof
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison with divisorial log structure

For SNC over fields, the label-generated log structure is the full
divisorial one. Locally, a germ invertible off the boundary divides a
power of the product of boundary equations. The latter are prime up to
discarding unit labels, so this suffices.
-/

section

namespace OAI.NumberTheory.Transcendence.LogSch

open CategoryTheory AlgebraicGeometry Filter Topology
open Scheme Scheme.Hom IdealSheafData

variable {X : Scheme.{0}} {x : X} {ι : Type} {D : ι → X.IdealSheafData}

abbrev off (D : ι → X.IdealSheafData) := {x : X | ∀ i, x ∉ (D i).support}

lemma factor_mem {R : Type} [CommRing R] [IsDomain R] {z : ι → R}
    {M : Submonoid R}
    (h : ∀ i, IsUnit (z i) ∨ Prime (z i)) (hz : ∀ i, z i ∈ M)
    (hu : ∀ a : R, IsUnit a → a ∈ M)
    {a b : R} (hb : b ∈ Submonoid.closure (Set.range z)) (hd : a ∣ b) :
    a ∈ M := by
  induction hb using Submonoid.closure_induction_left generalizing a with
  | one => exact hu _ (isUnit_of_dvd_one hd)
  | mul_left p hp b _ ih =>
    obtain ⟨i,rfl⟩ := hp
    rcases h i with u|p
    · exact ih (hd.trans (by simpa using (mul_dvd_mul (u.dvd : z i ∣ 1) (dvd_refl b))))
    obtain ⟨c,e⟩ := hd
    rcases p.dvd_or_dvd (show z i ∣ a * c from ⟨_,e.symm⟩) with ⟨a',rfl⟩|⟨c',rfl⟩
    · exact mul_mem (hz i) (ih ((mul_dvd_mul_iff_left p.ne_zero).mp ⟨_,e⟩))
    · rw [mul_left_comm a] at e
      exact ih ⟨_,mul_left_cancel₀ p.ne_zero e⟩

end OAI.NumberTheory.Transcendence.LogSch
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_SNCDivisors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free charts for relative SNC

The log structure made from labelled ideals has free charts given by generators of all the
labels (or just the active ones). Also, label-matching maps are strict.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.LogSch

open Scheme.IdealSheafData Scheme.Hom Prelog

variable {X S : Scheme.{0}} {f : X ⟶ S} {x : X}
variable {ι κ : Type*} {D : ι → X.IdealSheafData}

lemma associated_of_span_local {R : Type*} [CommRing R] [IsLocalRing R] {a b : R}
    (e : Ideal.span {a} = Ideal.span {b}) : Associated a b := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_le_span_singleton.mp e.ge
  obtain ⟨v, hv⟩ := Ideal.span_singleton_le_span_singleton.mp e.le
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (u * v) with h|h
  · exact ⟨(IsUnit.mul_iff.mp h).1.unit, hu.symm⟩
  · have ha : a = 0 := h.mul_left_eq_zero.mp (by
      rw [mul_sub, mul_one, ← mul_assoc, ← hu, ← hv, sub_self])
    rw [hu, ha, zero_mul]


open Filter Topology

end OAI.NumberTheory.Transcendence.LogSch
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Wedge_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior powers: auxiliary API

We use Mathlib's exterior powers `⋀[R]^n M` behind a semireducible
wrapper `Wedge R n M`, to reduce the cost of typeclass inference
and kernel checking. We re-export basic API; see `Wedge.wedge` for
the generator map (named `ιMulti` in Mathlib).

We additionally give
* `Wedge.induction` and `Wedge.ext` (also for semilinear maps),
* `Wedge.congr` and semilinear variants of `map` and `lift`,
* `Wedge.mul`: the wedge product as a bilinear map, with flexible indices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

def Wedge (R : Type*) [CommRing R] (n : ℕ) (M : Type*) [AddCommGroup M] [Module R M] :=
  ↥(⋀[R]^n M)

namespace Wedge

variable {R : Type*} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {S : Type*} [CommRing S] {σ : R →+* S}
  {P : Type*} [AddCommGroup P] [Module S P]
  {Q : Type*} [AddCommGroup Q] [Module S Q]
  {a b n : ℕ}

instance instAddCommGroup : AddCommGroup (Wedge R n M) :=
  inferInstanceAs (AddCommGroup (⋀[R]^n M))

instance instModule : Module R (Wedge R n M) :=
  inferInstanceAs (Module R (⋀[R]^n M))

variable (R M) in
def equiv (n : ℕ) : Wedge R n M ≃ₗ[R] ⋀[R]^n M :=
  LinearEquiv.refl _ _

variable (R) in
def wedge (n : ℕ) : M [⋀^Fin n]→ₗ[R] Wedge R n M :=
  exteriorPower.ιMulti R n

@[simp] lemma equiv_wedge (v : Fin n → M) :
    equiv R M n (wedge R n v) = exteriorPower.ιMulti R n v := rfl

@[simp] lemma equiv_symm_ιMulti (v : Fin n → M) :
    (equiv R M n).symm (exteriorPower.ιMulti R n v) = wedge R n v := rfl

variable (R M) in
lemma wedge_span (n : ℕ) :
    Submodule.span R (Set.range (wedge R n (M := M))) = ⊤ :=
  exteriorPower.ιMulti_span R n M

def liftEquiv : (M [⋀^Fin n]→ₗ[R] N) ≃ₗ[R] (Wedge R n M →ₗ[R] N) :=
  exteriorPower.alternatingMapLinearEquiv

def lift (f : M [⋀^Fin n]→ₗ[R] N) : Wedge R n M →ₗ[R] N :=
  liftEquiv f

@[simp] lemma lift_wedge (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    lift f (wedge R n v) = f v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f v

def map (n : ℕ) (f : M →ₗ[R] N) : Wedge R n M →ₗ[R] Wedge R n N :=
  exteriorPower.map n f

@[simp] lemma map_wedge (f : M →ₗ[R] N) (v : Fin n → M) :
    map n f (wedge R n v) = wedge R n (f ∘ v) :=
  exteriorPower.map_apply_ιMulti ..

@[simp] lemma map_id : map n (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  exteriorPower.map_id

lemma map_comp {L : Type*} [AddCommGroup L] [Module R L]
    (g : N →ₗ[R] L) (f : M →ₗ[R] N) :
    map n (g.comp f) = (map n g).comp (map n f) :=
  exteriorPower.map_comp f g

@[elab_as_elim]
lemma induction (motive : Wedge R n M → Prop)
    (zero : motive 0)
    (ι : ∀ v, motive (wedge R n v))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x))
    (x : Wedge R n M) : motive x := by
  have : x ∈ Submodule.span R (Set.range (wedge R n)) := by
    rw [wedge_span]
    trivial
  induction this using Submodule.span_induction with
  | zero => exact zero
  | mem _ h => obtain ⟨v, rfl⟩ := h; exact ι _
  | add _ _ _ _ a b => exact add _ _ a b
  | smul _ _ _ a => exact smul _ _ a

lemma ext {f g : Wedge R n M →ₛₗ[σ] P}
    (h : ∀ v, f (wedge R n v) = g (wedge R n v)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using Wedge.induction with
  | zero => rw [map_zero, map_zero]
  | ι => exact h _
  | add _ _ a b => rw [map_add, map_add, a, b]
  | smul _ _ a => rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, a]

def congr (n : ℕ) (e : M ≃ₗ[R] N) : Wedge R n M ≃ₗ[R] Wedge R n N :=
  LinearEquiv.ofLinearMap (map n e.toLinearMap) (map n e.symm.toLinearMap)
    (by rw [← map_comp]; simp [map_id])
    (by rw [← map_comp]; simp [map_id])

@[simp] lemma congr_symm (e : M ≃ₗ[R] N) : (congr n e).symm = congr n e.symm := rfl
@[simp] lemma congr_toLinearMap (e : M ≃ₗ[R] N) :
    (congr n e).toLinearMap = map n e.toLinearMap := rfl
@[simp] lemma congr_wedge (e : M ≃ₗ[R] N) (v : Fin n → M) :
    congr n e (wedge R n v) = wedge R n (e ∘ v) :=
  map_wedge ..

section

variable (f : M →ₛₗ[σ] P) (g : P [⋀^Fin n]→ₗ[S] Q)

theorem exists_liftComp :
    ∃ u : Wedge R n M →ₛₗ[σ] Q, ∀ v, u (wedge R n v) = g (f ∘ v) := by
  let := Module.compHom Q σ
  let h : M [⋀^Fin n]→ₗ[R] Q := {
    toFun v := g (f ∘ v)
    map_update_add' _ _ _ _ := by
      simp [Function.comp_update, AlternatingMap.map_update_add]
    map_update_smul' _ _ _ _ := by
      rw [Function.comp_update, Function.comp_update, LinearMap.map_smulₛₗ,
        AlternatingMap.map_update_smul]; rfl
    map_eq_zero_of_eq' v _ _ e ne := g.map_eq_zero_of_eq (f ∘ v) (congrArg f e) ne }
  let l := lift h
  exact ⟨{ toFun := l, map_add' := map_add l, map_smul' := l.map_smul },
    lift_wedge h⟩

def liftComp : Wedge R n M →ₛₗ[σ] Q :=
  (exists_liftComp f g).choose

@[simp] lemma liftComp_wedge (v : Fin n → M) :
    liftComp f g (wedge R n v) = g (f ∘ v) :=
  (exists_liftComp f g).choose_spec v

end

def mapₛₗ (n : ℕ) (f : M →ₛₗ[σ] P) : Wedge R n M →ₛₗ[σ] Wedge S n P :=
  liftComp f (wedge S n)

@[simp] lemma mapₛₗ_wedge (f : M →ₛₗ[σ] P) (v : Fin n → M) :
    mapₛₗ n f (wedge R n v) = wedge S n (f ∘ v) :=
  liftComp_wedge ..

def val : Wedge R n M →ₗ[R] ExteriorAlgebra R M :=
  (⋀[R]^n M).subtype

lemma val_mem (x : Wedge R n M) : val x ∈ ⋀[R]^n M := x.prop

@[simp] lemma val_wedge (v : Fin n → M) :
    val (wedge R n v) = ExteriorAlgebra.ιMulti R n v := rfl

def mul (h : a + b = n) : Wedge R a M →ₗ[R] Wedge R b M →ₗ[R] Wedge R n M :=
  LinearMap.mk₂ _ (fun x y ↦ ⟨val x * val y, by
    rw [← h, ExteriorAlgebra.exteriorPower, pow_add]
    exact Submodule.mul_mem_mul (val_mem x) (val_mem y)⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul ..))
    (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc ..))
    (fun _ _ _ ↦ Subtype.ext (mul_add ..))
    (fun _ _ _ ↦ Subtype.ext (mul_smul_comm ..))

@[simp] lemma val_mul (h : a + b = n) (x : Wedge R a M) (y : Wedge R b M) :
    val (mul h x y) = val x * val y := rfl

@[simp] lemma mul_wedge (h : a + b = n) (v : Fin a → M) (w : Fin b → M) :
    mul h (wedge R a v) (wedge R b w) =
      wedge R n (Fin.append v w ∘ Fin.cast h.symm) := by
  subst n
  exact Subtype.ext (ExteriorAlgebra.ιMulti_mul_ιMulti ..)

lemma map_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (map n f) :=
  exteriorPower.map_surjective hf

variable (R M) in
def zeroEquiv : Wedge R 0 M ≃ₗ[R] R :=
  exteriorPower.zeroEquiv R M

variable (R M) in
def oneEquiv : Wedge R 1 M ≃ₗ[R] M :=
  exteriorPower.oneEquiv R M

@[simp] lemma zeroEquiv_wedge (v : Fin 0 → M) : zeroEquiv R M (wedge R 0 v) = 1 :=
  exteriorPower.zeroEquiv_ιMulti v

@[simp] lemma oneEquiv_wedge (v : Fin 1 → M) : oneEquiv R M (wedge R 1 v) = v 0 :=
  exteriorPower.oneEquiv_ιMulti v

end Wedge
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Wedge_Basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bases for exterior powers

Transfer the Mathlib basis to `Wedge`. Also the volume isomorphism for
a finite free module with chosen basis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Wedge

open Module Set

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} {n a : ℕ}
def basis [LinearOrder ι] (n : ℕ) (b : Basis ι R M) :
    Basis (powersetCard ι n) R (Wedge R n M) :=
  b.exteriorPower n

lemma basis_apply [LinearOrder ι] (b : Basis ι R M) (s : powersetCard ι n) :
    basis n b s = wedge R n (b ∘ powersetCard.ofFinEmbEquiv.symm s) :=
  exteriorPower.basis_apply ..

lemma basis_top_apply (b : Basis (Fin n) R M) (s : powersetCard (Fin n) n) :
    basis n b s = wedge R n b := by
  have : Subsingleton (powersetCard (Fin n) n) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [powersetCard.card]; simp)).1
  rw [Subsingleton.elim s (powersetCard.ofFinEmbEquiv ((OrderIso.refl _).toOrderEmbedding)), basis_apply,
    Equiv.symm_apply_apply]
  rfl

lemma ext_top (b : Basis (Fin n) R M) {S : Type*} [CommRing S] {N : Type*}
    [AddCommGroup N] [Module S N] {σ : R →+* S} {f g : Wedge R n M →ₛₗ[σ] N}
    (h : f (wedge R n b) = g (wedge R n b)) :
    f = g :=
  (basis n b).ext fun _ ↦ by rwa [basis_top_apply]
def volume (b : Basis (Fin n) R M) : Wedge R n M ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (lift b.det) (LinearMap.toSpanSingleton _ _ (wedge R n b))
    (LinearMap.ext_ring (by simp [Basis.det_self]))
    (ext_top b (by simp [Basis.det_self]))

@[simp] lemma volume_wedge (b : Basis (Fin n) R M) (v : Fin n → M) :
    volume b (wedge R n v) = b.det v :=
  lift_wedge ..

@[simp] lemma volume_symm_apply (b : Basis (Fin n) R M) (r : R) :
    (volume b).symm r = r • wedge R n b := rfl

lemma volume_smul (b : Basis (Fin n) R M) (x : Wedge R n M) :
    volume b x • wedge R n b = x :=
  (volume b).symm_apply_apply x

end OAI.NumberTheory.Transcendence.Wedge
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Determinant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Determinants of short exact sequences

For a short exact sequence of sheaf modules whose first and last terms
have stalkwise bases of sizes `a`, `c` respectively, we give the determinant
isomorphism `ModSh.detExact`. Use compatible bases and determinants of
block triangular matrices to construct and characterize it on stalks,
then deduce it is a sheaf morphism by that characterization.

Also the determinant isomorphism for a sum of lines (in the context of
`LineBundle`), and as a corollary the computation of the isomorphism class
for a module resolved by two sums of lines, or of line bundle powers:
`ModSh.det_quotient_lines`, `ModSh.det_quotient_powers`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open scoped TensorProduct
open Module

namespace Wedge

variable {R : Type*} [CommRing R]
  {A : Type*} [AddCommGroup A] [Module R A]
  {B : Type*} [AddCommGroup B] [Module R B]
  {C : Type*} [AddCommGroup C] [Module R C]
  {a b c : ℕ}
  (i : A →ₗ[R] B) (p : B →ₗ[R] C)

/-- In a short exact sequence of finite free modules, there is a basis of
the middle module compatible (at least through determinant) with the bases
at either end. -/
lemma exists_det_basis (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Function.Surjective p)
    (α : Basis (Fin a) R A) (γ : Basis (Fin c) R C) :
    ∃ β : Basis (Fin (a + c)) R B, ∀ x y,
      β.det (Fin.append (i ∘ x) y) = α.det x * γ.det (p ∘ y) := by
  have := Module.Free.of_basis γ
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨e, hi', hp'⟩ := h.splitSurjectiveEquiv hi ⟨s, hs⟩
  refine ⟨((α.prod γ).map e.symm).reindex finSumFinEquiv, fun x y ↦ ?_⟩
  rw [Basis.det_reindex, Basis.det_map, LinearEquiv.symm_symm, Basis.det_apply,
    Basis.det_apply, Basis.det_apply, ← Matrix.det_fromBlocks_zero₂₁ _
      (α.toMatrix (Prod.fst ∘ e ∘ y))]
  apply congrArg Matrix.det
  ext u v
  cases u <;> cases v <;>
    simp [hi', hp', Basis.toMatrix_apply]

end Wedge

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_AmplePowers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Powers of ample line bundles

Basis of opens, immersion pullback, very ample powers.
-/

section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle

open Filter Topology

theorem eventually_of_add {p : ℕ → Prop} (k : ℕ)
    (h : ∀ᶠ n in atTop, p (k+n)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨m, h⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (k+m)] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  exact h j (by omega)


/-! ## Very ample powers -/

end OAI.NumberTheory.Transcendence.LineBundle
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Disjoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lines, sections, ample unit loci and ideal sheaves on disjoint unions
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution


open AlgebraicGeometry CategoryTheory Limits Scheme LineBundle
open IdealSheafData Filter Topology

variable {ι : Type} {X : ι → Scheme.{0}}

lemma sigma_cover (y : (∐ X :)) : ∃ i, y ∈ Set.range (Sigma.ι X i) :=
  (sigmaOpenCover X).exists_eq y

lemma sigma_open (i : ι) : IsOpenImmersion (Sigma.ι X i) :=
  (sigmaOpenCover X).map_prop i

attribute [local instance] sigma_open

lemma sigma_closed (i : ι) : IsClosedImmersion (Sigma.ι X i) := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨j,x,rfl⟩ := sigma_cover y
  refine ⟨_, ?_, (Sigma.ι X j).isOpenEmbedding.isOpen_range, Set.mem_range_self x⟩
  rintro _ ⟨x',rfl⟩ ⟨z,e⟩
  cases (sigmaι_eq_iff ..).mp e
  exact hy (Set.mem_range_self _)

attribute [local instance] sigma_closed

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Place
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Places and coordinates

Local model for resolution in characteristic zero: a smooth germ.
Every ring used in a test of equivalence will be geometric, i.e.,
the local ring at such a place. We give an elementary account of
order and marked ideals starting from any coordinate system;
here and in the next few files we concentrate on the local ring.

The `Place.A` synonym permits recovering the place automatically
in constructs like `Clean`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory

section Ideal

variable {R S : Type} [CommRing R] [CommRing S] {ι κ : Type}
  {z : ι → R} {I : Ideal R} {a : R}

/-- Ideal generated by a family (short notation). -/
def gen (z : ι → R) := Ideal.span (Set.range z)

/-- Principal ideal. -/
def van (a : R) := Ideal.span ({a} : Set R)

lemma mem_gen (z : ι → R) (i : ι) : z i ∈ gen z :=
  Ideal.subset_span (Set.mem_range_self i)

lemma gen_le : gen z ≤ I ↔ ∀ i, z i ∈ I :=
  Ideal.span_le.trans Set.range_subset_iff

lemma gen_comp {f : κ → ι} (hf : Function.Surjective f) (z : ι → R) :
    gen (z ∘ f) = gen z := by rw [gen, hf.range_comp]; rfl

lemma map_gen (f : R →+* S) (z : ι → R) :
    (gen z).map f = gen (f ∘ z) := by rw [gen, Ideal.map_span, ← Set.range_comp]; rfl

lemma gen_elim (z : ι → R) (w : κ → R) : gen (Sum.elim z w) = gen z ⊔ gen w := by
  refine eq_of_forall_ge_iff fun J => ?_
  simp [gen_le, Sum.forall]

lemma gen_empty [IsEmpty ι] (z : ι → R) : gen z = ⊥ :=
  bot_unique (gen_le.mpr isEmptyElim)

lemma gen_const [Nonempty ι] (a : R) : gen (fun _ : ι => a) = van a := by
  rw [gen, Set.range_const]; rfl

lemma van_le : van a ≤ I ↔ a ∈ I := Ideal.span_singleton_le_iff_mem _

lemma mem_van (a : R) : a ∈ van a := van_le.mp le_rfl

lemma mem_van_iff {b : R} : b ∈ van a ↔ a ∣ b := Ideal.mem_span_singleton

lemma van_mul (a b : R) : van (a*b) = van a * van b :=
  (Ideal.span_singleton_mul_span_singleton ..).symm

lemma van_eq_top : van a = ⊤ ↔ IsUnit a := Ideal.span_singleton_eq_top

lemma van_one : van (1 : R) = ⊤ := van_eq_top.mpr isUnit_one

lemma map_van (f : R →+* S) (a : R) : (van a).map f = van (f a) := by
  rw [van, Ideal.map_span, Set.image_singleton]; rfl

lemma sup_proper [IsLocalRing R] {J : Ideal R}
    (hi : I ≠ ⊤) (hj : J ≠ ⊤) : I ⊔ J ≠ ⊤ :=
  ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (sup_le (IsLocalRing.le_maximalIdeal hi) (IsLocalRing.le_maximalIdeal hj))

lemma proper_of_le {J : Ideal R}
    (h : I ≤ J) (hj : J ≠ ⊤) : I ≠ ⊤ := ne_top_of_le_ne_top hj h

end Ideal

/-! ## Exchange -/

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Modulo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Calculation modulo an ideal

Congruence of ideals after adding another (`Same`), and Cartier
ideals on a subspace (`Cuts`). We will use these to organize the
arithmetic of controlled transforms and monomial factors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {R : Type} [CommRing R] {H G I J I' J' : Ideal R}

def Same (H I J : Ideal R) : Prop := H ⊔ I = H ⊔ J

namespace Same

@[refl] lemma refl : Same H I I := rfl
@[symm] lemma symm (e : Same H I J) : Same H J I := Eq.symm e
lemma trans (e : Same H I J) (e' : Same H J I') : Same H I I' := Eq.trans e e'

lemma of_eq (e : I = J) : Same H I J := by rw [e]

lemma mono (e : Same H I J) (h : H ≤ G) : Same G I J := by
  unfold Same at *
  rw [← sup_eq_left.mpr h, sup_assoc, sup_assoc, e]

lemma le_iff (e : Same H I J) (h : H ≤ G) : I ≤ G ↔ J ≤ G := by
  simpa [sup_le_iff, h] using Iff.of_eq (congrArg (· ≤ G) e)

lemma le (e : Same H I J) : I ≤ H ⊔ J := le_sup_right.trans (Eq.le e)

lemma of_le (h : I ≤ H ⊔ J) (h' : J ≤ H ⊔ I) : Same H I J :=
  le_antisymm (sup_le le_sup_left h) (sup_le le_sup_left h')


lemma add_left : Same H I (H ⊔ I) := of_le
  (le_sup_right.trans le_sup_right) le_rfl

lemma eq (e : Same H I J) (h : H ≤ I) (h' : H ≤ J) : I = J := by
  unfold Same at e
  rwa [sup_eq_right.mpr h, sup_eq_right.mpr h'] at e

lemma bot (e : Same ⊥ I J) : I = J := e.eq bot_le bot_le

lemma sup (e : Same H I J) (e' : Same H I' J') : Same H (I ⊔ I') (J ⊔ J') := by
  unfold Same at *
  rw [← sup_assoc, e, sup_right_comm H J, e', sup_right_comm H J', sup_assoc]

lemma mul_right (e : Same H I J) (I' : Ideal R) : Same H (I*I') (J*I') := by
  have := congrArg (fun K => H ⊔ K*I') e
  simpa only [Same, Ideal.sup_mul, ← sup_assoc,
    sup_eq_left.mpr (Ideal.mul_le_left : H*I' ≤ H)] using this

lemma mul_left (e : Same H I J) (I' : Ideal R) : Same H (I'*I) (I'*J) := by
  rw [mul_comm, mul_comm I']; exact e.mul_right _

lemma mul (e : Same H I J) (e' : Same H I' J') : Same H (I*I') (J*J') :=
  (e.mul_right _).trans (e'.mul_left _)

lemma pow (e : Same H I J) (n : ℕ) : Same H (I^n) (J^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul e

lemma map {S : Type} [CommRing S] (e : Same H I J) (f : R →+* S) :
    Same (H.map f) (I.map f) (J.map f) := by
  unfold Same at *
  rw [← Ideal.map_sup, ← Ideal.map_sup, e]

end Same

variable {E : Ideal R} {a t : R}

lemma mem_van_mul : a ∈ van t * I ↔ ∃ x ∈ I, t * x = a :=
  Ideal.mem_span_singleton_mul

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_SceneBorder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bridge from scenes to strict normal crossings
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

section

variable {X Y : Scheme.{0}} {f : X ⟶ Sp k} {i : Y ⟶ X} {y : Y} {c d : ℕ}

lemma map_top_iff {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {φ : R →+* S} [IsLocalHom φ] {I : Ideal R} :
    I.map φ = ⊤ ↔ I = ⊤ := by
  refine ⟨fun e => by_contra fun ne => ?_, fun e => by rw [e, Ideal.map_top]⟩
  apply (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  apply top_unique
  rw [← e, Ideal.map_le_iff_le_comap]
  intro x hx
  exact fun u => IsLocalRing.le_maximalIdeal ne hx ((isUnit_map_iff φ x).mp u)

end

lemma gen_eq_iSup_van {R ι : Type} [CommRing R] (z : ι → R) :
    gen z = ⨆ i, van (z i) := by
  apply eq_of_forall_ge_iff
  intro I
  simp_rw [gen_le, iSup_le_iff, van_le]

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_SmoothCharts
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

variable {f : X ⟶ Sp k}

noncomputable abbrev cl (y : X) : X.IdealSheafData :=
  vanishingIdeal (Closeds.closure {y})

lemma mem_cl (y z : X) : z ∈ (cl y).support ↔ z ≤ y := by
  change z ∈ ((vanishingIdeal (Closeds.closure {y})).support : Set X) ↔ _
  rw [coe_support_vanishingIdeal]
  exact specializes_iff_mem_closure.symm

abbrev Peaks (I : X.IdealSheafData) := {y : X // Maximal (· ∈ I.support) y}
noncomputable abbrev pieces (I : X.IdealSheafData) (y : Peaks I) := cl y.val

lemma finite_peaks [IsNoetherian X] (Z : Closeds X) :
    Set.Finite {x | Maximal (· ∈ Z) x} := by
  obtain ⟨T, hf, hc, hi, h⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible Z.isClosed
  have := hf.fintype
  refine (Set.finite_range fun t : T => (hi _ t.property).genericPoint).subset ?_
  intro x hx
  have hz : x ∈ (Z : Set X) := hx.1
  rw [h] at hz
  obtain ⟨t, ht, hx'⟩ := hz
  have g := (hi _ ht).isGenericPoint_genericPoint (hc _ ht)
  have hz' : _ ∈ (Z : Set X) := h.symm ▸ Set.mem_sUnion.mpr ⟨t,ht,g.mem⟩
  exact ⟨⟨t,ht⟩, ((g.specializes hx').antisymm (hx.2 hz' (g.specializes hx'))).eq⟩

end

end OAI.NumberTheory.Transcendence.Geo.SmoothID
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_Batcher
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

section Network

/-- A contiguous block of records in the network. -/
abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Read the first half of a block. -/
def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩

/-- Read the second half of a block. -/
def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩

/-- Write the two halves of a block. -/
def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩

@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]

@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]

@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega

/-- Equality of blocks can be checked separately on each half. -/
theorem eq_of_halves {b : ℕ} {α : Type*} {x y : Wires (b + 1) α}
    (h₀ : lo x = lo y) (h₁ : hi x = hi y) : x = y := by
  rw [← join_lo_hi x, ← join_lo_hi y, h₀, h₁]

variable {α : Type*} [LinearOrder α]

/-- Value written at the smaller index of a comparator. -/
def lower (up : Bool) (x y : α) : α := if up then min x y else max x y

/-- Value written at the larger index of a comparator. -/
def upper (up : Bool) (x y : α) : α := if up then max x y else min x y

/-- One merge phase. The two recursive calls are parallel disjoint blocks. -/
def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))

/-- Sort a block, with ascending order requested by `true`. -/
def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))

section Map

variable {β : Type*} [LinearOrder β]

omit [LinearOrder α] [LinearOrder β] in
theorem map_join {b : ℕ} (f : α → β) (x y : Wires b α) :
    f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  simp only [Function.comp_apply, join]
  split <;> rfl

/-- Thresholding commutes with every comparator, and hence with a full merge. -/
theorem merge_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ merge b up x = merge b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [merge, map_join, ih]
    congr 1 <;> congr 1 <;> funext i <;>
      cases up <;> simp [lower, upper, lo, hi, hf.map_min, hf.map_max]

/-- A monotone map can be pushed from the output to the input of the network. -/
theorem sort_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ sort b up x = sort b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [sort, merge_map f hf, map_join, ih]
    rfl

end Map

end Network

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

section Perm

variable {α : Type*}

/-- In wire order, joining two contiguous blocks concatenates their record lists. -/
theorem ofFn_join {b : ℕ} (x y : Wires b α) :
    List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
      Nat.pow_succ, Nat.mul_two]
  intro i hi hj
  rw [List.getElem_append]
  simp [List.getElem_ofFn, join]

theorem ofFn_halves {b : ℕ} (x : Wires (b + 1) α) :
    List.ofFn (lo x) ++ List.ofFn (hi x) = List.ofFn x := by
  rw [← ofFn_join, join_lo_hi]

variable [LinearOrder α]

/-- A single parallel comparison layer preserves all input records. -/
theorem compare_perm {n : ℕ} (up : Bool) (x y : Fin n → α) :
    (List.ofFn (fun i ↦ lower up (x i) (y i)) ++ List.ofFn (fun i ↦ upper up (x i) (y i))).Perm
      (List.ofFn x ++ List.ofFn y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [List.count_append] at ih
    simp only [List.count_append, List.ofFn_succ, List.count_cons]
    let wt (z : α) : ℕ := if z == a then 1 else 0
    have heads : wt (lower up (x 0) (y 0)) + wt (upper up (x 0) (y 0)) = wt (x 0) + wt (y 0) := by
      rcases le_total (x 0) (y 0) with h | h
      · cases up <;> simp [lower, upper, min_eq_left h, max_eq_right h, Nat.add_comm]
      · cases up <;> simp [lower, upper, min_eq_right h, max_eq_left h, Nat.add_comm]
    dsimp [wt] at heads
    omega

/-- A merge phase preserves the multiset of records of the input block. -/
theorem merge_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (merge b up x)).Perm (List.ofFn x) := by
  induction b with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [merge, ofFn_join, ← ofFn_halves x]
    exact ((ih _).append (ih _)).trans (compare_perm up (lo x) (hi x))

/-- The full network preserves every record and its multiplicity. -/
theorem sort_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (sort b up x)).Perm (List.ofFn x) := by
  induction b generalizing up with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [sort]
    refine (merge_perm _ _ _).trans ?_
    rw [ofFn_join, ← ofFn_halves x]
    exact (ih true _).append (ih false _)

end Perm

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

section Pulse

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

theorem opposite_residues (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x % (2 * n) = x % n ∧ (x + n) % (2 * n) = x % n + n) ∨
    (x % (2 * n) = x % n + n ∧ (x + n) % (2 * n) = x % n) := by
  let r := x % (2 * n)
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ ⟨2, Nat.mul_comm ..⟩
  have hopp : (r + n) % (2 * n) = (x + n) % (2 * n) := Nat.mod_add_mod ..
  change (r = _ ∧ _) ∨ (r = _ ∧ _)
  rw [← hsmall, ← hopp]
  by_cases h : r < n
  · left
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show r + n < 2 * n by omega)]
    exact ⟨rfl, rfl⟩
  · right
    have h₁ : r % n = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h₂ : (r + n) % (2 * n) = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h₁, h₂]
    omega

/-- The smaller Boolean output at each opposite pair is a pulse with the
excess over half the original width. -/
theorem pulse_and {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i && pulse (2 * n) shift ones (i + n)) =
      pulse n shift (ones - n) i := by
  simp only [pulse, ← Bool.decide_and, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- The larger Boolean output at each opposite pair is a pulse capped at
half the original width. -/
theorem pulse_or {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i || pulse (2 * n) shift ones (i + n)) =
      pulse n shift (min ones n) i := by
  simp only [pulse, ← Bool.decide_or, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  have hlt := Nat.mod_lt (i + shift) hn
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

end Pulse

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

theorem width_succ (b : ℕ) : 2 ^ (b + 1) = 2 * 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_comm]

def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

/-- The Boolean block with `k` ones in the specified order. -/
def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)

theorem min_bool (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
theorem max_bool (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl

theorem splitMin (b s k : ℕ) :
    (fun i ↦ min (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (k - 2 ^ b) := by
  funext i
  change min (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [min_bool, width_succ, pulse_and (Nat.pow_pos (by decide))]
  rfl

theorem splitMax (b s k : ℕ) :
    (fun i ↦ max (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (min k (2 ^ b)) := by
  funext i
  change max (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [max_bool, width_succ, pulse_or (Nat.pow_pos (by decide))]
  rfl

theorem merge_pulse (b : ℕ) (up : Bool) (s k : ℕ) (hk : k ≤ 2 ^ b) :
    merge b up (pulseBlock b s k) = orderedBits b up k := by
  induction b generalizing k up with
  | zero =>
    funext i
    have hi : i.val = 0 := by have := i.isLt; simp at this; omega
    cases up <;> simp [merge, orderedBits, pulseBlock, pulse] <;> omega
  | succ b ih =>
    have hwidth := width_succ b
    have hsmall : k - 2 ^ b ≤ 2 ^ b := by omega
    have hlarge : min k (2 ^ b) ≤ 2 ^ b := min_le_right ..
    cases up <;> simp only [merge, lower, upper, Bool.false_eq_true, ite_false, if_false, ite_true, if_true,
      splitMin, splitMax, ih _ _ hsmall, ih _ _ hlarge]
    all_goals
      apply eq_of_halves <;> simp only [lo_join, hi_join]
      all_goals
        funext i
        have := i.isLt
        simp only [orderedBits, lo, hi, Bool.false_eq_true, ite_false, if_false, ite_true, if_true, decide_eq_decide]
        omega

theorem cut_mono {α : Type*} [LinearOrder α] (a : α) :
    Monotone (fun x ↦ decide (a ≤ x)) := by
  intro x y h
  exact Bool.le_iff_imp.mpr (by simpa using fun hax : a ≤ x ↦ hax.trans h)

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

section Layers

variable {α : Type*}

/-- Read an aligned block of `2^k` records from the global array. -/
def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)

theorem leftBase (k site : ℕ) : (2 * site) * 2 ^ k = site * 2 ^ (k + 1) := by
  rw [Nat.pow_succ]
  ac_rfl

theorem rightBase (k site : ℕ) :
    (2 * site + 1) * 2 ^ k = site * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.add_mul, Nat.one_mul, leftBase]

@[simp] theorem lo_block (k site : ℕ) (x : ℕ → α) :
    lo (block (k + 1) site x) = block k (2 * site) x := by
  funext i
  simp [lo, block, leftBase]

@[simp] theorem hi_block (k site : ℕ) (x : ℕ → α) :
    hi (block (k + 1) site x) = block k (2 * site + 1) x := by
  funext i
  simp only [hi, block, rightBase]
  congr 1
  omega

variable [LinearOrder α]

/-- Even-numbered blocks in phase `a` are ascending. -/
def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)

@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]

end Layers

/-! ## Explicit-layer API -/

theorem phaseDirection_eq (a i : ℕ) : phaseDirection a i = !(i.testBit a) := by
  simp [phaseDirection, Nat.testBit_eq_decide_div_mod_eq, ← decide_not]

variable {α : Type*} [LinearOrder α]

variable {b : ℕ}

def firstBlock (b : ℕ) {σ : Type*} (x : ℕ → σ) : Wires b σ := fun i => x i

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_Clip
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clipping a product of numerical expansions

Each factor has an exact expansion in short integer terms times powers
of two; exponents near or outside two cutoffs will be exceptional.
We need the exceptional factors to be sparse.

* Preliminary clipping below an input exponent, paid using a bound
  on the **whole** input.
* Truncate away products with too many low terms, paying a small error.
  Here it's crucial that we bound high terms only in aggregate with
  the ordinary terms (by subtraction).
* Clip positive **combined** exponents for free modulo 2.
* Thus even high terms are sparse in each surviving product.

See `clip_prod` and `Clip.high_bound`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I : Type} [Fintype I]

open Finset

omit [Fintype I] in
theorem prod_two_zpow (s : Finset I) (e : I → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ e i = 2 ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, ih, sum_insert hi, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

omit [Fintype I] in
theorem abs_prod_le_two_zpow {s : Finset I} {f : I → ℝ} {e : I → ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2 ^ e i) {m : ℤ} (hm : ∑ i ∈ s, e i ≤ m) :
    |∏ i ∈ s, f i| ≤ 2 ^ m := by
  apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)
  rw [← prod_two_zpow]
  apply le_trans (map_prod absHom f _).le
  exact Finset.prod_le_prod (fun i _ => abs_nonneg _) h

omit [Fintype I] in
theorem abs_sum_le_two_zpow {s : Finset I} {f : I → ℝ} {e : ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2 ^ e) {b : ℕ} (hc : s.card ≤ 2^b)
    {m : ℤ} (hm : b + e ≤ m) :
    |∑ i ∈ s, f i| ≤ 2 ^ m := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ s, (2 : ℝ)^e := sum_le_sum h
    _ ≤ 2 ^ ((b:ℤ)+e) := by
      rw [sum_const, nsmul_eq_mul, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by norm_num) _)
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) hm

theorem abs_mul_le_two {x y : ℝ} {a b c : ℤ}
    (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ b) (hc : a+b ≤ c) :
    |x*y| ≤ 2 ^ c := by
  rw [abs_mul]
  apply le_trans (mul_le_mul hx hy (abs_nonneg _) (zpow_nonneg (by norm_num) _))
  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) hc

theorem abs_sub_le_two {x y : ℝ} {a b : ℤ}
    (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ a) (hab : a+1 ≤ b) :
    |x-y| ≤ 2 ^ b := by
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add hx hy)
  apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab)
  rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), mul_two]

theorem abs_two_zpow_le (a : ℤ) : |(2:ℝ) ^ a| ≤ 2 ^ a :=
  (abs_of_nonneg (zpow_nonneg (by norm_num) _)).le

/-- Omit terms by a condition on the set of low factors. -/
theorem abs_sum_product_tail [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
    (f : (i : I) → J i → ℝ) (low : (i : I) → J i → Prop) [∀ i, DecidablePred (low i)]
    (omitSet : Finset I → Prop) [DecidablePred omitSet]
    (a fee : ℤ)
    (hlo : ∀ i, |∑ j with low i j, f i j| ≤ 2 ^ (a - fee))
    (hrest : ∀ i, |∑ j with ¬low i j, f i j| ≤ 2 ^ a)
    (b : ℤ)
    (hcost : ∀ S, omitSet S → Fintype.card I * (a+1) - S.card * fee ≤ b) :
    |∑ j : ∀ i, J i with omitSet {i | low i (j i)}, ∏ i, f i (j i)| ≤ 2 ^ b := by

  let L (j : ∀ i, J i) : Finset I := {i | low i (j i)}
  rw [← sum_fiberwise_of_maps_to (t := univ.filter omitSet) (g := L)
    (by intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)]
  apply abs_sum_le_two_zpow (e := b - Fintype.card I) (b := Fintype.card I)
  · intro S hS
    have hs := (mem_filter.mp hS).2
    rw [show (univ.filter (fun j => omitSet (L j))).filter (L · = S) =
        univ.filter (L · = S) by ext j; simp; intro h; rwa [h]]
    have expand :
        (∏ i, ∑ j with (low i j ↔ i ∈ S), f i j) =
          ∑ j with L j = S, ∏ i, f i (j i) := by
      simp only [sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero]
      apply sum_congr rfl
      intro j _
      simp [Finset.ext_iff, L]
    rw [← expand]
    apply abs_prod_le_two_zpow (e := fun i => a - if i ∈ S then fee else 0)
    · intro i _
      by_cases hi : i ∈ S
      · simpa [hi] using hlo i
      · simpa [hi] using hrest i
    · rw [sum_sub_distrib, ← sum_filter]
      simpa using show (Fintype.card I : ℤ)*a - S.card*fee ≤ b - Fintype.card I by
        linarith [hcost S hs]
  · simpa using card_le_card (filter_subset omitSet univ)
  · omega

/-- Keep an expansion term if the input exponent wasn't too deep, not too many
factors are low, and the final exponent is nonpositive. -/
def Clip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  -(L : ℤ)*w*N ≤ d ∧ B * #{i | 2*e i ≤ -(L : ℤ)*w} ≤ N ∧ d + ∑ i, e i ≤ 0

instance instDecidableClip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem Clip.lower {B L w N : ℕ} {d : ℤ} {e : I → ℤ} (h : Clip B L w N d e)
    (he : ∀ i, -(L : ℤ)*w ≤ e i) (hc : Fintype.card I ≤ N) :
    -2*(L : ℤ)*w*N ≤ d + ∑ i, e i := by
  have s := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at s
  have c := mul_le_mul_of_nonneg_left (show (Fintype.card I : ℤ) ≤ N by exact_mod_cast hc)
    (show 0 ≤ (L : ℤ)*w by positivity)
  linarith [h.1]


theorem Clip.high_bound {B L w N : ℕ} {d : ℤ} {e : I → ℤ} (h : Clip B L w N d e)
    (he : ∀ i, -(L : ℤ)*w ≤ e i) (hc : Fintype.card I ≤ N)
    (hL : 0 < L) (hw : 0 < w) :
    B * #{i | 2*(B : ℤ)*L*w ≤ e i} ≤ N := by
  let bit := 2*(B : ℤ)*L*w
  have p : 0 ≤ (L : ℤ)*w := by positivity
  have s : ∑ i, (if bit ≤ e i then bit else 0) ≤ ∑ i, (e i + (L : ℤ)*w) := by
    apply sum_le_sum
    intro i _
    split <;> linarith [he i]
  rw [← sum_filter, sum_add_distrib, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at s
  have c := mul_le_mul_of_nonneg_left (show (Fintype.card I : ℤ) ≤ N by exact_mod_cast hc) p
  rw [← Int.ofNat_le, Int.natCast_mul]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(L : ℤ)*w by positivity)
  unfold bit at s
  linarith [h.1, h.2.2]


theorem factor_bounds (B C L w : ℕ)
    (hB : 0 < B) (hL : 8*B*(C+2) ≤ L)
    (e v : I → ℤ) (x : ℝ)
    (hx : |x| ≤ 2 ^ (C*w))
    (hv : ∀ j, |v j| ≤ 2 ^ (C*w))
    (hc : Fintype.card I ≤ 2 ^ (C*w))
    (he : x = ∑ j, 2 ^ e j * (v j : ℝ)) :
    |∑ j with 2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ (((C:ℤ)*w + 1) - 2*B*(C+2)*w) ∧
    |∑ j with ¬2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ ((C:ℤ)*w + 1) := by
  have hL' : 8*(B:ℤ)*(C+2)*w ≤ L*w := by
    exact_mod_cast Nat.mul_le_mul_right w hL
  have hB' : (C:ℤ)*w ≤ B*(C+2)*w := by
    rw [← one_mul (C:ℤ)]
    gcongr <;> omega
  have low :
      |∑ j with 2*e j ≤ -(L:ℤ)*w, (2:ℝ) ^ e j * (v j : ℝ)|
        ≤ 2 ^ (-(2*(B:ℤ)*(C+2)*w)) := by

    apply abs_sum_le_two_zpow (e := -(3*(B:ℤ)*(C+2)*w)) (b := C*w)
    · intro j hj
      apply abs_mul_le_two (abs_two_zpow_le _) (b := ((C*w:ℕ):ℤ))
      · rw [zpow_natCast]
        exact_mod_cast hv j
      · push_cast
        linarith [(mem_filter.mp hj).2]
    · exact (card_filter_le ..).trans (by simpa using hc)
    · push_cast
      linarith
  constructor
  · apply le_trans low (zpow_le_zpow_right₀ (by norm_num) _)
    linarith [show 0 ≤ (C:ℤ)*w by positivity]
  · rw [← sum_filter_add_sum_filter_not univ (fun j => 2*e j ≤ -(L:ℤ)*w)] at he
    rw [← sub_eq_of_eq_add' he]
    apply abs_sub_le_two (a := (C:ℤ)*w)
    · rwa [← Int.natCast_mul, zpow_natCast]
    · exact low.trans (zpow_le_zpow_right₀ (by norm_num)
        ((neg_nonpos.mpr (by positivity)).trans (by positivity)))
    · exact le_rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_DSLLift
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

lemma JointPairs.of_mem {I A : Type} {R : σ → Prop} {table : σ → I → A} {t : σ} (h : R t) :
    JointPairs R table (table t) :=
  fun _ _ => ⟨t, h, rfl, rfl⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_DiskRouting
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

theorem slots_vanish (c : I → Fin 3) (i : I) (h : c i ≠ 0) :
    ∀ l, slots c i l = 0
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [slots, h, slots_vanish c i h l]


section

variable [Fintype I] [DecidableEq I]
open Finset

theorem colors_count (i a b : I) (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) :
    Fintype.card (I → Fin 3) ≤
      27 * (∑ c : I → Fin 3, if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0) := by
  let success (c : I → Fin 3) := c i = 0 ∧ c a = 1 ∧ c b = 2
  let force (c : I → Fin 3) (j : I) :=
    if j = i then 0 else if j = a then 1 else if j = b then 2 else c j
  have forced c : success (force c) := by
    simp [success,force,ia.symm,ib.symm,ab.symm]
  let f (c : I → Fin 3) : (Fin 3 × Fin 3 × Fin 3) × Subtype success :=
    ((c i,c a,c b),⟨force c, forced c⟩)
  have inj : Function.Injective f := by
    intro c d h
    obtain ⟨⟨hi,ha,hb⟩,he⟩ :
        (c i = d i ∧ c a = d a ∧ c b = d b) ∧ force c = force d := by
      simpa [f] using h
    funext j
    by_cases ji : j = i
    · rwa [ji]
    by_cases ja : j = a
    · rwa [ja]
    by_cases jb : j = b
    · rwa [jb]
    simpa [force,ji,ja,jb] using congrFun he j
  simpa [Fintype.card_subtype, success] using Fintype.card_le_of_injective f inj


end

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
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarProject
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projections of soup languages

A projection is a map forgetting some of the information on a record. It
maps balanced configurations upstairs to balanced configurations downstairs.
Fibers can therefore be studied over one fixed panel. An equivalence criterion
is unique liftability, which simplifies annotation by deterministic certificates.
We apply this in particular to "decks": knits with an extra layer of
numerical states.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {b : ℕ} {D : Type}

/-! ## Economical coding of sockets -/

/-! ## Numerical layers -/

namespace Deck

variable {V : Type}

variable {x : Fin b → Bool}

theorem sigma_decompose {X : Type} {Y : X → Type}
    (g : V → Sigma Y) {f : V → X} (hf : ∀ v, (g v).1 = f v) :
    ∃ s : ∀ v, Y (f v), g = fun v => ⟨_, s v⟩ := by
  rw [← funext hf]
  exact ⟨fun v => (g v).2, rfl⟩

end Deck

/-! ## Disintegration over projected configurations -/

open Classical

variable {I : Type} [Fintype I]

variable {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem Grammar.sum_pi_fiber {R : Type*} [AddCommMonoid R]
    (π : ∀ i, Y i → X i) (g : (∀ i, Y i) → R) :
    ∑ y, g y = ∑ x : ∀ i, X i, ∑ y : ∀ i, {y // π i y = x i}, g (fun i => (y i).1) := by
  let rearr : ((x : ∀ i, X i) × (∀ i, {y // π i y = x i})) ≃
              (∀ i, (x : X i) × {y // π i y = x}) := {
    toFun p i := ⟨p.1 i, p.2 i⟩
    invFun q := ⟨fun i => (q i).1, fun i => (q i).2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  let e := rearr.trans (Equiv.piCongrRight fun i => Equiv.sigmaFiberEquiv (π i))
  rw [← e.sum_comp, Fintype.sum_sigma]
  rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarZipper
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

theorem read_list {a b : List X} {c d : List (Option X)}
    (h : a.map some ++ none :: c = b.map some ++ none :: d) :
    a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp at h
      obtain ⟨rfl,h⟩ := h
      simpa using ih h

theorem card_lists [Fintype I] [Finite X] {f : Y → I → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, ∑ i, (f y i).length ≤ n) :
    Nat.card Y ≤ (Nat.card X + 2)^(n + Fintype.card I) := by
  let enc (is : List I) (y : Y) := is.flatMap fun i => (f y i).map some ++ [none]
  have read (is : List I) (y z : Y) (h : enc is y = enc is z) :
      ∀ i ∈ is, f y i = f z i := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have he : (f y i).map some ++ none :: enc is y =
          (f z i).map some ++ none :: enc is z := by simpa [enc] using h
      obtain ⟨h₁,h₂⟩ := read_list he
      simpa using And.intro h₁ (ih h₂)
  have inj : Injective (enc Finset.univ.toList) :=
    fun y z h => hf (funext fun i => read _ y z h i (by simp))
  rw [show Nat.card X + 2 = Nat.card (Option X) + 1 by simp]
  refine (finite_card_list inj fun y => ?_).2
  simpa [enc, List.length_flatMap, Finset.sum_add_distrib] using hn y

/-- Count tuples of soups with bounded total length. -/
theorem card_soups [Fintype I] {Z : I → Type} [∀ i, Finite (Z i)]
    {m : ℕ} (hm : ∀ i, Nat.card (Z i) ≤ m)
    {f : Y → ∀ i, Multiset (Z i)} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, ∑ i, (f y i).card ≤ n) :
    Nat.card Y ≤ (m + 2)^(n + Fintype.card I) := by
  let key (i : I) : Z i ↪ Fin m :=
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (hm i))
  have inj : Injective (fun y i => ((f y i).map (key i)).toList) := by
    intro y z h
    refine hf (funext fun i => Multiset.map_injective (key i).injective ?_)
    simpa using congrArg (fun l : List (Fin m) => (l : Multiset (Fin m))) (congrFun h i)
  simpa using card_lists inj (n := n) (fun y => by simpa using hn y)

end Grammar

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarReset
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

theorem overhead_mono {e n' Z' d d' : ℕ}
    (hn : n ≤ n') (hZ : Z ≤ Z') (hd : d ≤ d') :
    overhead K e n Z d ≤ overhead K e n' Z' d' := by
  unfold overhead
  dsimp only
  gcongr <;> omega

section

variable [NeZero b]

namespace Reset

/-- Structural data retained from the record. -/
abbrev Profile (b : ℕ) (D : Type) (K Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K+1) × (D → (Finset.Icc (-(Z:ℤ)) (Z:ℤ)))

end Reset
end

/-! ## Initialization -/

/-- A sigma counting helper (e.g., full record count). -/
theorem card_semidirect {X : Type} [Finite X] {Y : X → Type} [∀ i, Finite (Y i)]
    {m n : ℕ} (hm : Nat.card X ≤ m) (hn : ∀ i, Nat.card (Y i) ≤ n) :
    Nat.card (Sigma Y) ≤ m * n := by
  let := Fintype.ofFinite X
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _i : X, n := Finset.sum_le_sum fun i _ => hn i
    _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right n hm

/-! ## Accounting across bundles -/

variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}

variable {j : ℤ}
  {q N : ℕ}
  {P : ℤ → Prop}

theorem card_le_terms (hb : ∀ i, 0 < b i) : Fintype.card I ≤ ∑ i, b i := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ b i from hb i)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarExpand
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

theorem qpos : 0 < p.q :=
  Nat.mul_pos (Nat.mul_pos (by decide) p.apos) (Nat.succ_pos _)

theorem bpos : 0 < p.B :=
  Nat.mul_pos (by decide) (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)
    (Nat.pow_pos p.qpos))

theorem rate_pos : 0 < p.rate := Nat.mul_pos (by decide) p.apos

theorem ML : 2*p.M < p.L := Nat.lt_of_succ_le (le_max_right ..)

theorem lpos : 0 < p.L := (Nat.zero_le _).trans_lt p.ML

theorem LH : p.L ≤ p.H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.bpos)

def low (w : ℕ) (e : ℤ) : ℕ :=
  if 2*e ≤ -(p.L:ℤ) * patchBits w then 1 else 0

def high (w : ℕ) (e : ℤ) : ℕ :=
  if 2*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0

theorem low_le_one (w : ℕ) (e : ℤ) : p.low w e ≤ 1 := by unfold low; split <;> simp

end Params

/-! ## Gate extension -/

variable {D : Type}

inductive Field4
  | vol | neg | low | exponent
  deriving DecidableEq

instance instFintypeField4 : Fintype Field4 :=
  ⟨{.vol, .neg, .low, .exponent}, fun x => by cases x <;> simp⟩

abbrev Extended (D : Type) := D ⊕ Field4

theorem extended_card [Finite D] : Nat.card (Extended D) = Nat.card D + 4 := by
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Field4),
    show Fintype.card Field4 = 4 from by decide]

def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .neg => n
  | .inr .low => l
  | .inr .exponent => e

theorem four_bound {A : ℤ} {old : D → ℤ} {v n l e : ℤ}
    (h : ∀ d, |old d| ≤ A) (hv : |v| ≤ A) (hn : |n| ≤ A) (hl : |l| ≤ A) (he : |e| ≤ A) :
    ∀ d, |four old v n l e d| ≤ A := by
  rintro (d|f)
  · exact h d
  · cases f <;> assumption

namespace Params

variable (p : Params)

/-- Budget paid for exponent depth in this round. -/
def depth (w N : ℕ) := 2*p.L * patchBits w * N

section
variable {I : Type}
  [Fintype I]
  (w N : ℕ)
  (j : ℤ)
  (old : I → D → ℤ)
  (m : I → ℕ)
  (e : I → ℤ)

theorem sum_low : ∑ i, p.low w (e i) =
    Finset.card {i | 2*e i ≤ -(p.L:ℤ) * patchBits w} := by simp [low]

theorem sum_high : ∑ i, p.high w (e i) =
    Finset.card {i | 2*(p.B:ℤ)*p.L*patchBits w ≤ e i} := by simp [high]

theorem forall_fields (P : Extended D → Prop) :
    (∀ d, P d) ↔
      (∀ d, P (.inl d)) ∧ P (.inr .vol) ∧ P (.inr .neg) ∧
      P (.inr .low) ∧ P (.inr .exponent) := by
  refine ⟨fun h => ⟨fun d => h _,h _,h _,h _,h _⟩, ?_⟩
  rintro ⟨h,_,_,_,_⟩ (d|f)
  · exact h d
  · cases f <;> assumption

end

/-! ## Single-window bounds -/

variable {b : ℕ}
  {w Z n : ℕ}

section

theorem mild {e : ℤ} (h : p.low w e + p.high w e = 0) :
    (-(p.L:ℤ)+p.M) * patchBits w < e ∧ e < (p.H:ℤ) * patchBits w := by
  have he := h
  simp [low, high] at he

  constructor
  · have hL : 2*(p.M:ℤ) * patchBits w ≤ (p.L:ℤ)*patchBits w := by
      exact_mod_cast Nat.mul_le_mul_right (patchBits w) p.ML.le
    linarith
  · unfold H
    push_cast
    omega

end

/-! ## Catalog assembly -/

/-! ## Updating local invariants -/

/-- Enough charge headroom on the old side to cleanly state the update. -/
def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w

/-! ## Joint use of local bounds -/

variable {I : Type}
  [Fintype I]
  {N S : ℕ}
  {j : ℤ}

/-- Joint expense accounting. -/
theorem joint_shrink (m k t m' : I → ℕ) (d : ℤ) (e : I → ℤ)
    (hw : 0 < w) (hc : Fintype.card I ≤ N)
    (hm : ∑ i, m i ≤ N)
    (hk : p.rate * ∑ i, k i ≤ N)
    (ht : 4*p.a*p.K * ∑ i, t i ≤ N)
    (hclip : Clip p.B p.L (patchBits w) N d e)
    (he : ∀ i, -(p.L:ℤ) * patchBits w ≤ e i)
    (hlocal : ∀ i, 4*p.a * m' i ≤ m i + 4*p.a*p.K * t i + p.rate*k i +
      p.damage * (p.low w (e i) + p.high w (e i))) :
    p.a * ∑ i, m' i ≤ N ∧ -(p.depth w N : ℤ) ≤ d + ∑ i, e i := by
  constructor
  · have lo := hclip.2.1
    have hi := hclip.high_bound he hc p.lpos (Nat.mul_pos (by decide) hw)
    rw [← sum_low, B, mul_assoc] at lo
    rw [← sum_high] at hi
    change (2*p.damage) * (∑ i, p.high w (e i)) ≤ N at hi
    rw [mul_assoc] at hi
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlocal i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [mul_add p.damage, mul_assoc] at h
    omega
  · have h := hclip.lower he hc
    unfold depth
    push_cast
    simpa only [neg_mul] using h

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarStep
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

variable (m z t : ℕ)

theorem dim_mono : Monotone dim := by intro x y h; unfold dim; omega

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
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_HostNetwork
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

open Batcher
variable {α : Type}
  {b h : ℕ}

/-! ## Layout -/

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

theorem owe_succ (x j : ℕ) :
    Owe x (j+1) ↔ x % 2 = 0 ∧ Owe (x/2) j := by
  constructor
  · intro h
    have := h 0 (by omega)
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at this
    exact ⟨by omega, fun t ht => by rw [← Nat.testBit_add_one]; exact h _ (by omega)⟩
  · rintro ⟨hx, h⟩ (_|t) ht
    · simp [Nat.testBit_zero, hx]
    · rw [Nat.testBit_add_one]
      exact h _ (by omega)

theorem borrow {x : ℕ} (hx : 0 < x) (j : ℕ) :
    (x-1).testBit j = (x.testBit j ^^ decide (Owe x j)) := by
  induction j generalizing x with
  | zero =>
      by_cases e : x % 2 = 1
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 0 by omega]
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 1 by omega]
  | succ j ih =>
      simp only [owe_succ, Nat.testBit_add_one]
      by_cases e : x % 2 = 0
      · rw [show (x-1)/2 = x/2 - 1 by omega]
        simpa [e] using (ih (x := x/2) (by omega))
      · rw [show (x-1)/2 = x/2 by omega]
        simp [e]

end Shift

open Shift

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_Jobs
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

variable (tag : Row → Key)

theorem mem_fiber {r : Row} {s : Multiset Row} {k : Key} :
    r ∈ fiber tag s k ↔ r ∈ s ∧ tag r = k := Multiset.mem_filter

theorem fiber_injective : Function.Injective (fiber tag) := by
  intro x y h
  ext r
  have := congrArg (Multiset.count r) (congrFun h (tag r))
  simpa [fiber, Multiset.count_filter] using this

theorem fiber_pure {s : Multiset Row} {k : Key} (hs : ∀ r ∈ s, tag r = k) (k' : Key) :
    fiber tag s k' = if k = k' then s else 0 := by
  split
  · subst k'; exact Multiset.filter_eq_self.mpr hs
  · apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    obtain ⟨hr, hr'⟩ := (mem_fiber tag).mp hr
    exact absurd ((hs r hr).symm.trans hr') ‹_›

/-- Recover a grouped fiber from a sum. -/
theorem fiber_sum {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) :
    fiber tag (∑ i, f i) k = ∑ i, if key i = k then f i else 0 := by
  simp only [map_sum, Finset.sum_apply, fiber_pure tag (hk _)]

theorem fiber_sum_hit {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (hinj : Function.Injective key) (i : I) :
    fiber tag (∑ i, f i) (key i) = f i := by
  simp [fiber_sum tag f key hk, hinj.eq_iff]

theorem fiber_sum_miss {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) (h : ∀ i, key i ≠ k) :
    fiber tag (∑ i, f i) k = 0 := by
  simp [fiber_sum tag f key hk, h]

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

namespace Faithful

variable {key : Job → Key} {tag : Row → Key}
  {emit : (j : Job) → State j → Multiset Row}
variable (h : Faithful key tag emit)
include h

theorem read {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : p) :
    fiber tag (aggregate emit p c) (key j.val) = emit j.val (c j) :=
  fiber_sum_hit tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) hp j

theorem read_miss (p : Finset Job) (c : Choices State p) (k : Key)
    (hk : ∀ j : p, key j.val ≠ k) :
    fiber tag (aggregate emit p c) k = 0 :=
  fiber_sum_miss tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) k hk

theorem detects {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : Job) :
    j ∈ p ↔ ∃ s, fiber tag (aggregate emit p c) (key j) = emit j s := by
  refine ⟨fun hj => ⟨_, h.read hp c ⟨j,hj⟩⟩, ?_⟩
  rintro ⟨s,hs⟩
  by_cases hk : ∃ i : p, key i.val = key j

  · obtain ⟨i,hi⟩ := hk
    rw [← hi, h.read hp] at hs
    exact h.separates _ _ _ _ hs ▸ i.property
  · rw [h.read_miss p c (key j) (not_exists.mp hk)] at hs
    exact absurd hs.symm (h.ne j s)

/-- Aggregate recovery: profile uniqueness. -/
theorem profile_eq {p q : Finset Job} {c : Choices State p} {d : Choices State q}
    (hp : Distinct key p) (hq : Distinct key q)
    (he : aggregate emit p c = aggregate emit q d) : p = q := by
  ext j
  rw [h.detects hp c, h.detects hq d, he]

/-- Aggregate recovery: uniqueness of all job executions. -/
theorem choices_inj {p : Finset Job} (hp : Distinct key p) :
    Function.Injective (aggregate emit p) := by
  intro c d he
  funext j
  apply h.inj
  rw [← h.read hp, ← h.read hp, he]

/--
A criterion to express a row multiset as an aggregate:
each nonempty tag fiber can be realized separately by some job.
-/
theorem realizes [Finite Job] (m : Multiset Row)
    (hm : ∀ k, fiber tag m k ≠ 0 → ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k) :
    ∃ p : Finset Job, Distinct key p ∧ ∃ c : Choices State p, aggregate emit p c = m := by
  let := Fintype.ofFinite Job
  let p := Finset.univ.filter fun j => ∃ s, emit j s = fiber tag m (key j)
  have hj (j : p) := (Finset.mem_filter.mp j.property).2
  choose c hc using hj
  have hp : Distinct key p := by

    intro i j he
    apply Subtype.ext
    apply h.separates _ _ (c i) (c j)
    rw [hc, hc, show key i.val = _ from he]
  refine ⟨p,hp,c,fiber_injective tag ?_⟩
  funext k
  by_cases hk : ∃ i : p, key i.val = k
  · obtain ⟨i,rfl⟩ := hk
    exact (h.read hp c i).trans (hc i)
  · rw [h.read_miss p c k (not_exists.mp hk)]
    symm; by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := hm k hm'
    exact hk ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj'⟩⟩, rfl⟩

/--
Re-index an aggregate sum.

For each profile passing the external `outer` test, sum over
executions passing the `inner` test. `test` must certify this split
of validity for each profile (with distinct keys) and execution.
-/
theorem tally [Finite Job] [∀ j, Finite (State j)] {R : Type*} [AddCommMonoid R]
    (f : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (inner : (p : Finset Job) → Choices State p → Prop)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c,
      valid (aggregate emit p c) ↔ outer p ∧ inner p c) :
    ∑ᶠ m : {m // valid m}, f m.val =
      ∑ᶠ p : {p // outer p}, ∑ᶠ c : {c // inner p.val c}, f (aggregate emit p.val c.val) := by
  let P := {p // outer p}
  let C (p : P) := {c // inner p.val c}
  let pack (x : Σ p, C p) : {m // valid m} :=
    ⟨aggregate emit x.1.val x.2.val,
      (test _ (distinct _ x.1.property) _).mpr ⟨x.1.property, x.2.property⟩⟩
  have bij : Function.Bijective pack := by

    constructor
    · rintro ⟨p,c⟩ ⟨q,d⟩ e
      have e' : aggregate emit p.val c.val = aggregate emit q.val d.val :=
        congrArg Subtype.val e
      have hp := distinct _ p.property
      have : p = q := Subtype.ext (h.profile_eq hp (distinct _ q.property) e')
      subst q
      have : c = d := Subtype.ext (h.choices_inj hp e')
      subst d; rfl
    · rintro ⟨m,hm⟩
      obtain ⟨p,hp,c,rfl⟩ := h.realizes m (localize m hm)
      obtain ⟨o,i⟩ := (test p hp c).mp hm
      exact ⟨⟨⟨p,o⟩,⟨c,i⟩⟩,rfl⟩
  refine (finsum_comp_equiv (f := fun m => f m.val) (Equiv.ofBijective pack bij)).symm.trans ?_
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl

/--
Product variant when validity just uses the profile, with row
weights in a commutative semiring.
-/
theorem tally_prod [Finite Job] [∀ j, Finite (State j)] {R : Type*} [CommSemiring R]
    (wt : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (factor : Finset Job → R)
    (weight : (j : Job) → State j → R)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c, valid (aggregate emit p c) ↔ outer p)
    (wt_agg : ∀ p c, wt (aggregate emit p c) = factor p * ∏ j : p, weight j.val (c j)) :
    ∑ᶠ m : {m // valid m}, wt m.val =
      ∑ᶠ p : {p // outer p}, factor p.val * ∏ j : p.val, ∑ᶠ s, weight j.val s := by
  rw [h.tally wt valid outer (fun _ _ => True) localize distinct (by simpa)]
  apply finsum_congr
  intro p
  simp only [wt_agg]

  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact (Equiv.subtypeUnivEquiv (fun _ => trivial)).sum_comp
    (fun c : Choices State p.val => factor p.val * ∏ j : p.val, weight j.val (c j))

end Faithful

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

theorem mem_serialize (C : Capsule Key Packet b) (r : Key × Fin b × Packet) :
    r ∈ C.serialize ↔ ∃ i : C.Slots, r = (C.key,i.castLE C.index.isLt,C.packets i) := by
  simp [serialize, Multiset.mem_sum]

theorem serialize_card (C : Capsule Key Packet b) : C.serialize.card = C.length := by
  simp [serialize, Multiset.card_sum, Slots, length]

theorem serialize_inj : Function.Injective (serialize : Capsule Key Packet b → _) := by
  rintro ⟨k,i,v⟩ ⟨l,j,w⟩ he
  have : i = j := by
    have h := congrArg Multiset.card he
    rw [serialize_card, serialize_card] at h
    exact Fin.ext (Nat.succ.inj h)
  subst j
  have step (r : Fin (i.val+1)) : k = l ∧ v r = w r := by
    have h : (k,r.castLE i.isLt,v r) ∈ serialize ⟨k,i,v⟩ :=
      (mem_serialize _ _).mpr ⟨r,rfl⟩
    rw [he, mem_serialize] at h
    obtain ⟨s, hs⟩ := h
    have hr : r = s := Fin.ext (congrArg (fun a => a.2.1.val) hs)
    subst s
    exact ⟨congrArg Prod.fst hs, congrArg (fun a => a.2.2) hs⟩
  have := (step 0).1
  have : v = w := funext fun r => (step r).2
  subst l w; rfl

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
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseBProfile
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
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SoupCalculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More emission calculus

Derived costs for:
* case splits,
* addressing,
* testing a whole sparse image is zero.

See `SoupFast`. As in `DSL`, correctness is required only for signals
on the state type. These lemmas are especially for use in the
second cut in the tensor diagonal; near-linear costs are not needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {σ τ C : Type}
variable {w k l m : ℕ}

namespace Codec.Emits

variable {q : σ → C → ℤ}

def evalCost (n k l : ℕ) := k * ((k+k+2) * (n*(l+k+2) + k + 3))

def zeroCost (n k : ℕ) := k * ((k+k+2) * (evalCost n k k + 2) + 1)

end Codec.Emits

/-! ### Case splits on tagged codecs -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseBRows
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
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseBOutput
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

theorem jobsFiber_apply {R K : Type*} (tag : R → K) (m : Multiset R) (k : K) :
    Jobs.fiber tag m k = m.filter (tag · = k) := rfl

/-! ### Row statistics -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_BoundaryLine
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
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Boundary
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

variable {I J : X.IdealSheafData}
  {s t : X.Raw}

variable {D : Set X} {E : Set Y}

lemma le_boundaryIdeal_iff : I ≤ boundaryIdeal D ↔ D ⊆ I.support := by
  rw [boundaryIdeal, ← le_support_iff_le_vanishingIdeal]
  exact I.support.isClosed.closure_subset_iff

lemma boundaryIdeal_of_isClosed (hD : IsClosed D) :
    boundaryIdeal D = vanishingIdeal ⟨D, hD⟩ := by
  unfold boundaryIdeal
  congr 1
  ext x
  change x ∈ closure D ↔ x ∈ D
  rw [hD.closure_eq]

lemma coe_support_boundaryIdeal (D : Set X) :
    ((boundaryIdeal D).support : Set X) = closure D :=
  rfl

lemma mem_support_boundaryIdeal (hD : IsClosed D) {x : X} :
    x ∈ (boundaryIdeal D).support ↔ x ∈ D := by
  change x ∈ ((boundaryIdeal D).support : Set X) ↔ _
  rw [coe_support_boundaryIdeal, hD.closure_eq]

lemma boundaryIdeal_empty : boundaryIdeal (X := X) ∅ = ⊤ := by
  rw [boundaryIdeal_of_isClosed isClosed_empty]
  exact vanishingIdeal_bot

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_LineBundle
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

lemma change_basis {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]
    (e f : A ≃ₗ[R] R) :
    ∃ u : R, IsUnit u ∧ ∀ a, f a = u * e a := by
  let g := e.symm.trans f
  have h (r : R) : g r = g 1 * r :=
    (by simpa using g.map_smul r 1 : g r = r * g 1).trans (mul_comm ..)
  refine ⟨g 1, isUnit_iff_exists_inv.mpr ⟨g.symm 1, ?_⟩, fun a => ?_⟩
  · rw [← h, g.apply_symm_apply]
  · rw [← h]
    simp [g]

/-! ### Line of a divisor -/

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_RationalFunctions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bigness and rational functions

We include the bridge to full Iitaka dimension:
`big_iff`: some positive power has a nonzero section, and
the function field is algebraic over the ratio field of sections
(ratios taken among sections of the same power).

Key to the algebraic ⇒ big direction: each non-generic point has
a nonzero section of some power vanishing there. Else the ratio field
would be contained in the local ring and then the latter would be
a field. Now use constructible-compactness to cover the complement
of a nonempty affine by finitely many such vanishing loci.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}}
  [IsIntegral X]

lemma field_of_ratios {R F : Type} [CommRing R] [Field F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F))
    (E : Subfield F) (h : Algebra.IsAlgebraic E F)
    (hsub : ∀ x ∈ E, ∃ r, algebraMap R F r = x) : IsField R := by
  let e : R ≃+* (algebraMap R F).range :=
    RingEquiv.ofBijective (algebraMap R F).rangeRestrict
      ⟨fun _ _ hr => hinj (congrArg Subtype.val hr), RingHom.rangeRestrict_surjective _⟩
  let i : E →+* (algebraMap R F).range :=
    (algebraMap E F).codRestrict _ (fun x => hsub x x.property)
  let := (e.symm.toRingHom.comp i).toAlgebra
  have : IsScalarTower E R F :=
    .of_algebraMap_eq fun x =>
      congrArg Subtype.val (e.apply_symm_apply (i x)).symm
  have : Algebra.IsIntegral R F := Algebra.IsIntegral.tower_top E
  exact isField_of_isIntegral_of_isField hinj (Field.toIsField F)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_ValuativeCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The valuative criterion for integrality
-/

namespace OAI.NumberTheory.Vojta

lemma isIntegral_of_mem_valuationSubrings (R : Type*) [CommRing R]
    {F : Type*} [Field F] [Algebra R F] (x : F)
    (h : ∀ V : ValuationSubring F, (∀ r, algebraMap R F r ∈ V) → x ∈ V) :
    IsIntegral R x := by
  let S := integralClosure R F
  have : IsIntegrallyClosedIn S.toSubring F := inferInstanceAs (IsIntegrallyClosedIn S F)
  change x ∈ S.toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := S.toSubring), Subring.mem_iInf]
  rintro ⟨V, hV⟩
  exact h V fun r => hV (S.algebraMap_mem r)

end OAI.NumberTheory.Vojta
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Scheme_IntegralSaturation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Volume

variable {K F : Type} [Field K] [Field F] [Algebra K F]

open scoped Pointwise
open Module

open Polynomial

lemma cone_mem (s : Set F) (n : ℕ) (x : F)
    (h : ∀ V : ValuationSubring F, (∀ a, algebraMap K F a ∈ V) →
      ∃ y ∈ s, ∃ z ∈ V, x = y^n*z) :
    C x * X^n ∈ integralClosure (Algebra.adjoin K ((fun y => C y * X) '' s)) F[X] := by
  let R := Algebra.adjoin K ((fun y => C y * X) '' s)
  let E := FractionRing F[X]
  let i := algebraMap F[X] E
  change IsIntegral R _
  rw [← isIntegral_algebraMap_iff (B := E) (IsFractionRing.injective F[X] E)]
  apply isIntegral_of_mem_valuationSubrings
  intro V hV
  have mem (p : F[X]) (hp : p ∈ R) : i p ∈ V := hV ⟨p, hp⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := h (V.comap (i.comp C)) fun a => mem _ (R.algebraMap_mem a)
  rw [map_mul C, map_pow, mul_right_comm _ (C z), ← mul_pow, map_mul, map_pow]
  exact mul_mem (pow_mem (mem _ (Algebra.subset_adjoin ⟨_, hy, rfl⟩)) _) hz

lemma coeff_mem {s : Set F} {W : Submodule K F} (hs : s ⊆ W)
    (p : F[X]) (hp : p ∈ Algebra.adjoin K ((fun y => C y * X) '' s)) :
    ∀ n : ℕ, p.coeff n ∈ W^n := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨y, hy, rfl⟩ := hp
    intro n
    rw [coeff_C_mul, coeff_X]
    split
    · subst n; simpa using hs hy
    · rw [mul_zero]
      exact zero_mem _
  | algebraMap a =>
    intro n
    rw [show algebraMap K F[X] a = C (algebraMap K F a) from rfl, coeff_C]
    split
    · subst n
      rw [pow_zero]
      exact ⟨a, by simp [Algebra.smul_def]⟩
    · exact zero_mem _
  | add _ _ _ _ h g => intro n; rw [coeff_add]; exact add_mem (h n) (g n)
  | mul _ _ _ _ h g =>
    intro n
    rw [coeff_mul]
    refine sum_mem fun i hi => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hi, pow_add]
    exact Submodule.mul_mem_mul (h _) (g _)

end OAI.NumberTheory.Vojta.Geometry.Volume
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_Volume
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
variable (π : X ⟶ Sp K)

/-- Dimension as a natural number (finite on varieties). -/
@[expose] def dim (X : Scheme.{0}) : ℕ :=
  ((topologicalKrullDim X).unbotD 0).toNat

variable [IsProper π]

variable [CharZero K]

lemma mon_ind {R F ι : Type} [Field R] [Field F] [Algebra R F] [Fintype ι]
    {x : ι → F} (h : AlgebraicIndependent R x) :
    LinearIndependent R (fun a : ι → ℕ => ∏ i, x i ^ a i) := by
  have := ((MvPolynomial.basisMonomials ι R).linearIndependent.map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr h)).comp
    Finsupp.equivFunOnFinite.symm Finsupp.equivFunOnFinite.symm.injective
  simpa [Function.comp_def, MvPolynomial.aeval_monomial, Finsupp.prod_fintype] using this

end OAI.NumberTheory.Vojta.Geometry.Volume
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Coordinates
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
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_ParameterProduct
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
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_SimpleCrossings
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

lemma supports_comap {ι : Type} {I : ι → X.IdealSheafData}
    (h : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support) (p : Y ⟶ X) :
    ∀ y, y ∈ p ⁻¹' D ↔ ∃ i, y ∈ ((I i).comap p).support := by
  simpa only [mem_support_comap, Set.mem_preimage] using fun y => h (p y)

open CategoryTheory.Limits

lemma preimage_eq {U : Scheme.{0}} (i : U ⟶ X) (p : Y ⟶ X) (D : Set X) :
    pullback.snd i p ⁻¹' (p ⁻¹' D) = pullback.fst i p ⁻¹' (i ⁻¹' D) := by
  change (pullback.snd i p ≫ p) ⁻¹' D = _
  rw [← pullback.condition]
  rfl

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_AffineChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normal crossings in terms of maps to affine space

* Crossing charts (in terms of coordinates) give SNC.
* SNC gives crossing charts Zariski locally.
* NC iff crossing charts étale locally.
* Product equation for the boundary in crossing charts.

Here we mostly work over any reduced base.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}} {f : X ⟶ S} {D : Set X} {ι : Type}

open Scheme.IdealSheafData AffineSpace

namespace CrossingChart

variable {a : X ⟶ 𝔸(ι; S)} {J : Set ι}

lemma precomp (h : CrossingChart f D a J) (p : Y ⟶ X) [Etale p] :
    CrossingChart (p ≫ f) (p ⁻¹' D) (p ≫ a) J :=
  have := h.etale
  ⟨h.finite, inferInstance, by rw [Category.assoc, h.over], fun y => h.mem_iff (p y)⟩

end CrossingChart

open Filter Topology

lemma ZariskiLocallyCrossing.etale (h : ZariskiLocallyCrossing f D) :
    EtaleLocallyCrossing f D := by
  intro x
  obtain ⟨U, hx, ha⟩ := h x
  exact ⟨_, U.ι, inferInstance, ⟨⟨x, hx⟩, rfl⟩, ha⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_CrossingsDescent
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

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence.Spread

namespace NCDescent

variable {S T : Scheme.{0}}
variable {B Y : Scheme.{0}}

abbrev fpqc : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact

scoped instance instIsStableUnderBaseChangeSchemeFpqc : fpqc.IsStableUnderBaseChange := by
  let : MorphismProperty.IsStableUnderBaseChange (@Surjective ⊓ @Flat : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective) (Q := @Flat)
  exact MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective ⊓ @Flat) (Q := @QuasiCompact)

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

variable {k K : Type} [Field k] [Field K]

variable [Algebra k K] [CharZero k] [Algebra.IsAlgebraic k K]

variable {X XK : Scheme.{0}}

lemma Data.etale_map {b : B ⟶ S} {s : T ⟶ S} {y : Y ⟶ T} {g : Y ⟶ B}
    (d : Data b s y g)
    {q : XK ⟶ X} {x : X ⟶ S} {xK : XK ⟶ T}
    (sq : IsPullback q xK x s) (h : Y ⟶ XK) [Etale h] (hy : h ≫ xK = y)
    (u : d.Z ⟶ X) (hu : d.a ≫ u = h ≫ q) (ux : u ≫ x = d.z ≫ d.i) :
    Etale u := by
  let t := pullback.lift u d.z ux
  let v := pullback.lift q (xK ≫ d.r) (show q ≫ x = _ by rw [sq.w, Category.assoc, d.eq])
  have vsq : IsPullback v xK (pullback.snd x d.i) d.r := by
    refine IsPullback.of_right ?_ (pullback.lift_snd ..) (.of_hasPullback x d.i)
    rw [show v ≫ pullback.fst x d.i = q from pullback.lift_fst .., d.eq]
    exact sq
  have ts : t ≫ pullback.snd _ _ = d.z := pullback.lift_snd ..
  have tf : t ≫ pullback.fst _ _ = u := pullback.lift_fst ..
  have tq : IsPullback d.a h t v := by
    refine IsPullback.of_bot ?_ ?_ vsq
    · rw [hy, ts]; exact d.sq
    · apply pullback.hom_ext
      · have vf : v ≫ pullback.fst _ _ = q := pullback.lift_fst ..
        rw [Category.assoc, tf, hu, Category.assoc, vf]
      · rw [Category.assoc, ts, Category.assoc, vsq.w, ← Category.assoc, hy, d.sq.w]
  have hv : fpqc v := MorphismProperty.of_isPullback vsq.flip d.flat
  have : Etale t := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Etale) tq.flip hv ‹Etale h›
  have := d.etale
  rw [← tf]; infer_instance

end NCDescent

open NCDescent

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_Variety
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

theorem global_iso (π : X ⟶ sp k) (e : M ≅ N) :
    letI := globals π M
    letI := globals π N
    Nonempty (Γ(M, ⊤) ≃ₗ[k] Γ(N, ⊤)) := by
  let := globals π M
  let := globals π N
  let f : Γ(M, ⊤) →ₗ[k] Γ(N, ⊤) := {
    __ := (e.hom.app ⊤).hom
    map_smul' a s := e.hom.app_smul (π.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) s }
  exact ⟨LinearEquiv.ofBijective f (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))⟩

/-! ### Uniqueness of the canonical bundle -/

lemma kahler_unique (h : IsKaehlerDifferentialSheaf π M) (h' : IsKaehlerDifferentialSheaf π N) :
    Nonempty (M ≅ N) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨d', hd'⟩ := h'
  obtain ⟨f, hf⟩ := (hd N).surjective d'
  obtain ⟨g, hg⟩ := (hd' M).surjective d
  dsimp only at hf hg
  refine ⟨⟨f, g, (hd M).injective ?_, (hd' N).injective ?_⟩⟩
  · exact show (d.postcomp f.val).postcomp g.val = d from hf.symm ▸ hg
  · exact show (d'.postcomp g.val).postcomp f.val = d' from hg.symm ▸ hf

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

lemma factor {P Q : X.Modules} {n : ℕ} (i : M ≅ N) {a : Alt M P n} {b : Alt N Q n}
    {f : P ⟶ Q} (hf : Factors a (pre i.hom b) f)
    {g : Q ⟶ P} (hg : Factors b (pre i.inv a) g) :
    Factors a a (f ≫ g) := by
  intro U v
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hf]
  refine (hg U (fun j => i.hom.app U (v j))).trans ?_
  refine congrArg (a.app U) (funext fun j => ?_)
  change (i.hom ≫ i.inv).app U (v j) = _
  rw [Iso.hom_inv_id]; rfl

lemma exterior_unique {P Q : X.Modules} {n : ℕ}
    (h : IsExteriorPower M P n) (h' : IsExteriorPower N Q n) (i : M ≅ N) :
    Nonempty (P ≅ Q) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  obtain ⟨f, hf⟩ := (ha Q (pre i.hom b)).exists
  obtain ⟨g, hg⟩ := (hb P (pre i.inv a)).exists
  exact ⟨⟨f, g,
    (ha P a).unique (factor i hf hg) (fun _ _ => rfl),
    (hb Q b).unique (factor i.symm hg hf) (fun _ _ => rfl)⟩⟩

/-- The common differential sheaf has a unique rank, as seen at any one stalk. -/
lemma canonical_unique [Nonempty X]
    (h : Canonical π M) (h' : Canonical π N) : Nonempty (M ≅ N) := by
  obtain ⟨_, n, A, kA, lA, mA⟩ := h
  obtain ⟨_, d, B, kB, lB, mB⟩ := h'
  obtain ⟨i⟩ := kahler_unique kA kB
  let x : X := Classical.ofNonempty
  obtain ⟨_, hx, _, ha⟩ := lA x
  obtain ⟨a, _⟩ := ha x hx
  obtain ⟨_, hx, _, hb⟩ := lB x
  obtain ⟨b, _⟩ := hb x hx
  have nd : n = d := by
    simpa using Fintype.card_congr ((a.map (stalkEquiv i x)).indexEquiv b)
  subst d
  exact exterior_unique mA mB i

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_FixedRank_Comparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing canonical bundles

On a smooth proper integral variety in characteristic zero, the cotangent
sheaf has rank equal to the Krull dimension. Consequently requiring this
equality gives the same predicate on log canonical bundles, and so the same
choice of bundle, for a normal crossings divisor.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.FixedRank

variable {X : Scheme.{0}} {k : Type} [Field k] {π : X ⟶ sp k} {M : X.Modules}

lemma Canonical.forget_rank (h : Canonical π M) : Vojta.Canonical π M := by
  obtain ⟨l, n, A, _, h⟩ := h
  exact ⟨l, n, A, h⟩

end OAI.NumberTheory.Vojta.FixedRank
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_FixedRank_Fibre
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fibre bases that compute section values by evaluation -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pullback pullbackPushforwardAdjunction)

namespace OAI.NumberTheory.Vojta.FixedRank

open Comparison

variable {X Y : Scheme.{0}} {R : Type} [CommRing R]
variable {M N : X.Modules} {U : X.Opens}

lemma pull_app (f : Y ⟶ X) (φ : M ⟶ N) (s : Γ(M, U)) :
    ((pullback f).map φ).app _ (pull f s) = pull f (φ.app U s) :=
  congrArg (fun g => g.app U s) ((pullbackPushforwardAdjunction f).unit.naturality φ).symm

lemma fibre_smul {x : sp R ⟶ X} (r : R) (v : Fibre M x) :
    r • v = (Scheme.ΓSpecIso (.of R)).inv r • v := by
  change ((Scheme.ΓSpecIso _).inv ≫ (sp R).presheaf.map (𝟙 _)) r • v = _
  erw [(sp R).presheaf.map_id, Category.comp_id]

variable [IsLocalRing R]

open IsLocalRing

lemma fibre_germ_bijective (A : (sp R).Modules) :
    Function.Bijective (A.presheaf.germ ⊤ (closedPoint R) trivial) := by
  constructor
  · intro s t h
    obtain ⟨V, hv, i, j, eq⟩ := A.presheaf.germ_eq _ _ _ _ _ h
    obtain rfl := (closedPoint_mem_iff _).mp hv
    change A.presheaf.map (𝟙 _) s = A.presheaf.map (𝟙 _) t at eq
    erw [A.presheaf.map_id] at eq
    exact eq
  · intro a
    obtain ⟨V, hv, h⟩ := A.presheaf.exists_germ_eq a
    obtain rfl := (closedPoint_mem_iff _).mp hv
    exact h

end OAI.NumberTheory.Vojta.FixedRank
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LogDifferential_Basic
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

@[simp] lemma dlog_zero : dlog k (0 : K) = 0 := by simp [dlog]
@[simp] lemma dlog_one : dlog k (1 : K) = 0 := by simp [dlog]

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_FunctionField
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

open KaehlerDifferential

lemma rat_dlog_change {k L : Type} [Field k] [NumberField k]
    [Field L] [CharZero L] [Algebra k L]
    {n : ℕ} (b : Module.Basis (Fin n) L Ω[L⁄k]) :
    ∃ b' : Module.Basis (Fin n) L Ω[L⁄ℚ], ∀ f : Fin n → L,
      b'.det (fun i => dlog ℚ (f i)) = b.det (fun i => dlog k (f i)) := by
  have := Algebra.FormallyUnramified.of_isSeparable ℚ k
  have hin : Function.Injective (map ℚ k L L) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (exact_mapBaseChange_map ℚ k L x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  let e := LinearEquiv.ofBijective (map ℚ k L L) ⟨hin, map_surjective _ _ _⟩
  refine ⟨b.map e.symm, fun f => ?_⟩
  rw [Module.Basis.det_map, LinearEquiv.symm_symm]
  congr 1
  funext i
  change map ℚ k L L ((f i)⁻¹ • D ℚ L (f i)) = (f i)⁻¹ • D k L (f i)
  rw [map_smul, map_D]
  rfl

open TopologicalSpace

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Birational_Morphism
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
-- module Solutions.OAIQ844VE.Vojta_Geometry_Birational_IsomorphismLocus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y Z W : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Birat.isDominant (h : Birat f) : IsDominant f := by
  obtain ⟨_, i, _, _, _, _⟩ := h
  exact .of_comp i f

section

variable {p : W ⟶ X} {q : W ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}

lemma range_fst_of_isPullback (h : IsPullback p q a b) :
    Set.range p = a ⁻¹' Set.range b := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback h.flip Set.univ

lemma isDominant_fst_of_isPullback_open (h : IsPullback p q a b)
    (ha : IsOpenMap a) [IsDominant b] : IsDominant p := by
  constructor
  rw [DenseRange, range_fst_of_isPullback h]
  exact b.denseRange.preimage ha

end

lemma Birat.comp (hf : Birat f) (hg : Birat g) : Birat (f ≫ g) := by
  obtain ⟨U, i, _, _, _, _⟩ := hf
  obtain ⟨V, j, _, _, _, _⟩ := hg
  have hpb := IsPullback.of_hasPullback (i ≫ f) j
  have := isDominant_fst_of_isPullback_open hpb (i ≫ f).isOpenMap
  have := isDominant_fst_of_isPullback_open hpb.flip j.isOpenMap
  refine ⟨_, pullback.fst (i ≫ f) j ≫ i, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, ← Category.assoc i, pullback.condition_assoc]
  exact ⟨inferInstance, inferInstance⟩

lemma mem_isoLocus {y : Y} : y ∈ isoLocus f ↔ ∃ U : Y.Opens, IsIso (f ∣_ U) ∧ y ∈ U := by
  simp [isoLocus]

lemma isIso_refine {W₁ W₂ : Scheme.{u}} {a : W₁ ⟶ Y} {b : W₂ ⟶ Y}
    {p : Z ⟶ W₁} {q : Z ⟶ X} (h : IsPullback q p f a)
    {p' : W ⟶ W₂} {q' : W ⟶ X} (h' : IsPullback q' p' f b)
    (hp : IsIso p') [IsOpenImmersion b] (hle : Set.range a ⊆ Set.range b) :
    IsIso p := by
  let t := IsOpenImmersion.lift b a hle
  have e : t ≫ b = a := IsOpenImmersion.lift_fac ..
  obtain ⟨s, hq, hp'⟩ := h'.exists_lift q (p ≫ t) (by rw [Category.assoc, e, h.w])
  have hpb : IsPullback s p p' t := .of_right (by rwa [hq, e]) hp' h'
  exact MorphismProperty.of_isPullback (P := .isomorphisms _) hpb hp

lemma isIso_of_range_subset_isoLocus {p : W ⟶ X} {f' : W ⟶ Z} {q : Z ⟶ Y}
    (h : IsPullback p f' f q) (hle : Set.range q ⊆ isoLocus f) : IsIso f' := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro z
  obtain ⟨U, e, hz⟩ := mem_isoLocus.mp (hle (Set.mem_range_self z))
  refine ⟨q ⁻¹ᵁ U, hz, isIso_refine ((isPullback_morphismRestrict ..).flip.paste_horiz h)
    (isPullback_morphismRestrict ..).flip e ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨_, x.2⟩, rfl⟩

lemma isIso_iff_range_subset_isoLocus {p : W ⟶ X} {f' : W ⟶ Z} {q : Z ⟶ Y}
    (h : IsPullback p f' f q) [IsOpenImmersion q] :
    IsIso f' ↔ Set.range q ⊆ isoLocus f := by
  refine ⟨fun hi _ hy ↦ mem_isoLocus.mpr ⟨q.opensRange,
      isIso_refine (isPullback_morphismRestrict ..).flip h hi ?_, hy⟩,
    isIso_of_range_subset_isoLocus h⟩
  rintro _ ⟨x, rfl⟩
  exact x.2

lemma isIso_restrict_iff {U : Y.Opens} :
    IsIso (f ∣_ U) ↔ U ≤ isoLocus f := by
  simpa using isIso_iff_range_subset_isoLocus (isPullback_morphismRestrict f U).flip

instance instIsIsoSchemeMorphismRestrictIsoLocus (f : X ⟶ Y) : IsIso (f ∣_ isoLocus f) :=
  isIso_restrict_iff.mpr le_rfl

lemma exists_isPullback_lift_of_range_subset_isoLocus
    (q : Z ⟶ Y) (hle : Set.range q ⊆ isoLocus f) :
    ∃ i : Z ⟶ X, IsPullback i (𝟙 Z) f q := by
  have := isIso_of_range_subset_isoLocus (.of_hasPullback f q) hle
  refine ⟨inv (pullback.snd f q) ≫ pullback.fst f q,
    .of_iso_pullback ⟨?_⟩ (asIso (pullback.snd f q)).symm rfl ?_⟩
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
  · simp

lemma existsUnique_lift_of_range_subset_isoLocus
    (q : Z ⟶ Y) (hle : Set.range q ⊆ isoLocus f) :
    ∃! i : Z ⟶ X, i ≫ f = q := by
  obtain ⟨i, h⟩ := exists_isPullback_lift_of_range_subset_isoLocus q hle
  refine ⟨i, h.w.trans (Category.id_comp _), fun j hj ↦ ?_⟩
  obtain ⟨a, e, e'⟩ := h.exists_lift j (𝟙 Z) (hj.trans (Category.id_comp _).symm)
  rw [Category.comp_id] at e'
  rw [← e, e', Category.id_comp]

section

variable [IsSeparated f] [AlgebraicGeometry.IsReduced X]

lemma isPullback_of_dominant_section {i : Z ⟶ X} {j : Z ⟶ Y}
    [IsDominant i] [IsOpenImmersion j] (h : i ≫ f = j) :
    IsPullback i (𝟙 Z) f j := by
  have h' : i ≫ f = 𝟙 Z ≫ j := h.trans (Category.id_comp _).symm
  obtain ⟨s, h₁, h₂⟩ := (IsPullback.of_hasPullback f j).exists_lift _ _ h'
  have : IsClosedImmersion (s ≫ pullback.snd f j) := by rw [h₂]; infer_instance
  have := IsClosedImmersion.of_comp s (pullback.snd f j)
  have : IsDominant (s ≫ pullback.fst f j) := by rw [h₁]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion s (pullback.fst f j)
  have := isReduced_of_isOpenImmersion (pullback.fst f j)
  have := IsSchemeTheoreticallyDominant.of_isDominant s
  have : IsIso s := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr s.ker_eq_bot
  exact .of_iso_pullback ⟨h'⟩ (asIso s) h₁ h₂

lemma range_subset_isoLocus_of_dominant_section {i : Z ⟶ X} {j : Z ⟶ Y}
    [IsDominant i] [IsOpenImmersion j] (h : i ≫ f = j) :
    Set.range j ⊆ isoLocus f :=
  (isIso_iff_range_subset_isoLocus (isPullback_of_dominant_section h)).mp inferInstance

lemma Birat.dense_preimage_isoLocus (h : Birat f) :
    Dense (f ⁻¹ᵁ isoLocus f : Set X) := by
  obtain ⟨_, i, _, _, _, _⟩ := h
  refine i.denseRange.mono ?_
  rintro _ ⟨x, rfl⟩
  exact range_subset_isoLocus_of_dominant_section (i := i) rfl (Set.mem_range_self x)

end

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Scheme_Image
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
-- module Solutions.OAIQ844VE.Vojta_Geometry_Birational_Existence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of projective resolutions, with boundary

`exists_resolves` is used throughout (including A to handle nonprojective
proper varieties). Use the Chow lemma projective modification from
`Transcendence.Deep.PBC`, followed by two applications of
`Transcendence.Geo` resolution in characteristic zero: first to obtain
a smooth projective model, then again to resolve the inverse image of D
(using its open complement as input). Doing this in two steps gives SNC even for boundaries of
arbitrary codimension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {k : Type} [Field k]

lemma integral_of_denseOpen [IsIntegral X] (U : X.Opens) (h : Dense (U : Set X)) :
    IsIntegral (U : Scheme) := by
  have : Nonempty (U : Scheme) := h.nonempty.to_subtype
  exact isIntegral_of_isOpenImmersion U.ι

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_KrullDimension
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
-- module Solutions.OAIQ844VE.Vojta_Noetherian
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


