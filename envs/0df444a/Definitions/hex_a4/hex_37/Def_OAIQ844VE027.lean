-- Prove2me | Definitions.hex_a4.hex_37.Def_OAIQ844VE027
-- name    : OAIQ844VE027
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:50:52.492601+00:00
-- url     : https://prove2.me/theorems/a43714a0-8997-5c13-8f13-63e5c925399c
-- title:
--   Definitions bundle OAIQ844VE027 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 852 declarations of OpenAI's Lean: 211 definitions, 27 inductive types or structures, 19 instances and 595 theorems. The definitions and types are `OAI.NumberTheory.ABC.Polar.PolarStatement`, `OAI.NumberTheory.ABC.Polar.additive`, `OAI.NumberTheory.ABC.Polar.pull`, `OAI.NumberTheory.ABC.Split.DisplacementAgreement`, `OAI.NumberTheory.ABC.Split.DisplacementEncoded`, `OAI.NumberTheory.ABC.Split.JointLow`, `OAI.NumberTheory.ABC.Split.Mixed`, `OAI.NumberTheory.ABC.Split.Rect`, `OAI.NumberTheory.ABC.Split.WittDeg`, `OAI.NumberTheory.ABC.Split.basePow`, `OAI.NumberTheory.ABC.Split.center`, `OAI.NumberTheory.ABC.Split.disp`, `OAI.NumberTheory.ABC.Split.displacement`, `OAI.NumberTheory.ABC.Split.ordinary`, `OAI.NumberTheory.ABC.Split.rectCon`, `OAI.NumberTheory.ABC.Transport.Box`, `OAI.NumberTheory.ABC.Transport.Box.equivCoord`, `OAI.NumberTheory.ABC.Transport.Hermite.Line.delta`, `OAI.NumberTheory.ABC.Transport.Routing.Shuttle`, `OAI.NumberTheory.ABC.Transport.boxWidth`, `OAI.NumberTheory.ABC.Witt.WEnergy`, `OAI.NumberTheory.ABC.Witt.coadd`, `OAI.NumberTheory.ABC.Witt.energy`, `OAI.NumberTheory.ABC.Witt.invDeriv`, `OAI.NumberTheory.ABC.Witt.invSupport`, `OAI.NumberTheory.ABC.Witt.scaledWt`, `OAI.NumberTheory.ABC.Zero.D`, `OAI.NumberTheory.ABC.Zero.pulse`, `OAI.NumberTheory.EffectiveVojta.Algorithm.Query`, `OAI.NumberTheory.EffectiveVojta.Algorithm.Step`, `OAI.NumberTheory.EffectiveVojta.Algorithm.issue`, `OAI.NumberTheory.EffectiveVojta.ContactCode.Omits`, `OAI.NumberTheory.EffectiveVojta.ModelContact.Presented`, `OAI.NumberTheory.EffectiveVojta.TestCorrect`, `OAI.NumberTheory.Transcendence.AGL.mapUpper`, `OAI.NumberTheory.Transcendence.AGL.upper`, `OAI.NumberTheory.Transcendence.Deep.MainPD.pd`, `OAI.NumberTheory.Transcendence.Effective.EProg.branch`, `OAI.NumberTheory.Transcendence.Effective.EProg.lam`, `OAI.NumberTheory.Transcendence.Effective.ec78738_21225_1_191` and 198 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_Assembly_Estimates`, `ABC_Polar_DualAction`, `ABC_Polar_DualPrimitives`, `ABC_Polar_DualPull`, `ABC_Polar_DualPush`, `ABC_Polar_DualTransfer`, `ABC_Polar_DualWittAction`, `ABC_Polar_LinearSquare`, `ABC_Polar_RetractionDigit`, `ABC_Polar_RetractionTriangular`, `ABC_Polar_Statement`, `ABC_Rational_ProbesDimensions`, `ABC_Residual_HassePower`, `ABC_ScaleBounds`, `ABC_ScaleLogs`, `ABC_Split_Core`, `ABC_Split_Displacement`, `ABC_Split_DisplacementEncoding`, `ABC_Split_Factor`, `ABC_Split_Rect`, `ABC_Split_Taylor`, `ABC_Transport_BoxDilation`, `ABC_Transport_BoxMain`, `ABC_Transport_BoxSpec`, `ABC_Transport_EvenFibers`, `ABC_Transport_HermiteLeakage`, `ABC_Transport_HermiteMatrix`, `ABC_Transport_Matrix`, `ABC_Transport_Shuttle`, `ABC_Witt_AxisPowers`, `ABC_Witt_Basic`, `ABC_Witt_Bounds`, `ABC_Witt_Defs`, `ABC_Witt_Determinant`, `ABC_Witt_Energy`, `ABC_Witt_Eval`, `ABC_Witt_Expand`, `ABC_Witt_JetBasic`, `ABC_Witt_JetInverse`, `ABC_Witt_Ops`, `ABC_Witt_Translate`, `ABC_Witt_TranslateBounds`, `ABC_Witt_WeightsBasic`, `ABC_Witt_WeightsCoeffL`, `ABC_Witt_WeightsSubst`, `ABC_Witt_WeightsSupport`, `ABC_Zero_Difference`, `ABC_Zero_Eliminate`, `ABC_Zero_Tangent`, `AdditivePolynomial`, `EffectiveVojta_ContactCode_Exclusions`, `EffectiveVojta_ContactTest`, `EffectiveVojta_ManySortedModel_Arithmetic`, `EffectiveVojta_ManySortedModel_Operations`, `EffectiveVojta_PolynomialEncoding`, `EffectiveVojta_ProofSearchAlgorithms`, `EffectiveVojta_ReductionModel`, `EffectiveVojta_UniqueLift`, `Transcendence_AGL_Tile`, `Transcendence_CurvePeriods_Approx_Form`, `Transcendence_Deep_Frob_Free`, `Transcendence_Deep_Frob_Lift`, `Transcendence_Deep_Frob_LiftSquare`, `Transcendence_Deep_Frob_MainPD`, `Transcendence_Deep_Lisse_Near`, `Transcendence_Eff_Basic`, `Transcendence_Eff_DataOps`, `Transcendence_Eff_Program`, `Transcendence_Eff_Steps`, `Transcendence_Geo_Limit_Base`, `Transcendence_Geo_Limit_BasicFacts`, `Transcendence_Geo_Limit_Defs`, `Transcendence_Geo_Limit_Examples`, `Transcendence_Geo_Limit_Formal`, `Transcendence_Geo_Limit_Rings`, `Transcendence_Geo_Log_Assoc`, `Transcendence_Geo_Log_Diff`, `Transcendence_Geo_Log_Prelog`, `Transcendence_Geo_ModSh_Map`, `Transcendence_Geo_ModSh_TopMap`, `Transcendence_Geo_Proj_Line`, `Transcendence_Geo_Proj_LineScheme`, `Transcendence_Geo_QC_Finite`, `Transcendence_Geo_Resolution_Border`, `Transcendence_Geo_Resolution_Derivative`, `Transcendence_Geo_Resolution_Disjoint`, `Transcendence_Geo_Resolution_Filtration`, `Transcendence_Geo_Resolution_Geom`, `Transcendence_Geo_Resolution_Lift`, `Transcendence_Geo_Resolution_Modulo`, `Transcendence_Geo_Resolution_Move`, `Transcendence_Geo_Resolution_Order`, `Transcendence_Geo_Resolution_Place`, `Transcendence_Geo_Resolution_Problem`, `Transcendence_Geo_Resolution_Spec`, `Transcendence_Geo_Scheme_Normalize`, `Transcendence_Geo_Smooth_Difference`, `Transcendence_Geo_TopSite_Local`, `Transcendence_Geo_TopSite_Reg`, `Transcendence_MatrixApprox_Basic`, `Transcendence_Shared_MvPolynomial_Norm`, `Transcendence_Shared_PolyAction_Coords`, `Vojta_Comparison_LineBundle`, `Vojta_Geometry_LineBundle_Big`, `Vojta_Geometry_LineBundle_Positivity`, `Vojta_Geometry_Logarithmic_Boundary`, `Vojta_Geometry_Logarithmic_BoundaryLine`, `Vojta_Geometry_Logarithmic_NormalCrossings`, `Vojta_Geometry_Logarithmic_ParameterProduct`, `Vojta_Geometry_Logarithmic_Reduced`, `Vojta_Geometry_Logarithmic_RegularParameters`, `Vojta_Geometry_Logarithmic_SimpleCrossings`, `Vojta_Geometry_Scheme_IntegralSaturation`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE000`, `OAIQ844VE001`, `OAIQ844VE002`, `OAIQ844VE003`, `OAIQ844VE004` and `OAIQ844VE006` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE053`, `OAIQ844VE054`, `OAIQ844VE055`, `OAIQ844VE056`, `OAIQ844VE058`, `OAIQ844VE060`, `OAIQ844VE061`, `OAIQ844VE062`, `OAIQ844VE069`, `OAIQ844VE070` and `OAIQ844VE072`; the proofs of `OAI.NumberTheory.Transcendence.Effective.Tactic.unpackEnsure_s844`, `OAI.NumberTheory.Transcendence.Effective.Tactic.unpackSome_s844`, `OAI.NumberTheory.Transcendence.Effective.can_fst_s844`, `OAI.NumberTheory.Transcendence.Effective.can_nat_find_partial_s844` and `OAI.NumberTheory.Transcendence.Effective.can_snd_s844`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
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
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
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
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Interval.Finset.Fin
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
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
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
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.IsLocalHomeomorph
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
import Definitions.hex_76.hex_27.Def_OAIQ844VE000
import Definitions.hex_08.hex_53.Def_OAIQ844VE001
import Definitions.hex_e5.hex_7b.Def_OAIQ844VE002
import Definitions.hex_7f.hex_3a.Def_OAIQ844VE003
import Definitions.hex_72.hex_2d.Def_OAIQ844VE004
import Definitions.hex_3e.hex_a4.Def_OAIQ844VE006

section
-- module Solutions.OAIQ844VE.ABC_ScaleBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic bounds for scale parameters
-/

section
namespace OAI.NumberTheory.ABC.Scale

variable (σ : Scale)

theorem zeta_pos : 0 < σ.zeta := one_div_pos.mpr σ.S_pos
theorem zeta_lt_one : σ.zeta < 1 := (div_lt_one σ.S_pos).mpr σ.S_gt_one
theorem zeta_le_one : σ.zeta ≤ 1 := σ.zeta_lt_one.le

theorem N_pos : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)

instance instNeZeroNatN : NeZero σ.n := ⟨σ.n_pos.ne'⟩
instance instNeZeroNatMstar : NeZero σ.mstar := ⟨σ.mstar_pos.ne'⟩
instance instNeZeroNatN_1 : NeZero σ.N := ⟨σ.N_pos.ne'⟩

theorem lam_pos : 0 < σ.lam := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem kappa_pos : 0 < σ.kappa := pow_pos σ.S_pos _

theorem N_gt_one : 1 < σ.N := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos

theorem mstar_gt_one : 1 < σ.mstar := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos

end OAI.NumberTheory.ABC.Scale
end
end

section
-- module Solutions.OAIQ844VE.ABC_Assembly_Estimates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC

open Real

variable {σ : Scale}

namespace Scale

/-- Aperture at most one quarter. -/
theorem a_le (σ : Scale) : σ.a ≤ 1 / 4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (le_trans (by norm_num) σ.hS).trans
    (le_self_pow₀ σ.S_gt_one.le (by decide))

end Scale

end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_WeightsSupport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

open MvPolynomial
variable {σ R S K ι : Type*}

variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q : (σ →₀ ℕ) → Prop} {f g : MvPolynomial σ R}

theorem onSupp_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) :
    OnSupp P (keep P f) :=
  fun _ h => (mem_support_keep.mp h).2

theorem OnSupp.map (hf : OnSupp P f) (φ : R →+* S) : OnSupp P (map φ f) :=
  fun _ h => hf _ (support_map_subset _ _ h)

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_WeightsBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w v : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}

/-! ## Deg -/

theorem Deg.smul {M : Type*} [SMulZeroClass M R] (hf : Deg w d f) (c : M) :
    Deg w d (c • f) := OnSupp.smul hf c

theorem Deg.map (hf : Deg w d f) (φ : R →+* S) : Deg w d (map φ f) := OnSupp.map hf φ

theorem Deg.add_weight (hf : Deg w d f) (hg : Deg v e f) : Deg (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)

theorem Deg.mono_weight (hf : Deg w d f) (h : ∀ i, v i ≤ w i) : Deg v d f :=
  fun m hm => (weight_mono h m).trans (hf m hm)

/-! ## Low -/

theorem Low.sub {f g : MvPolynomial σ K} (hf : Low w d f) (hg : Low w d g) :
    Low w d (f - g) := OnSupp.sub hf hg

theorem Low.coeff_eq_zero (hf : Low w d f) (h : Finsupp.weight w m < d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)

/-! ## High -/

theorem High.add (hf : High w d f) (hg : High w d g) : High w d (f + g) :=
  OnSupp.add hf hg

theorem High.mono (hf : High w d f) (h : e ≤ d) : High w e f :=
  fun m hm => h.trans_lt (hf m hm)

/-! ## Homog -/

theorem Homog.mul (hf : Homog w d f) (hg : Homog w e g) : Homog w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact congrArg₂ (· + ·) hm hn

/-! ## Comparisons -/

theorem Homog.low (hf : Homog w d f) : Low w d f :=
  fun m hm => (hf m hm).ge

theorem Homog.of (hg : Deg w d f) (hl : Low w d f) : Homog w d f :=
  fun m hm => le_antisymm (hg m hm) (hl m hm)

theorem High.low (hf : High w d f) : Low w d f :=
  fun m hm => (hf m hm).le

theorem Low.mul_high (hf : Low w d f) (hg : High w e g) : High w (d + e) (f * g) := by
  rw [mul_comm, add_comm]
  exact hg.mul_low hf

theorem High.pow (hf : High w d f) {n : ℕ} (hn : 0 < n) : High w (n * d) (f ^ n) := by
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact (hf.low.pow n).mul_high hf

/-! ## Ordinary total degrees -/

theorem deg_one_nat_iff (n : ℕ) : Deg 1 n f ↔ f.totalDegree ≤ n := by
  simp only [Deg, OnSupp, weight_one, Nat.cast_le, totalDegree, Finset.sup_le_iff]
  rfl

theorem Deg.total (f : MvPolynomial σ R) : Deg 1 f.totalDegree f :=
  (deg_one_nat_iff _).mpr le_rfl

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_DualAction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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

variable {σ K : Type*} [Field K]

/-! ## Intertwining -/

/-! ## Further graded pairing lemmas -/

/-- If the functional vanishes above the range, the pairing equation solved by
`PerfectOn.response` holds on the entire space. -/
lemma GradedPair.apply_response_all {w : σ → ℝ} {d : ℝ}
    {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    (h : GradedPair b w)
    (hp : PerfectOn b (through K w d)) (l : Module.Dual K (MvPolynomial σ K))
    (hvanish : ∀ m, d < Finsupp.weight w m → l (monomial m 1) = 0)
    (y : MvPolynomial σ K) : b y (hp.response l) = l y := by
  by_contra hc
  obtain ⟨m, _, hm⟩ := detect_monomial (b.flip (hp.response l) - l) (x := y) (sub_ne_zero.mpr hc)
  have hm' : b (monomial m 1) (hp.response l) ≠ l (monomial m 1) := sub_ne_zero.mp hm
  rcases le_or_gt (Finsupp.weight w m) d with e | e
  · exact hm' (hp.apply_response _ (Deg.monomial e))
  rw [hvanish m e] at hm'
  obtain ⟨n, hn, h'⟩ := detect_monomial _ hm'
  rw [h h'] at e
  exact e.not_ge (hp.mem_response l hn)

lemma PerfectOn.ext_monomial {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d : ℝ} (hp : PerfectOn b (through K w d))
    {g f : MvPolynomial σ K} (hg : Deg w d g) (hf : Deg w d f)
    (h : ∀ m, Finsupp.weight w m ≤ d → b (monomial m 1) g = b (monomial m 1) f) :
    g = f := by
  refine hp.ext_right hg hf fun y hy => ?_
  by_contra hc
  obtain ⟨m, hm, e⟩ := detect_monomial (b.flip g - b.flip f) (x := y) (sub_ne_zero.mpr hc)
  exact sub_ne_zero.mp e (h m (hy hm))

lemma GradedPair.zero_of_deg_lt {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d e : ℝ} (hb : GradedPair b w)
    {u f : MvPolynomial σ K} (hu : Homog w e u) (hf : Deg w d f) (h : d < e) : b u f = 0 := by
  by_contra hc
  obtain ⟨m, hm, n, hn, e'⟩ := hb.detect_overlap hc
  exact h.not_ge (((hu m hm).symm.trans e').le.trans (hf n hn))

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ844VE.AdditivePolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

variable [Fact p.Prime]

variable [CharP R p] [IsDomain R] [Infinite R]

theorem IsAdditivePolynomial.of_eval_add
    (h : ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y) :
    IsAdditivePolynomial p f := by
  have ht (x : R) : taylor x f = f + C (f.eval x) := by
    apply Polynomial.funext
    intro y
    rw [taylor_apply, eval_comp, Polynomial.eval_add, eval_X, eval_C,
      Polynomial.eval_add, eval_C, h]
  -- Positive-order Hasse derivatives are constant.
  have hd (i : ℕ) (hi : i ≠ 0) : hasseDeriv i f = C (f.coeff i) := by
    apply Polynomial.funext
    intro x
    rw [← taylor_coeff, ht, eval_C, coeff_add, coeff_C, ite_eq_right hi, add_zero]
  intro n hn
  have hpos : n ≠ 0 := by
    rintro rfl
    exact hn ((coeff_zero_eq_eval_zero _).trans (by simpa using (h 0 0).symm))
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
    (Nat.pos_of_ne_zero hpos) ?_⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcoeff := hasseDeriv_coeff i f (n - i)
  rw [hd i (by omega), coeff_C, ite_eq_right (by omega),
      Nat.sub_add_cancel (by omega)] at hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp
    ((mul_eq_zero.mp hcoeff.symm).resolve_right hn))

end OAI.RingTheory
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_DualPrimitives
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Additive polynomial test

Over an infinite field of characteristic `p` prime, suppose values of a
polynomial in finitely many variables add whenever the points add on some
specified coordinate subset. Then the polynomial is a linear combination
of `p`-power monomials in those coordinates.

Used for primitives of the Witt coalgebra in the proof of equivariant polarization.
Relies on the univariate additive polynomial theorem from LogResolution.
-/

namespace OAI.NumberTheory.ABC.Polar

open MvPolynomial OAI.RingTheory

variable {K σ : Type*} [Field K] [Infinite K] [Finite σ]

/-- Each monomial in a polynomial satisfying the indicated additivity test
has support a singleton in the base and exponent a power of `p`. -/
lemma single_of_eval_add (p : ℕ) [Fact p.Prime] [CharP K p]
    {base : Set σ} {f : MvPolynomial σ K}
    (h : ∀ x y z : σ → K, (∀ i ∈ base, z i = x i + y i) → eval z f = eval x f + eval y f)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i ∈ base, ∃ e : ℕ, m = Finsupp.single i (p ^ e) := by
  classical
  let := Fintype.ofFinite σ
  let F : (σ → K) →+ K := .mk' (fun x => eval x f) fun x y => h _ _ _ (fun _ _ => rfl)
  let g (i : σ) : Polynomial K := aeval (Pi.single i Polynomial.X) f
  have axis i t : Polynomial.aeval t (g i) = F (Pi.single i t) := by
    unfold g; rw [← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    refine congrArg (fun x => eval x f) (_root_.funext fun j => ?_)
    by_cases hj : j = i <;> simp [hj]
  have add (i) : IsAdditivePolynomial p (g i) := by
    refine .of_eval_add fun x y => ?_
    change Polynomial.aeval (x + y) (g i) = Polynomial.aeval x (g i) + Polynomial.aeval y (g i)
    rw [axis, axis, axis, Pi.single_add, map_add]
  have repr : f = ∑ i ∈ base.toFinset, Polynomial.aeval (X i) (g i) := by
    apply MvPolynomial.funext
    intro x
    simp_rw [map_sum, ← aeval_eq_eval x, ← Polynomial.aeval_algHom_apply, aeval_X, axis]
    rw [← map_sum, ← add_zero (F _), ← map_zero F]
    exact h _ _ _ fun i hi => by simp [Pi.single_apply, hi]
  rw [repr, mem_support_iff, coeff_sum] at hm
  obtain ⟨i, hi, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Polynomial.aeval_eq_sum_range, coeff_sum] at hm
  obtain ⟨n, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_smul, smul_eq_mul, coeff_X_pow] at hm
  obtain ⟨e, rfl⟩ := add i n (left_ne_zero_of_mul hm)
  exact ⟨i, Set.mem_toFinset.mp hi, e, by symm; simpa using right_ne_zero_of_mul hm⟩

end OAI.NumberTheory.ABC.Polar
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_neg_shift _root_.OAI.NumberTheory.ABC.Witt.shift_shift_neg _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic identities of Witt vectors

This file covers the pure-slot formulas and basic ring consequences
in §2 of the paper, for the truncated wrapper `W`. We record:
* Disjoint addition and decomposition as sum of single slots.
* Teichmüller multiplication (arbitrary ring).
* Pure-slot multiplication in characteristic `p`.
* API for the filtration by vanishing initial slots.
* Unit criterion and description of multiplication by `p`.

We use Mathlib's full Witt vectors and in particular the projection
and Verschiebung formulas from
`Mathlib.RingTheory.WittVector.Identities`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt.W

variable {p s : ℕ} {R : Type*} [CommRing R]

variable [Fact p.Prime]

/-! ## Full Witt vector auxiliary formulas -/

/-! ## Disjoint addition -/

/-! ## Pure-slot formulas -/

/-! ## Vanishing initial slots -/

variable {m n : ℕ} {x y : W p s R}

omit [Fact p.Prime] in
theorem starts_zero : Starts 0 x := fun _ hj => absurd hj (Nat.not_lt_zero _)

namespace Starts

omit [Fact p.Prime] in
theorem mono (hx : Starts n x) (h : m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)

theorem eq_zero (hx : Starts n x) (h : s ≤ n) : x = 0 := by
  ext j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)

theorem mul_right (hx : Starts n x) (y : W p s R) : Starts n (x * y) :=
  mem_ideal.mp (Ideal.mul_mem_right y _ (mem_ideal.mpr hx))

theorem pow [CharP R p] (hx : Starts m x) (k : ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

open WittVector in
theorem slot_add (i : Fin s) (hx : Starts i.val x) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z : WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add, slot_ofFull, slot_ofFull, slot_ofFull, h, h, h,
    add_coeff_zero]

end Starts

/-- If one summand vanishes in earlier slots, addition is ordinary on
the given slot. -/
theorem slot_add_of_starts (x : W p s R) (i : Fin s) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  let a : W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b : W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb : Starts i.val b := by intro j hj; simp [b,hj]
  have he {c : W p s R} (hc : Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h : j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx : a + b = x := by
    ext j
    rw [he hb]
    by_cases h : j.val < i.val <;> simp [a,b,h]
  rw [← hx, add_assoc, he (hb.add hy), he hb, hb.slot_add i hy, add_assoc]

section
variable [CharP R p]

theorem pow_s_eq_zero [NeZero s] (h : base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)

theorem isUnit_iff [NeZero s] (x : W p s R) : IsUnit x ↔ IsUnit (base x) := by
  refine ⟨IsUnit.map base, fun h => ?_⟩
  have ht : IsUnit (teich (p := p) (s := s) (base x)) := h.map teich
  have hn : IsNilpotent (x - teich (base x)) :=
    ⟨s, pow_s_eq_zero (by simp)⟩
  simpa [add_comm] using hn.isUnit_add_left_of_commute ht (Commute.all ..)

/-- Multiplication by `p` shifts and raises slots to the `p`-th power. -/
theorem slot_p_mul (x : W p s R) (i : Fin s) :
    ((p : W p s R) * x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1, by omega⟩)^p else 0 := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  rw [mul_comm, ← map_natCast ofFull, ← map_mul]
  simp only [slot_ofFull]
  cases i with
  | mk i hi =>
    cases i with
    | zero =>
      rw [WittVector.mul_charP_coeff_zero]
      simp
    | succ i =>
      rw [ite_eq_left (Nat.zero_lt_succ _)]
      exact WittVector.mul_charP_coeff_succ x i

theorem p_dvd_iff [NeZero s] [PerfectRing R p] (x : W p s R) :
    (p : W p s R) ∣ x ↔ base x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply, slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h : i.val + 1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  ext ⟨i,hi⟩
  rw [slot_p_mul]
  cases i with
  | zero => rw [ite_eq_right (lt_irrefl _)]; exact hx
  | succ i =>
    rw [ite_eq_left (Nat.zero_lt_succ _)]
    simp [hi]

end

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witt variables, Witt jets

Scalar polynomials `WP σ s R` on `σ` many Witt variables of length `s`
are ordinary multivariate polynomials on the slots, indexed by
`σ × Fin s`. We evaluate with `waeval` at a tuple of Witt vectors,
and put the variables themselves together as `wx` to construct Witt
vectors of polynomials.

`Jet` encodes congruence of two such polynomials through a weight.
`invDeriv` is the corresponding invariant derivative. `wt`, `scaledWt`
and `energy` are weights on the slots. Sum with multiplicity on monomials
using `Finsupp.weight`, and express degree bounds with `Deg`, etc.

See §2, in particular "Witt polynomials and jets" and "Substitution
and translation".
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R A : Type*} [CommRing R] [CommRing A]

/-- Slot weight scaled by a factor depending on the variable. -/
def scaledWt (p : ℕ) (v : σ → ℝ) (i : σ × Fin s) : ℝ :=
  v i.1 * wt p i

/-- Slot energy. -/
def energy (p : ℕ) (i : σ × Fin s) : ℝ :=
  (i.2.val : ℝ) * wt p i

/-- Each slot `j` has weight ≤ `jp^j`. This is the energy bound
if the variables are slots with `w = energy p`. -/
def WEnergy (w : τ → ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (j.val * (p:ℝ)^j.val) (x.slot j)

variable [Fact p.Prime]

variable (p) in
/-- Formal translation with increment variables on the left. -/
def coadd : WP σ s R →ₐ[R] MvPolynomial ((σ × Fin s) ⊕ (σ × Fin s)) R :=
  waeval fun i => W.map (rename Sum.inr) (wx (p := p) i) + W.map (rename Sum.inl) (wx i)

variable (p) in
/-- Invariant derivative. -/
def invDeriv (m : σ × Fin s →₀ ℕ) : WP σ s R →ₗ[R] WP σ s R :=
  (coeffL m).comp (coadd p).toLinearMap

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Eval
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.W.base_teich _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Evaluation and composition on Witt variables

The basic method of proving polynomial identities is mapping to
another coefficient ring, in particular a polynomial ring. For example,
to simplify `g (waeval (...) f)`:
* apply `algHom_waeval` (or `ringHom_waeval`),
* push the resulting `W.map g` through Witt operations with `map_mul`
  etc.,
* simplify on `wx` and on `W.map C`.

We use `[simp]` for elementary formulas such as `map_waeval_wx`,
but not for composition formulas like `algHom_waeval`.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R A B : Type*}
variable [CommRing R] [CommRing A] [CommRing B]

/-! ## Basic evaluation -/

section
variable [Algebra R A]

theorem waeval_monomial (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (a : R) :
    waeval x (monomial m a) =
      algebraMap R A a * m.prod fun i k => (x i.1).slot i.2 ^ k :=
  aeval_monomial ..

end

variable [Fact p.Prime]

/-! ## Mapping Witt vectors -/

/-! ## Composing with evaluation -/

theorem ringHom_waeval [Algebra R A] {S : Type*} [CommRing S] [Algebra S B]
    (g : A →+* B) (g₀ : R →+* S)
    (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (g₀ r))
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g₀ f) := by
  simp only [waeval, aeval_eq_eval₂Hom, map_eval₂Hom, W.slot_map, eval₂Hom_map_hom]
  rw [show g.comp (algebraMap R A) = (algebraMap S B).comp g₀ from RingHom.ext hg]

theorem map_waeval (g : R →+* A) (x : σ → W p s (MvPolynomial τ R)) (f : WP σ s R) :
    map g (waeval x f) = waeval (fun i => W.map (map g) (x i)) (map g f) :=
  ringHom_waeval (map g) g (by simp) x f

variable (p) in
theorem algHom_eq_waeval [Algebra R A] (g : WP σ s R →ₐ[R] A) (f : WP σ s R) :
    g f = waeval (fun i => W.map g (wx (p := p) i)) f := by
  rw [← algHom_waeval, waeval_wx]

/-! ## Translations -/

theorem shift_X (z : σ → W p s R) (i : σ × Fin s) :
    shift z (X i) = (W.map C (z i.1) + wx i.1).slot i.2 := waeval_X ..

/-! ## Evaluating a Witt ring polynomial -/

theorem map_algHom_expandW [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (f : MvPolynomial σ (W p s R)) :
    W.map g (expandW f) =
      eval₂Hom (W.map (algebraMap R A)) (fun i => W.map g (wx i)) f := by
  rw [expandW, map_eval₂Hom]
  rw [show (W.map g).comp (W.map C) = W.map (algebraMap R A)
        from RingHom.ext (W.algHom_map_C g)]

theorem map_waeval_expandW [Algebra R A] (x : σ → W p s A)
    (f : MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval₂Hom (W.map (algebraMap R A)) x f := by
  simp [map_algHom_expandW]

theorem map_waeval_expandW_self (x : σ → W p s R) (f : MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval x f := by
  rw [map_waeval_expandW]
  rw [show W.map (algebraMap R R) = RingHom.id (W p s R) from RingHom.ext fun _ => rfl]
  rfl

theorem base_expandW [NeZero s] (f : MvPolynomial σ (W p s R)) :
    W.base (expandW f) = rename (fun i => (i, (0 : Fin s))) (map W.base f) := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_WeightsSubst
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Real-weighted bounds under substitution

If each indeterminate of weight `w i` is sent to a polynomial of weighted
degree at most `w i`, then substitution preserves degree bounds. Likewise for
homogeneity and lower bounds. The increment formulations for Witt variables
will use this for substitutions of the individual slots.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
variable {v : τ → ℝ}
variable {c : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S} {j : σ → τ}

theorem High.rename (hf : High w d f) (hj : ∀ i, w i ≤ v (j i)) :
    High v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Ops
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witt degree and the ring operations

`WDeg w d x` gives an upper degree bound `d` on a Witt vector `x` of
polynomials with respect to a weight `w`: slot `j` has degree at
most `d p^j`. This bound is preserved under addition; bounds add
under multiplication. Likewise we treat lower bounds `WLow` and
homogeneity `WHomog`, allowing signed weights and bounds.

In particular the ring law homogeneities used in §2 follow here.
Instead of the ghost recursion, we use a Rees algebra argument. Form
Laurent polynomials (even with real exponents) in `t` with coefficients
in our polynomial ring `A`. Take the Rees subring of sums where
the coefficient of `t^e` has degree at most `e`. Now `WDeg w d x` iff
`[t^d] * x` belongs to the Witt ring of this subring: indeed the slots of this
product are `t^(d p^j) x_j` by Teichmüller multiplication. The degree
bounds for addition and multiplication are immediate on this side.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}

/-! ## Rees argument -/

/-! ## Degree, lower bound and homogeneity -/

theorem WHomog.low (hx : WHomog w d x) : WLow w d x := fun j => (hx j).low

theorem WHomog.of (hx : WDeg w d x) (hl : WLow w d x) : WHomog w d x :=
  fun j => .of (hx j) (hl j)

variable [Fact p.Prime]

/-! ## More operation bounds -/

variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}

theorem WLow.map_C {x : W p s R} : WLow w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Low.C le_rfl

omit [Fact p.Prime] in
theorem WDeg.slot_zero [NeZero s] (hx : WDeg w d x) :
    Deg w d (x.slot 0) := by simpa using hx 0

omit [Fact p.Prime] in
theorem WDeg.scaled (hx : WDeg w d x) {c : ℝ} (hc : 0 ≤ c) :
    WDeg (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Energy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The energy bound

`WEnergy w x` says slot `j` of `x` has `w`-degree ≤ `j p^j`.
In characteristic `p` this condition is preserved by the ring operations,
notably by multiplication. As in §2, we use pure-slot multiplication.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}

namespace WEnergy
variable [Fact p.Prime]

theorem trunc (hx : WEnergy w x) (j : Fin s) :
    WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x) := by
  intro i
  rw [W.slot_trunc]
  refine (hx _).mono ?_
  rw [Fin.val_castLE]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
    (pow_nonneg (Nat.cast_nonneg _) _)

theorem of_trunc (h : ∀ j : Fin s, WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x)) :
    WEnergy w x :=
  fun j => h j (Fin.last _)

omit [Fact p.Prime] in
theorem of_deg_zero (h : WDeg w 0 x) : WEnergy w x :=
  fun j => h.mono (Nat.cast_nonneg j.val) j

@[simp] theorem zero : WEnergy w (0 : W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.zero

theorem map_C {x : W p s R} : WEnergy w (W.map C x) :=
  of_deg_zero WDeg.map_C

variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}

omit [Fact p.Prime] in
theorem single {i : ℕ} {f : MvPolynomial τ R} (hf : Deg w (i * (p:ℝ)^i) f) :
    WEnergy w (W.single (p := p) (s := s) i f) := by
  intro j; rw [W.slot_single]
  split
  · subst i; exact hf
  · exact Deg.zero

end WEnergy
end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Bounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution bounds

Here we combine the `WDeg`, `WLow`, `WHomog` and `WEnergy` calculus
with substitution via `waeval`. In particular `Deg.shift` for
translation by a fixed tuple.

See also `ABC.Witt.Expand` for substitution by Witt ring polynomials.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R S : Type*} [CommRing R] [CommRing S]
variable {v : σ → ℝ} {w : τ → ℝ} {d : ℝ}

/-! ## The weights -/

theorem wt_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ wt p i :=
  pow_nonneg (Nat.cast_nonneg _) _

theorem one_le_wt (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out (p := p.Prime)).one_lt.le)

theorem energy_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ energy p i :=
  mul_nonneg (Nat.cast_nonneg _) (wt_nonneg p i)

theorem scaledWt_nonneg (p : ℕ) (hv : ∀ i, 0 ≤ v i) (i : σ × Fin s) :
    0 ≤ scaledWt p v i :=
  mul_nonneg (hv _) (wt_nonneg p i)

/-! ## Variable and substitution rules -/

section
variable [Algebra R S]
variable {i : σ} {f : WP σ s R} {v' : σ × Fin s → ℝ}
variable {x : σ → W p s (MvPolynomial τ S)}

theorem WDeg.wx_scaled :
    WDeg (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl

protected theorem WDeg.wx :
    WDeg (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Deg.X le_rfl

protected theorem Deg.waeval (hf : Deg v' d f)
    (hx : ∀ i j, Deg w (v' (i, j)) ((x i).slot j)) :
    Deg w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

theorem Deg.waeval_scaled (hf : Deg (scaledWt p v) d f)
    (hx : ∀ i, WDeg w (v i) (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx

theorem Deg.waeval_wt (hf : Deg (wt p) d f)
    (hx : ∀ i, WDeg w 1 (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j

protected theorem WLow.wx :
    WLow (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Low.X le_rfl

protected theorem Low.waeval (hf : Low v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    Low w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

theorem Low.waeval_scaled (hf : Low (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval hx

theorem Low.waeval_wt (hf : Low (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j

protected theorem High.waeval (hf : High v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    High w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

theorem High.waeval_scaled (hf : High (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval hx

theorem High.waeval_wt (hf : High (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j

protected theorem WEnergy.wx :
    WEnergy (energy p) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl

theorem Deg.waeval_energy (hf : Deg (energy p) d f)
    (hx : ∀ i, WEnergy w (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx

end

/-! ## Translations -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

variable [SeminormedCommRing R]

scoped instance instNormOneClassMvPolynomial_solutions [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one

end OAI.NumberTheory.Transcendence.MvPolynomialNorm
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Translate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.W.base_teich _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Invariant Taylor expansion

Witt translation by a formal increment gives rise to invariant derivatives,
indexed by monomials. We give polynomial identities expressing this action:
evaluation (`waeval_invDeriv`, `waeval_add`), product rule, commutativity.
These complement §2 "Substitution and translation" of the manuscript.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]

section
variable (p)

/-- Monomial support in the increment variables. -/
@[expose] def invSupport (f : WP σ s R) : Finset (σ × Fin s →₀ ℕ) :=
  (sumAlgEquiv R _ _ (coadd p f)).support

variable {p} in
@[simp] theorem mem_invSupport_iff {m : σ × Fin s →₀ ℕ} {f : WP σ s R} :
    m ∈ invSupport p f ↔ invDeriv p m f ≠ 0 := mem_support_iff

theorem invDeriv_apply (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m f = coeff m (sumAlgEquiv R _ _ (coadd p f)) := rfl

theorem invDeriv_mul [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (f g : WP σ s R) :
    invDeriv p m (f * g) =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, invDeriv p i.1 f * invDeriv p i.2 g := by
  rw [invDeriv_apply, map_mul, map_mul, coeff_mul_apply]; rfl

theorem coeff_invDeriv (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff (n.sumElim m) (coadd p f) :=
  coeff_coeff_sumAlgEquiv n m _

theorem swap_coadd (f : WP σ s R) :
    rename Sum.swap (coadd p f) = coadd p f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, add_comm]
  congr 1 <;> ext <;> simp

theorem coeff_invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff n (invDeriv p m f) := by
  rw [invDeriv_apply, invDeriv_apply, ← coeff_coeff_commAlgEquiv,
    commAlgEquiv_sumAlgEquiv, swap_coadd]

theorem map_coadd (g : R →+* A) (f : WP σ s R) :
    map g (coadd p f) = coadd p (map g f) := by
  rw [coadd, coadd, map_waeval]
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> ext <;> simp

theorem map_invDeriv (g : R →+* A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    map g (invDeriv p m f) = invDeriv p m (map g f) := by
  ext i
  change coeff i (map g (invDeriv p m f)) = coeff i (invDeriv p m (map g f))
  rw [coeff_map_apply, coeff_invDeriv, coeff_invDeriv, ← map_coadd, coeff_map_apply]

theorem invDeriv_C [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (r : R) :
    invDeriv p m (C r) = if 0 = m then C r else 0 := by
  simp [invDeriv_apply, coadd, coeff_C]

end

section Evaluation

variable [Algebra R A]

/-! ## Taylor's formula -/

theorem aeval_coadd (x y : σ → W p s A) (f : WP σ s R) :
    aeval (Sum.elim (fun i => (y i.1).slot i.2) (fun i => (x i.1).slot i.2)) (coadd p f) =
      waeval (x + y) f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, Pi.add_apply]
  congr 1 <;> ext <;> simp

/-- Taylor expansion with increment `y`. -/
theorem waeval_add (x y : σ → W p s A) (f : WP σ s R) :
    waeval (x + y) f =
      ∑ m ∈ invSupport p f, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [← aeval_coadd, aeval_eq_eval₂Hom, ← eval₂Hom_sumAlgEquiv]
  simp only [waeval_monomial, map_one, one_mul]
  exact eval₂_eq ..

theorem waeval_add_of_subset (x y : σ → W p s A) (f : WP σ s R)
    {t : Finset (σ × Fin s →₀ ℕ)} (h : invSupport p f ⊆ t) :
    waeval (x + y) f =
      ∑ m ∈ t, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [waeval_add]
  refine Finset.sum_subset h fun m _ hm => ?_
  simp only [mem_invSupport_iff, not_not] at hm
  rw [hm, map_zero, zero_mul]

/-- Evaluation is increment coefficient extraction. -/
theorem waeval_invDeriv_self (x : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) = coeff m (shift x f) := by
  classical
  have h (g : WP σ s R) :
      waeval (fun i => W.map (C (σ := σ × Fin s)) (x i)) g = C (waeval x g) :=
    (algHom_waeval (Algebra.ofId ..) x g).symm
  rw [shift, show (fun i => W.map C (x i) + wx i) = (fun i => W.map C (x i)) + wx
    from funext fun i => by rw [Pi.add_apply]]
  rw [waeval_add_of_subset _ _ _ (Finset.subset_insert m _), coeff_sum_apply]
  simp [h]

theorem waeval_invDeriv (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) =
      coeff m (waeval (fun i => W.map C (x i) + wx i) f) := by
  have h := waeval_invDeriv_self x m (map (algebraMap R A) f)
  rwa [← map_invDeriv, waeval, aeval_map_algebraMap, shift,
    waeval, aeval_map_algebraMap] at h

theorem algHom_invDeriv (p : ℕ) [Fact p.Prime] (g : WP σ s R →ₐ[R] A)
    (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    g (invDeriv p m f) =
      coeff m (waeval (p := p) (fun i => W.map C (W.map g (wx i)) + wx i) f) := by
  rw [algHom_eq_waeval p, waeval_invDeriv]

end Evaluation

variable (p)

@[simp] theorem constantCoeff_invDeriv (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    constantCoeff (invDeriv p m f) = coeff m f := by
  simpa using waeval_invDeriv_self (p := p) 0 m f

@[simp] theorem invDeriv_zero (f : WP σ s R) : invDeriv p 0 f = f := by
  ext i
  exact (coeff_invDeriv_comm p i 0 f).trans (constantCoeff_invDeriv p i f)

variable {p} in
theorem shift_invDeriv (z : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    shift z (invDeriv p m f) = invDeriv p m (shift z f) := by
  rw [← waeval_wx (p := p) (invDeriv _ _ (shift z f)), waeval_invDeriv, waeval_shift,
    algHom_invDeriv]
  simp only [map_shift_wx, map_add, add_assoc]
  rfl

/-- Invariant derivatives commute, by commutativity and associativity of Witt addition. -/
theorem invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m (invDeriv p n f) = invDeriv p n (invDeriv p m f) := by
  let A := WP σ s R
  have h : waeval (wx (R := R) (p := p)) (invDeriv p m (invDeriv p n (map (algebraMap R A) f))) =
      waeval (wx (R := R) (p := p)) (invDeriv p n (invDeriv p m (map (algebraMap R A) f))) := by
    rw [waeval_invDeriv_self, waeval_invDeriv_self, shift_invDeriv, shift_invDeriv,
      coeff_invDeriv_comm]
  simpa only [← map_invDeriv, waeval, aeval_map_algebraMap, slot_wx, Prod.mk.eta,
    aeval_X_left_apply] using h

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_DualPull
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo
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

variable (A : I → J → ℤ)

variable (p) in
/-- Pullback by the encoding. -/
def pull : WP I s K →ₐ[K] WP J s K :=
  waeval (encode A (wx (p := p)))

lemma waeval_pull {L : Type*} [CommRing L] [Algebra K L]
    (x : J → W p s L) (f : WP I s K) :
    waeval x (pull p A f) = waeval (encode A x) f := by
  rw [pull, algHom_waeval]
  exact waeval_congr (fun _ => by simp [map_encode]) f

variable (p)

lemma constantCoeff_pull (f : WP I s K) : constantCoeff (pull p A f) = constantCoeff f := by
  simpa using waeval_pull A (0 : J → W p s K) f

/-- Compute each Taylor coefficient after pullback. The sum itself is also
pulled back. This makes covariance of invariant operators easy to read off. -/
lemma invDeriv_pull (m : J × Fin s →₀ ℕ) (f : WP I s K) :
    invDeriv p m (pull p A f) =
      pull p A (∑ n ∈ invSupport p f, monomial n ((pull p A (invDeriv p n f)).coeff m)) := by
  let x : J → W p s (WP J s (WP J s K)) := wx
  let y : J → W p s (WP J s (WP J s K)) := fun i => W.map C (wx i)
  have ex (g : WP J s K) : waeval x g = map C g := by
    rw [waeval, ← aeval_map_algebraMap (WP J s K)]
    exact waeval_wx (p := p) _
  have ey (g : WP J s K) : waeval y g = C g :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom K _ _) g).symm
  have e0 : invDeriv p m (pull p A f) = (waeval (y + x) (pull p A f)).coeff m := by
    rw [← waeval_wx (p := p) (invDeriv p m _), waeval_invDeriv]
    rfl
  rw [e0, add_comm y x, waeval_pull, map_add, waeval_add, coeff_sum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← waeval_pull, ← waeval_pull, ex, ey, mul_comm, coeff_C_mul_apply, coeff_map_apply]
  rw [mul_comm, C_mul', ← map_smul, smul_monomial, smul_eq_mul, mul_one]

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_WeightsCoeffL
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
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

open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m : σ →₀ ℕ) (n : τ →₀ ℕ) (f g : MvPolynomial (σ ⊕ τ) R)

@[simp] theorem coeff_coeffL :
    (coeffL m f).coeff n = f.coeff (m.sumElim n) :=
  coeff_coeff_sumAlgEquiv m n f

theorem mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support :=
  mem_support_coeff_sumAlgEquiv m n f

variable {m n f g}

/-! ## Degree bounds -/

variable {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}

theorem Deg.coeffL (hf : Deg (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

theorem Low.coeffL (hf : Low (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

theorem High.coeffL (hf : High (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    High v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_lt_iff_lt_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

theorem Homog.coeffL (hf : Homog (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

/-! ## Naturality -/

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_TranslateBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translation bounds

Translation by a formal increment respects the grading, so its
coefficients, the invariant derivatives, adjust weight bounds
accordingly. In particular, on jets the index loss is at most
the weight of the derivative. See §2 of the paper.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
variable {f g : WP σ s R} {d : ℝ}

omit [Fact p.Prime] in
theorem scaledWt_one : scaledWt (σ := σ) (s := s) p 1 = wt p := by
  funext i; simp [scaledWt]

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_DualWittAction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo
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

/-! ## Additive polynomials -/

/-- An additive polynomial in Witt coordinates has only base p-power monomials. -/
lemma additive_monomials [Finite I] [CharP K p] (f : WP I s K)
    (h : ∀ x y : I → W p s (AlgebraicClosure K),
      waeval (x + y) f = waeval x f + waeval y f)
    {m : I × Fin s →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i : I, ∃ e : ℕ, m = Finsupp.single (i, 0) (p ^ e) := by
  -- Work on points over an infinite perfect field.
  let L := AlgebraicClosure K
  let F : (I → W p s L) →+ L := AddMonoidHom.mk' (fun x => waeval x f) h
  have hF (x y : I → W p s L) (hx : ∀ i, W.base (x i) = W.base (y i)) : F x = F y := by
    have hex (i) : (p : W p s L) ∣ (x - y) i :=
      (W.p_dvd_iff _).mpr (by simp [hx])
    choose z hz using hex
    have : x - y = p • z := funext fun i => by rw [hz, Pi.smul_apply, nsmul_eq_mul]
    rw [← sub_eq_zero, ← map_sub, this, map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let g := map (algebraMap K L) f
  let pack (x : I × Fin s → L) (i : I) : W p s L := W.mk fun j => x (i, j)
  have he x : eval x g = F (pack x) := by unfold g; rw [eval_map]; rfl
  have h' (x y z : I × Fin s → L) (hz : ∀ i ∈ {i | i.2 = 0}, z i = x i + y i) :
      eval z g = eval x g + eval y g := by
    rw [he, he, he, ← map_add]
    exact hF _ _ fun i => by rw [Pi.add_apply, map_add]; exact hz (i, 0) rfl
  have hm' : m ∈ g.support := by
    rw [mem_support_iff, coeff_map]
    exact (map_ne_zero _).mpr (mem_support_iff.mp hm)
  obtain ⟨⟨i, j⟩, hj, e, he⟩ := single_of_eval_add p h' hm'
  exact ⟨i, e, (show j = 0 from hj) ▸ he⟩

omit [NeZero s] in
/-- When all positive Taylor operators are constant,
the polynomial minus its constant term is additive. -/
lemma additive_of_invDeriv_constant (f : WP I s K)
    (h : ∀ m ≠ 0, invDeriv p m f = C (f.coeff m))
    {L : Type} [Field L] [Algebra K L] (x y : I → W p s L) :
    let g := f - C (constantCoeff f)
    waeval (x + y) g = waeval x g + waeval y g := by
  suffices waeval (x + y) f - waeval (x + 0) f =
      waeval (0 + y) f - waeval (0 + 0 : I → W p s L) f by
    rw [add_zero, zero_add, zero_add, waeval_zero] at this
    simp only [map_sub, waeval_C]
    rw [sub_eq_iff_eq_add.mp this, add_comm]
    abel
  simp only [waeval_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m = 0
  · subst m
    simp
  · rw [h m hm, waeval_C, waeval_C]

/-! ## The lowering action -/

variable (p)

omit [NeZero s] in
lemma slot_weight_ge_one {m : I × Fin s →₀ ℕ} (hm : m ≠ 0) :
    1 ≤ Finsupp.weight (wt p) m := by
  refine le_trans (b := Finsupp.weight (1 : I × Fin s → ℝ) m) ?_
    (Witt.weight_mono (one_le_wt p) m)
  rw [Witt.weight_one]
  have : 1 ≤ m.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hm)
  exact_mod_cast this

omit [Fact p.Prime] in
lemma wt_tests (i : I × Fin s) : Finsupp.weight (wt p) (tests p i) = wt p i := by
  simp [tests, wt, Finsupp.weight_single]

/-! ## Perfectness in low weights -/

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_DualPush
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushing distributions along the encoding

The transpose of pullback acts on test distributions. We compute it
on the low-weight generators and prove the linear-part formula; see
`image_coeff`, `pair_pull`. Its linear part can be tested directly
on the corresponding primitive elements of the coalgebra (= additive
polynomials).
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {I J : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

variable (p)

/-! ## Linear coefficient extraction by primitives -/

/-- The additive polynomial dual to a generator. -/
@[expose] def additive (i : I × Fin s) : WP I s K :=
  X (i.1, 0) ^ (p ^ i.2.val)

lemma tests_injective : Function.Injective (tests (I := I) (s := s) p) := by
  intro i j h
  have hw : wt p i = wt p j := by rw [← wt_tests, ← wt_tests, h]
  have e : i.2.val = j.2.val := (pow_right_strictMono₀ (show 1 < (p : ℝ) from by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).injective hw
  refine Prod.ext (by_contradiction fun he => ?_) (Fin.ext e)
  have := DFunLike.congr_fun h (i.1, 0)
  simp [tests, ne_comm.mp he, (Fact.out (p := p.Prime)).ne_zero] at this

lemma coeff_tests_additive (i j : I × Fin s) [Decidable (i = j)] :
    (additive (K := K) p i).coeff (tests p j) = if i = j then 1 else 0 := by
  classical
  rw [additive, coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl

variable [CharP K p]

variable [Fintype I] [Fintype J]

omit [Fintype I] in
lemma pull_additive (A : I → J → ℤ) (i : I × Fin s) :
    pull p A (additive (K := K) p i) =
      ∑ j, C (A i.1 j : K) * additive p (j, i.2) := by
  rw [additive, pull, map_pow, waeval_X, ← W.base_apply, map_encode, encode_apply, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, base_wx, map_intCast, ← iterateFrobenius_def, map_intCast]
  rfl

/-! ## Pushforward as polynomial substitution -/

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_DualTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transposing the retraction

We obtain the desired extension of Witt polynomials by transposing a module
retraction (cf. §5.2). Here our module retraction is supplied directly on
the polynomial presentation in the truncated range.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {I J : Type}

/-! ## Crossing from real weights (Witt degree) to natural weights (retraction system) -/

lemma weight_wt (m : I × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m = (Finsupp.weight (genWeight p) m : ℝ) := by
  have : wt (σ := I) (s := s) p = fun i => (genWeight p i : ℝ) := by
    ext; simp [wt, genWeight]
  rw [this, Witt.weight_natCast]

lemma homog_wt_iff {K : Type*} [Field K] {g : WP I s K} {n : ℕ} :
    Homog (wt p) n g ↔ IsWeightedHomogeneous (genWeight p) g n := by
  simp [Homog, OnSupp, weight_wt, mem_support_iff, IsWeightedHomogeneous]

/-! ## Construction and degree bounds -/

/-! ## Equivariance -/

end OAI.NumberTheory.ABC.Polar
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_LinearSquare
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

section Basis

variable (w : Finset I → MvPolynomial J K)

theorem extend_kill (i : I) (g : MvPolynomial I K) :
    extend w (X i ^ 2 * g) = 0 := by
  induction g using induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial m a =>
    have h : ¬ ∀ j, (m + Finsupp.single i 2 : I →₀ ℕ) j ≤ 1 := by
      intro h
      specialize h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h
      omega
    rw [mul_comm, ← monomial_add_single, extend_monomial, val, ite_eq_right h, smul_zero]

end Basis

end

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_RetractionDigit
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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

variable (t : ℕ) (u : I → MvPolynomial J K)
  (L : MvPolynomial I K →ₗ[K] MvPolynomial J K)

variable {t}

/-- Characterizing formula on products of low monomials and dilated polynomials. -/
lemma splice_mul_expand (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (g : MvPolynomial I K) :
    splice t u L (monomial l 1 * expand t g) =
      aeval u (monomial l (1 : K)) * expand t (L g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial h c =>
    rw [expand_monomial, monomial_mul_monomial, one_mul, splice_monomial u L ht hl]
  | add _ _ ha hb => simp only [map_add, mul_add, ha, hb]

lemma splice_one (ht : 0 < t) (hL : L 1 = 1) :
    splice t u L 1 = 1 := by
  have h0 : monomial (0 : I →₀ ℕ) (1 : K) = 1 := rfl
  simpa only [h0, hL, map_one, one_mul] using
    splice_mul_expand u L ht (l := 0) (fun _ => ht) 1

end OAI.NumberTheory.ABC.Polar.Digit
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_RetractionTriangular
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

variable (A : I → J → ZMod p)

variable (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p))

lemma start [Fintype J] [DecidableEq J]
    {b : J → I → ZMod p}
    (hb : ∀ j k, ∑ i, b j i * A i k = if j = k then 1 else 0)
    (D q : ℕ) :
    Nonempty (PartialRetraction A E D q 0) := by
  let y (x : I × Fin s) : PJ := ∑ j, b j x.1 • X (j, x.2)
  let φ : PI →ₐ[ZMod p] PJ := aeval y
  have hφ (x : J × Fin s) : φ (linear A x) = X x := by
    rcases x with ⟨k, h⟩
    have hb' (j : J) : ∑ i, A i k * b j i = if j = k then 1 else 0 := by
      rw [← hb]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [linear, linForm, φ, map_sum, map_smul, rename_X, aeval_X, y, slot,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, hb', ite_smul]
  refine ⟨⟨φ.toLinearMap, φ.map_one, ?_, ?_, ?_⟩⟩
  · intro g n hg
    apply Homogeneous.aeval hg
    intro i
    exact IsWeightedHomogeneous.sum _ _ _ fun _ _ =>
      Homogeneous.smul (isWeightedHomogeneous_X ..) _
  · intro x g n _ _
    change φ (_ * g) = X x * φ g
    rw [system, ite_eq_right (Nat.not_lt_zero _), map_mul, hφ]
  · intro x hx
    exact absurd hx (Nat.not_lt_zero _)

variable [Fact p.Prime]

lemma step {D q : ℕ}
    (hE : ∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h : Fin s) (r : PartialRetraction A E D q h.val)
    (op : SlotOp (slot h) (genWeight p) (p ^ h.val)
      A (fun j => E (j, h)) D (q * p ^ (s - 1 - h.val))) :
    Nonempty (PartialRetraction A E D q (h.val + 1)) := by
  refine ⟨⟨r.L ∘ₗ op.F, ?_, ?_, ?_, ?_⟩⟩
  · rw [LinearMap.comp_apply, op.one, r.one]
  · exact fun hg => r.homog (op.homog hg)
  · intro x g n hg hD
    suffices op.F (system A E (h.val + 1) x * g) = system A E h.val x * op.F g from by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, this,
        r.intertwines x (op.homog hg) hD]
    by_cases hx : x.2 = h
    · rcases x with ⟨j, h'⟩
      change h' = h at hx
      subst h'
      rw [system, ite_eq_left (Nat.lt_succ_self _), system, ite_eq_right (Nat.lt_irrefl _)]
      exact op.intertwines j hg hD
    · have hiff : x.2.val < h.val + 1 ↔ x.2.val < h.val := by omega
      have heq : system A E (h.val + 1) x = system A E h.val x := by
        simp only [system, hiff]
      rw [heq]
      exact op.outside (outside_system A E hE h x hx) g
  · intro x hx g
    rw [LinearMap.comp_apply]
    by_cases hxe : x.2 = h
    · rcases x with ⟨i, h'⟩
      change h' = h at hxe
      subst h'
      change r.L (op.F (X (slot h i) ^ (q * _) * g)) = 0
      rw [op.kill i g, map_zero]
    · rw [op.outside (pow_mem (outside_X h x hxe) _)]
      exact r.kill x (by omega) _

omit [Fact p.Prime] in
lemma finish {D q : ℕ} (r : PartialRetraction A E D q s) :
    Nonempty (TriRetraction E D q) := by
  refine ⟨⟨r.L, r.one, r.homog, ?_, fun x => r.kill x x.2.isLt⟩⟩
  intro x g n hg hD
  simpa only [system, ite_eq_left x.2.isLt] using r.intertwines x hg hD

end Triangular

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ844VE.ABC_Polar_Statement
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Equivariant polarization (§5)

This is the interface used by the decoders in §6. We package the required
consequence of the polynomial identity in Lemma "Equivariant polarization":
a linear map carrying jet congruences along the encoding matrix, with a degree
bound in each channel separately.
-/

section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt Filter

/-- Required conclusion of the equivariant polarization lemma (§5). -/
def PolarStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I]
    {A : I → J → ℤ} {s q : ℕ},
    Moments A → 0 < s → 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nonempty (Polarization A p s
        ((Fintype.card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000)
        ((s : ℝ) * q * (p : ℝ) ^ (s - 1)))

end OAI.NumberTheory.ABC.Polar
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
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

variable {R S : Type*}

open MvPolynomial

variable [CommSemiring R] [CommSemiring S]

/-- Coordinates up to degree `d`; ignores higher terms. -/
def coeffVec (d : ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp [coeff_add_apply]
  map_smul' a p := by funext m; simp

lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl

lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm

variable [Finite σ]

@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]

@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Rational_ProbesDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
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

/-- Compare dimensions by a ratio of (degree + 1), via termwise
comparison in the binomial coefficient formulas. -/
lemma compare_card (σ : Type*) [Fintype σ] {a b k : ℕ}
    (hk : 0 < k) (h : a + 1 ≤ k * (b + 1)) :
    card (Mon σ a) ≤ k ^ card σ * card (Mon σ b) := by
  refine Nat.le_of_mul_le_mul_left ?_ (card σ).factorial_pos
  rw [Mon.card, Mon.card,
    ← Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm,
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact ascFactorial_bound hk h _

open Real

end OAI.NumberTheory.ABC.Rational.Probes
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Residual_HassePower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Power divisibility of low Taylor coefficients

Supports §4 of the ABC manuscript. In taking a Taylor coefficient through
order `n` of a product, a positive-degree contribution can come from at most
`n` factors. In particular a factor `g^b` in the original polynomial leaves
a factor `g^(b-n)` in the coefficient. One can impose these simultaneously
(without coprimality). We prove the underlying statement for coefficients of
arbitrary products, then specialize to Hasse derivatives.
-/

section

namespace OAI.NumberTheory.ABC.Residual

open MvPolynomial

variable {R σ ι : Type*} [CommSemiring R]

/-- Taking a coefficient of degree `d` in `g^b` can cost at most `d` copies
of the constant coefficient of `g`. -/
theorem dvd_coeff_pow (g : MvPolynomial σ R) (b : ℕ) (k : σ →₀ ℕ) :
    constantCoeff g ^ (b - k.degree) ∣ (g ^ b).coeff k := by
  classical
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change _ ∣ MvPolynomial.coeff i _ * MvPolynomial.coeff j _
    rw [map_add]
    by_cases hj : j = 0
    · subst j
      rw [map_zero, ← constantCoeff_eq]
      have hm := mul_dvd_mul (ih i) (dvd_refl (constantCoeff g))
      rw [← pow_succ] at hm
      exact dvd_trans (pow_dvd_pow _ (by omega)) hm
    · have hj' : j.degree ≠ 0 := mt j.degree_eq_zero_iff.mp hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (ih i) _)

/-- Simultaneous version of `dvd_coeff_pow`. Applies to a product of powers
times an arbitrary polynomial, with no coprimality assumptions. -/
theorem dvd_coeff_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, constantCoeff (g i) ^ (b i - n)) ∣ ((∏ i ∈ s, g i ^ b i) * r).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_assoc, coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_add] at hk
    exact mul_dvd_mul
      (dvd_trans (pow_dvd_pow _ (by omega)) (dvd_coeff_pow _ _ i))
      (ih j (by omega))

end OAI.NumberTheory.ABC.Residual
end
end

section
-- module Solutions.OAIQ844VE.ABC_ScaleLogs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Log bounds for scale parameters. -/

namespace OAI.NumberTheory.ABC.Scale

open Real (exp log)

section

variable (σ : Scale)

lemma mstar_le : σ.mstar ≤ 2 * exp (100 * σ.n * σ.B) :=
  ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)

lemma log_N_le : log σ.N ≤ 1001 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

end

end OAI.NumberTheory.ABC.Scale
end

section
-- module Solutions.OAIQ844VE.ABC_Split_Core
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two sets of variables

Throughout the last constructions of Section 4 we use one Witt variable
`Z` and one ordinary variable `t` per input coordinate. We arrange these
as polynomials in `t` with coefficients depending on `Z`. We bound the two
degrees separately, and use two truncations of coefficients of expansions
at points, or product jets.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- Polynomials in ordinary variables with coefficients scalar polynomials
on Witt vectors. -/
abbrev Mixed (σ : Type*) (s : ℕ) (K : Type*) [CommRing K] :=
  MvPolynomial σ (WP σ s K)

variable {p s : ℕ} {σ K : Type*} [CommRing K]

/-- Regard an ordinary polynomial as independent of the Witt variables. -/
def ordinary : MvPolynomial σ K →+* Mixed σ s K := map C

/-- Degree bound in the Witt variables. -/
def WittDeg (p : ℕ) (D : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m, Deg (wt p) D (f.coeff m)

/-- Rectangular truncation: product jets on the Witt side at `z`, on
the ordinary side around zero. -/
def Rect [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ)
    (f g : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, m.degree ≤ J → Jet z d (f.coeff m) (g.coeff m)

theorem coeff_ordinary (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (ordinary f : Mixed σ s K).coeff m = C (f.coeff m) :=
  coeff_map ..

theorem ordinary_monomial (m : σ →₀ ℕ) (a : K) :
    (ordinary (monomial m a) : Mixed σ s K) = monomial m (C a) :=
  map_monomial ..

theorem totalDegree_ordinary (f : MvPolynomial σ K) :
    (ordinary f : Mixed σ s K).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset ..)

end OAI.NumberTheory.ABC.Split
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_JetBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.W.base_teich _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary Witt jets

Equality of jets (`Jet`) is defined using a lower bound on weights,
after translation. Here are the basic consequences: coefficient
interpretation, compatibility with degree cutoffs and point evaluation,
and ring congruence rules.
-/

section

namespace OAI.NumberTheory.ABC.Witt.Jet

open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R]
variable {z : σ → W p s R} {d e : ℝ} {f g u v : WP σ s R}

theorem high (h : Jet z d f g) : High (wt p) d (shift z (f - g)) := h

theorem mono (h : Jet z d f g) (he : e ≤ d) : Jet z e f g :=
  h.high.mono he

@[simp, refl] theorem refl (f : WP σ s R) : Jet z d f f := by
  simp [Jet]

theorem coeff (h : Jet z d f g) {m : σ × Fin s →₀ ℕ}
    (hm : Finsupp.weight (wt p) m ≤ d) :
    (shift z f).coeff m = (shift z g).coeff m := by
  simpa only [map_sub, coeff_sub, sub_eq_zero] using h.high.coeff_eq_zero hm

theorem iff_coeff :
    Jet z d f g ↔ ∀ m : σ × Fin s →₀ ℕ, Finsupp.weight (wt p) m ≤ d →
      (shift z f).coeff m = (shift z g).coeff m := by
  refine ⟨fun h _ => h.coeff, fun h m hm => lt_of_not_ge fun hw => ?_⟩
  exact mem_support_iff.mp hm (by rw [map_sub, coeff_sub, h m hw, sub_self])

theorem waeval (h : Jet z d f g) (hd : 0 ≤ d) :
    waeval z f = waeval z g := by
  rw [← constantCoeff_shift, ← constantCoeff_shift]
  exact h.coeff (m := 0) (by simpa)

@[symm] theorem symm (h : Jet z d f g) : Jet z d g f :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).symm

theorem trans (h : Jet z d f g) (h' : Jet z d g u) : Jet z d f u :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).trans (h'.coeff hm)

theorem of_eq (h : f = g) : Jet z d f g := h ▸ refl _

theorem add (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f + u) (g + v) := by
  rw [Jet, add_sub_add_comm, map_add]
  exact h.high.add h'.high

theorem neg (h : Jet z d f g) : Jet z d (-f) (-g) := by
  simpa only [Jet, neg_sub_neg] using h.symm

theorem sub (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f - u) (g - v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sub_zero_iff : Jet z d (f - g) 0 ↔ Jet z d f g := by
  rw [Jet, Jet, sub_zero]

theorem mul_left (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (u * f) (u * g) := by
  rw [Jet, ← mul_sub, map_mul]
  exact h.high.mul_left fun i => pow_nonneg (Nat.cast_nonneg _) _

theorem mul_right (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (f * u) (g * u) := by
  rw [mul_comm f, mul_comm g]
  exact h.mul_left u

theorem mul (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f * u) (g * v) :=
  (h.mul_right u).trans (h'.mul_left g)

theorem pow (h : Jet z d f g) (n : ℕ) : Jet z d (f ^ n) (g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem sum {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∑ i ∈ t, a i) (∑ i ∈ t, b i) := by
  rw [Jet, ← Finset.sum_sub_distrib, map_sum]
  exact High.sum fun i hi => (h i hi).high

theorem prod {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∏ i ∈ t, a i) (∏ i ∈ t, b i) := by
  rw [← Finset.prod_attach, ← Finset.prod_attach _ b]
  exact Finset.prod_hom_rel (refl _) fun i _ _ => (h i i.property).mul

end OAI.NumberTheory.ABC.Witt.Jet
end
end

section
-- module Solutions.OAIQ844VE.ABC_Split_Rect
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds in Witt variables and product jets

For our mixed polynomials we use `totalDegree` (in ordinary variables)
and `WittDeg` in Witt variables. And we express equality on product
jets by `Rect`. We need to add and multiply, respecting those bounds
and congruences.
-/

section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K ι : Type*} {p s : ℕ} [CommRing K]
variable {f g u v : Mixed σ s K} {d e : ℝ} {a b : WP σ s K}

theorem WittDeg.mono (hf : WittDeg p d f) (h : d ≤ e) : WittDeg p e f :=
  fun m => (hf m).mono h

theorem WittDeg.zero : WittDeg p d (0 : Mixed σ s K) := by
  intro m; rw [coeff_zero_apply]; exact Deg.zero

theorem WittDeg.add (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f + g) := by
  intro m; rw [coeff_add_apply]; exact (hf m).add (hg m)

theorem WittDeg.sub (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f - g) := by
  intro m; rw [coeff_sub_apply]; exact (hf m).sub (hg m)

theorem WittDeg.mul (hf : WittDeg p d f) (hg : WittDeg p e g) :
    WittDeg p (d + e) (f * g) := by
  classical
  intro m
  rw [coeff_mul_apply]
  exact Deg.sum fun _ _ => (hf _).mul (hg _)

theorem WittDeg.C (ha : Deg (wt p) d a) : WittDeg p d (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · exact ha
  · exact Deg.zero

theorem WittDeg.one : WittDeg p 0 (1 : Mixed σ s K) :=
  WittDeg.C (Deg.one le_rfl)

theorem WittDeg.X (i : σ) : WittDeg p 0 (X i : Mixed σ s K) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · exact Deg.one le_rfl
  · exact Deg.zero

theorem WittDeg.ordinary (q : MvPolynomial σ K) :
    WittDeg p 0 (ordinary q : Mixed σ s K) := by
  intro m; rw [coeff_ordinary]; exact Deg.C le_rfl

variable [Fact p.Prime] {z : σ → W p s K} {J : ℕ}

@[refl] theorem Rect.refl (f : Mixed σ s K) : Rect z d J f f :=
  fun _ _ => .refl _

@[symm] theorem Rect.symm (h : Rect z d J f g) : Rect z d J g f :=
  fun m hm => (h m hm).symm

theorem Rect.trans (h : Rect z d J f g) (h' : Rect z d J g u) :
    Rect z d J f u :=
  fun m hm => (h m hm).trans (h' m hm)

theorem Rect.C (h : Jet z d a b) : Rect z d J (C a) (C b) := by
  classical
  intro m _
  rw [coeff_C_apply, coeff_C_apply]
  split
  · exact h
  · exact .refl _

theorem Rect.add (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f + u) (g + v) := by
  intro m hm
  rw [coeff_add_apply, coeff_add_apply]
  exact (h m hm).add (h' m hm)

theorem Rect.mul (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f * u) (g * v) := by
  classical
  intro m hm
  rw [coeff_mul_apply, coeff_mul_apply]
  apply Jet.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_add] at hm
  exact (h k (by omega)).mul (h' l (by omega))

theorem Rect.mul_right (h : Rect z d J f g) (u : Mixed σ s K) :
    Rect z d J (f * u) (g * u) :=
  h.mul (.refl u)

end OAI.NumberTheory.ABC.Split
end
end

section
-- module Solutions.OAIQ844VE.ABC_Split_Taylor
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_neg_shift _root_.OAI.NumberTheory.ABC.Witt.shift_shift_neg _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separating ordinary variables: Taylor identities

Here `t` denotes our ordinary variables. A polynomial in `t` evaluated
at a tuple `U` of Witt polynomials equals its Taylor expansion around
`t` using displacement `U-t`. And we track total degree in `t` in
terms involving divisibility of low Taylor coefficients.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} {s : ℕ} [CommRing K]

/-- Powers of the displacement `U-t`. -/
def disp (U : σ → WP σ s K) (k : σ →₀ ℕ) : Mixed σ s K :=
  k.prod fun i n => (C (U i) - X i) ^ n

theorem totalDegree_disp [Nontrivial K] (U : σ → WP σ s K) (k : σ →₀ ℕ) :
    (disp U k).totalDegree ≤ k.degree := by
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h : totalDegree (C (U i) - X i) ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ h).trans (Nat.mul_one _).le)

theorem disp_induction (U : σ → WP σ s K)
    (r : ℝ) (P : ℝ → Mixed σ s K → Prop)
    (one : P 0 1) (atom : ∀ i, P r (C (U i) - X i))
    (mul : ∀ {x y f g}, P x f → P y g → P (x + y) (f * g))
    (k : σ →₀ ℕ) :
    P (r * k.degree) (disp U k) := by
  unfold disp
  induction k using Finsupp.induction_linear with
  | zero => simpa using one
  | add k l hk hl =>
    rw [map_add, Nat.cast_add, mul_add,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
    exact mul hk hl
  | single i n =>
    rw [Finsupp.degree_single, Finsupp.prod_single_index (by simp)]
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
      exact mul ih (atom i)

end OAI.NumberTheory.ABC.Split
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Split_Displacement
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.W.base_teich _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {K σ : Type*} [CommRing K]

def basePow (p s : ℕ) [NeZero s] (i : σ) : WP σ s K :=
  X (i, 0) ^ (p ^ (s-1))

def displacement (p s : ℕ) [NeZero s] (k : σ →₀ ℕ) : Mixed σ s K :=
  disp (basePow p s) k

variable [Fact p.Prime]

/-- Lower bound for joint weight (in terms after Witt shift). -/
def JointLow (z : σ → W p s K) (r : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, Low (wt p) (r - P p s * m.degree) (shift z (f.coeff m))

variable {z : σ → W p s K} {r r' : ℝ} {f g : Mixed σ s K}

theorem JointLow.sub (hf : JointLow z r f) (hg : JointLow z r g) :
    JointLow z r (f - g) := by
  intro m; rw [coeff_sub_apply, map_sub]; exact (hf m).sub (hg m)

theorem JointLow.mul (hf : JointLow z r f) (hg : JointLow z r' g) :
    JointLow z (r + r') (f * g) := by
  classical
  intro m
  rw [coeff_mul_apply, map_sum]
  apply Low.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_mul, map_add, Nat.cast_add, mul_add, add_sub_add_comm]
  exact (hf k).mul (hg l)

theorem JointLow.C {a : WP σ s K} (ha : Low (wt p) r (shift z a)) :
    JointLow z r (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · subst m; simpa using ha
  · rw [map_zero]; exact Low.zero

theorem JointLow.one : JointLow z 0 1 := by
  refine JointLow.C (a := 1) ?_
  rw [map_one]; exact Low.one le_rfl

theorem JointLow.X (i : σ) : JointLow z (P p s) (X i) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · subst m
    rw [map_one]
    exact Low.one (by simp)
  · rw [map_zero]; exact Low.zero

theorem JointLow.rect (hf : JointLow z r f) {d : ℝ} {J : ℕ}
    (h : d + P p s * J < r) : Rect z d J f 0 := by
  intro m hm
  rw [coeff_zero_apply, Jet, sub_zero]
  exact (hf m).high (lt_sub_iff_add_lt.mpr <| lt_of_le_of_lt
    (by gcongr; exact P_nonneg) h)

variable [NeZero s]

/-- Center for ordinary variables corresponding to a Witt point. -/
def center (z : σ → W p s K) (i : σ) : K :=
  W.base (z i) ^ (p ^ (s-1))

variable [CharP K p]

theorem shift_basePow (z : σ → W p s K) (i : σ) :
    shift z (basePow p s i) = C (center z i) + basePow p s i := by
  unfold center basePow
  rw [map_pow, shift_X, ← W.base_apply, map_add, W.base_map, base_wx,
    add_pow_char_pow, map_pow]

end OAI.NumberTheory.ABC.Split
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Split_Factor
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

open MvPolynomial

namespace OAI.NumberTheory.ABC.Split

/-- Factor base powers off a slot monomial. Bulk degree goes into base
powers; energy bounds the degree of the residual monomial up to the
rounding loss in each base slot. -/
theorem factor_base {σ τ R : Type*} [Fintype σ] [Fintype τ] [Zero τ]
    [CommSemiring R] {P : ℕ} (hP : 0 < P)
    (w e : σ × τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbase : ∀ i, w (i, 0) = 1)
    (he : ∀ i, e (i, 0) = 0) (hed : ∀ i j, j ≠ 0 → w (i, j) ≤ e (i, j))
    (m : σ × τ →₀ ℕ) (a : R) :
    ∃ (d : σ →₀ ℕ) (r : σ × τ →₀ ℕ),
      Finsupp.weight w r ≤ Finsupp.weight e m + Fintype.card σ * (P : ℝ) ∧
      (P : ℝ) * d.degree ≤ Finsupp.weight w m ∧
      monomial m a = monomial r a *
        aeval (fun i => X (i, 0) ^ P) (monomial d (1 : R)) := by
  classical
  let d := Finsupp.equivFunOnFinite.symm fun i => m (i, 0) / P
  let r := Finsupp.equivFunOnFinite.symm fun x => if x.2 = 0 then m x % P else m x
  have tail (i : σ) (j : τ) (hj : j ∈ Finset.univ.erase 0) : r (i, j) = m (i, j) :=
    ite_eq_right (Finset.mem_erase.mp hj).1
  refine ⟨d, r, ?_, ?_, ?_⟩
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)), he, smul_zero, add_zero, hbase]
    refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
    · rw [tail _ _ hj]
      exact nsmul_le_nsmul_right (hed _ _ (Finset.mem_erase.mp hj).1) _
    · simpa [r] using (Nat.mod_lt (m (i, 0)) hP).le
  · rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_trans ?_
      (Finset.single_le_sum (fun j _ => smul_nonneg (Nat.zero_le _) (hw (i, j)))
        (Finset.mem_univ 0))
    rw [hbase, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.mul_div_le (m (i, 0)) P
  · rw [aeval_monomial, map_one, one_mul, monomial_eq, monomial_eq, mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Fintype.prod_prod_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)), mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [tail i j hj]
    · rw [← pow_mul, ← pow_add]
      simp [r, d, Nat.mod_add_div]

end OAI.NumberTheory.ABC.Split
end
end

section
-- module Solutions.OAIQ844VE.ABC_Split_DisplacementEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring bulk degree into ordinary variables

Given a representative for a Witt jet with the right divisibility,
we need one of much lower Witt degree for coefficient pairing.
The bounds here apply to the
residual after removing prescribed powers. We separate bulk powers
from monomials in this residual, and these powers together with
the prescribed powers are expressed in terms of the ordinary
variables and a displacement. Truncate in the displacement,
retaining agreement on product jets, and use divisibility of low
Taylor coefficients.

The strengthened congruence in `DisplacementAgreement` specializes to
agreement on rectangular product jets by `DisplacementAgreement.rect`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]

/-- Agreement modulo high displacement powers. -/
def DisplacementAgreement (p L : ℕ) (Φ Φ' : Mixed σ s K) : Prop :=
  ∀ c : RingCon (Mixed σ s K), (∀ k : σ →₀ ℕ, L < k.degree → c (displacement p s k) 0) →
    c Φ Φ'

/-- A low-degree representative for `Φ` modulo high displacement powers,
with prescribed divisor. The bounds are for the complementary
factor `B`. -/
def DisplacementEncoded (p L : ℕ) (h : MvPolynomial σ K) (wd : ℝ) (td : ℕ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    DisplacementAgreement p L (ordinary h * B) Φ

variable {p : ℕ} {h : MvPolynomial σ K} {wd : ℝ} {L td : ℕ}
  {Φ Φ' : Mixed σ s K}

theorem DisplacementEncoded.of_matches_zero (hΦ : DisplacementAgreement p L Φ 0) :
    DisplacementEncoded p L h wd td Φ :=
  ⟨0, .zero, by simp, fun c hc => by rw [mul_zero]; exact c.symm (hΦ c hc)⟩

theorem DisplacementEncoded.zero : DisplacementEncoded p L h wd td (0 : Mixed σ s K) :=
  DisplacementEncoded.of_matches_zero fun c _ => c.refl _

theorem DisplacementEncoded.add (hΦ : DisplacementEncoded p L h wd td Φ)
    (hΦ' : DisplacementEncoded p L h wd td Φ') :
    DisplacementEncoded p L h wd td (Φ + Φ') := by
  obtain ⟨B, hw, ht, hz⟩ := hΦ
  obtain ⟨B', hw', ht', hz'⟩ := hΦ'
  refine ⟨B + B', hw.add hw', (totalDegree_add ..).trans (max_le ht ht'), fun c hc => ?_⟩
  rw [mul_add]
  exact c.add (hz c hc) (hz' c hc)

theorem DisplacementEncoded.sum {ι : Type*} {t : Finset ι} {a : ι → Mixed σ s K}
    (ha : ∀ i ∈ t, DisplacementEncoded p L h wd td (a i)) :
    DisplacementEncoded p L h wd td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => DisplacementEncoded.add) DisplacementEncoded.zero ha

/-- The congruence `Rect` bundled. -/
def rectCon [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ) :
    RingCon (Mixed σ s K) where
  r := Rect z d J
  iseqv := ⟨Rect.refl, Rect.symm, Rect.trans⟩
  add' := Rect.add
  mul' := Rect.mul

end OAI.NumberTheory.ABC.Split
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_BoxDilation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carnot dilation and growth

To estimate relative displacements in a mask box, we will apply the
group's dilation with parameter `exp (-L)`. Then ordinary matrix
product estimates suffice. We need one stronger estimate for products
of many matrices (up to the word length), supplied by
`entry_norm_prod_le`: unitriangular products have polynomial,
not exponential, growth in the number of factors and their norms.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open Matrix (BlockUnitriangular entry_norm_prod_le)

open Decoder OAI.LinearAlgebra Real

variable {s : ℕ}

variable {A B : RM s} {E F : ℝ}

theorem Bound.mono (h : Bound A E) (hef : E ≤ F) : Bound A F :=
  fun i j => (h i j).trans (exp_le_exp.mpr hef)

open scoped Pointwise

end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_BoxSpec
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of expansion (§7): interface

`Box s L` indexes the masks for a given length s and scale L. We vary
slightly from the paper by taking coordinate side intervals
`[0, exp(wL))`, instead of `[-exp(wL),exp(wL)]`, where `w` is distance from
the diagonal. Box cardinality and boundary estimates work equally well.

`BoxTheorems` packages all facts used later about these boxes. In
particular `exists_word` builds words of elementary moves for any mask
in the larger box. The matching guarantee on word prefixes supplies
the vertical arrows in the figure in “Expansion by elementary moves.”
The matches `match_mul` and `match_central` are used at the end of one
step of expansion and at the central translation of §8 respectively.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

open Decoder Real

/-- Width of the interval of entries at a given root. -/
def boxWidth (L : ℝ) {s : ℕ} (r : Root s) : ℕ :=
  ⌈exp (r.step * L)⌉₊

/-- Masks in a box of logarithmic scale `L`. -/
structure Box (s : ℕ) (L : ℝ) where
  coord : (r : Root s) → Fin (boxWidth L r)

namespace Box

variable {s : ℕ} {L : ℝ}

def equivCoord : Box s L ≃ ((r : Root s) → Fin (boxWidth L r)) :=
  ⟨coord, Box.mk, fun _ => rfl, fun _ => rfl⟩

instance instFintype : Fintype (Box s L) :=
  Fintype.ofEquiv _ equivCoord.symm

instance instNonempty : Nonempty (Box s L) :=
  ⟨⟨fun _ => ⟨0, Nat.ceil_pos.mpr (exp_pos _)⟩⟩⟩

end Box

end OAI.NumberTheory.ABC.Transport
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_AGL_Tile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]

variable {b : ι → α}

/-- Affine matrices with upper unitriangular linear part. -/
def upper (b : ι → α) (R : Type*) [CommRing R] : Subgroup (AGL ι R) where
  carrier := {g | BlockUnitriangular g.lin.val b}
  one_mem' := blockUnitriangular_one
  mul_mem' := BlockUnitriangular.mul
  inv_mem' := fun {g} hg => BlockUnitriangular.left_inverse hg g.lin.inv_mul

theorem mem_upper {g : AGL ι R} : g ∈ upper b R ↔ BlockUnitriangular g.lin.val b := Iff.rfl

theorem map_mem_upper {g : AGL ι R} (f : R →+* S) (hg : g ∈ upper b R) :
    map f g ∈ upper b S := (mem_upper.mp hg).map f

def mapUpper (b : ι → α) (f : R →+* S) : upper b R →* upper b S :=
  ((map f).comp (upper b R).subtype).codRestrict _ fun g => map_mem_upper f g.2

@[simp] theorem coe_mapUpper (f : R →+* S) (g : upper b R) :
    (mapUpper b f g : AGL ι S) = map f g := rfl

end AGL

/-! ## Counting boundary slots -/

namespace Rare

variable {X Y : Type*} {A B : ℕ} {p q : X → Prop}

protected theorem «exists» [Finite X] [Fintype Y] {r : Y → X → Prop}
    (h : ∀ y, Rare (A * Fintype.card Y) (r y)) :
    Rare A (fun x => ∃ y, r y x) := by
  let f : (Σ y, Subtype (r y)) → {x // ∃ y, r y x} := fun z => ⟨z.2.1, z.1, z.2.2⟩
  have hf : Surjective f := by rintro ⟨x, y, hy⟩; exact ⟨⟨y, x, hy⟩, rfl⟩
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma]
  cases isEmpty_or_nonempty Y
  · simp
  rw [← mul_le_mul_iff_right₀ (Fintype.card_pos (α := Y)), ← mul_assoc, mul_comm _ A,
    Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ (fun y _ => h y)

protected theorem or [Finite X] (hp : Rare (A * 2) p) (hq : Rare (A * 2) q) :
    Rare A (fun x => p x ∨ q x) := by
  simpa using Rare.exists (A := A) (r := fun b : Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)

theorem fin_lt {n t : ℕ} (h : A * t ≤ n) : Rare A (fun x : Fin n => x.val < t) := by
  let f : {x : Fin n // x.val < t} → Fin t := fun x => ⟨x.1.1, x.2⟩
  have hf : Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa

theorem fin_boundary {n t : ℕ} (h : A * 2 * t ≤ n) :
    Rare A (fun x : Fin n => x.val < t ∨ n ≤ x.val + t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val + t at hx
    change n - (x.val + 1) < t
    omega)

end Rare

/-! ## Bounds including the inverse -/

open Matrix

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_BoxMain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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
open Real Decoder BoxAux

variable {s : ℕ} {L d : ℝ}

theorem length_bound (hs : (1000 : ℝ) ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2) := by
  simpa [wordLength] using budget_length hs

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_EvenFibers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps with equal-sized fibers

Utilities for repeating finite lists and changing their indexing. In particular, two
maps from one finite set to another, both having equal-sized fibers, agree after a
permutation.
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Fintype

namespace EvenFibers

variable {ι κ τ : Type}

/-- A domain identified with a product, compatibility on the first coordinate. -/
theorem of_prod {f : κ → ι} (e : κ ≃ ι × τ) (hef : ∀ j, (e j).1 = f j) :
    EvenFibers f := by
  have h (i : ι) : Nat.card {j // f j = i} = Nat.card τ := by
    let e' : {j // f j = i} ≃ {x : ι × τ // x.1 = i} :=
      e.subtypeEquiv (by intro j; simp only [hef])
    exact Nat.card_congr <| e'.trans <|
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = i)).trans <|
        Equiv.uniqueProd _ _
  exact fun a b => (h a).trans (h b).symm

theorem equiv (e : κ ≃ ι) : EvenFibers (e : κ → ι) :=
  of_prod (e.trans (Equiv.prodUnique ι Unit).symm) fun _ => rfl

theorem id : EvenFibers (id : ι → ι) := equiv (Equiv.refl _)

theorem fst : EvenFibers (Prod.fst : ι × κ → ι) :=
  of_prod (Equiv.refl _) fun _ => rfl

theorem snd : EvenFibers (Prod.snd : ι × κ → κ) :=
  of_prod (Equiv.prodComm _ _) fun _ => rfl

variable [Fintype ι] [Fintype κ] {f : κ → ι}

theorem dvd (hf : EvenFibers f) : card ι ∣ card κ := by
  obtain ⟨e, -⟩ := hf.exists_prod
  rw [card_congr e, card_prod]
  exact dvd_mul_right _ _

theorem exists_of_dvd (h : card ι ∣ card κ) :
    ∃ f : κ → ι, EvenFibers f := by
  obtain ⟨d, hd⟩ := h
  let e : κ ≃ ι × Fin d := equivOfCardEq (by simpa only [card_prod, card_fin] using hd)
  exact ⟨fun j => (e j).1, of_prod e fun _ => rfl⟩

theorem comp [Fintype τ] {g : τ → κ} (hf : EvenFibers f) (hg : EvenFibers g) :
    EvenFibers (f ∘ g) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  apply of_prod (d.trans ((e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  intro t
  change (e (d t).1).1 = f (g t)
  rw [he, hd]

/-- Align two maps by permuting the domain. -/
theorem exists_perm {g : κ → ι} (hf : EvenFibers f) (hg : EvenFibers g) :
    ∃ e : Equiv.Perm κ, ∀ j, f j = g (e j) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  refine ⟨e.trans d.symm, fun j => ?_⟩
  rw [← he, ← hd, Equiv.trans_apply, Equiv.apply_symm_apply]

end EvenFibers

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_HermiteMatrix
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

variable {R : Type*} [CommRing R] {m ν : ℕ}

variable {K : Type*} [Field K]

lemma fundamental_off (i j : Slot m ν) (h : i.1 ≠ j.1) :
    sample (0 : R) (fundamental R j) i = 0 := by
  have hi : i.1 ∈ Finset.univ.erase j.1 := by simpa using h
  obtain ⟨g, hg⟩ : (X - C (i.1.val : R)) ^ ν ∣ fundamental R j :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  rw [sample_apply, zero_add, hg, taylor_mul, taylor_pow, map_sub, taylor_X,
    taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_right i.2.isLt.not_ge]

lemma det_ne_zero (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (matrix (m := m) (ν := ν) x).det ≠ 0 := by
  let v : Slot m ν → degreeLT K (m * ν) :=
    fun j => ⟨fundamental K j, mem_degreeLT.mpr (fundamental_degree j)⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  change LinearIndependent K (sampleLT x ∘ v)
  refine LinearIndependent.map' ?_ _ (ker_sampleLT hinj x)
  refine independent_triangle (fun j => j.2.val)
    (fun j => (LinearMap.proj j).comp (sampleLT 0)) ?_ ?_
  · intro j
    change sample (0 : K) (fundamental K j) j ≠ 0
    rw [sample_apply, zero_add, fundamental, taylor_mul, taylor_pow, map_sub, taylor_X,
      taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      taylor_coeff_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hi).1.symm))
  · intro i j h hj
    change sample (0 : K) (fundamental K j) i = 0
    by_cases hi : i.1 = j.1
    · rw [sample_apply, zero_add, hi, fundamental, taylor_mul, taylor_pow, map_sub,
        taylor_X, taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_right]
      exact fun h' => h (Prod.ext hi (Fin.ext (le_antisymm hj h')))
    exact fundamental_off _ _ hi

lemma det_ne_zero_int (t : ℤ) : (matrix (m := m) (ν := ν) t).det ≠ 0 := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  intro h
  apply det_ne_zero (m := m) (ν := ν)
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) (φ t)
  rw [← matrix_map]
  change (φ.mapMatrix _).det = 0
  rw [← φ.map_det, h, map_zero]

end OAI.NumberTheory.ABC.Transport.Hermite
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_HermiteLeakage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

open Module (finrank)

namespace Line

variable {K V B : Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D : ℕ} {η : ℝ} (L : Line K V B ν D η)

variable (m : ℕ)

lemma family_independent : LinearIndependent K (L.family m) := by
  let c (h : ℕ) : (V → degreeLT K (m * ν)) →ₗ[K] (V → K) :=
    ((lcoeff K h).comp (degreeLT K _).subtype).compLeft V
  have lead (j : Fin (m * ν - D) × B) : c j.1.val (L.family m j) = (L.F 0).col j.2 := by
    funext v
    change (X ^ _ * L.w _ v).coeff _ = _
    rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, L.constantCoeff]
    rfl
  refine independent_triangle (fun j => j.1.val)
    (fun j => LinearMap.proj j.2 ∘ₗ L.π.mulVecLin ∘ₗ c j.1.val) ?_ ?_
  · intro j
    change L.π.mulVecLin (c _ _) _ ≠ 0
    rw [lead, L.project_col, Pi.single_eq_same]
    exact one_ne_zero
  · intro i j hij h
    change L.π.mulVecLin (c _ _) _ = 0
    rcases h.eq_or_lt with h | h
    · rw [h, lead, L.project_col, Pi.single_eq_of_ne]
      exact fun e => hij (Prod.ext (Fin.ext h) e)
    · have hz : c i.1.val (L.family m j) = 0 := by
        funext v
        exact (coeff_X_pow_mul' _ _ _).trans (ite_eq_right h.not_ge)
      rw [hz, map_zero, Pi.zero_apply]

lemma intersection_lower (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (m * ν - D) * Fintype.card B ≤ finrank K ↥(L.transported m t ⊓ L.plusSpace m t) := by
  have h := (L.family_independent m).map' (stack m t) (stack_ker m t hinj)
  have eq := finrank_span_eq_card h
  rw [Fintype.card_prod, Fintype.card_fin] at eq
  rw [← eq]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨_, L.family_mem m 0 j, rfl⟩, L.family_mem m t j⟩

lemma in_transported (t : ℤ) (j : Slot m ν) (b : B) :
    (fun i => matrix (t : K) i j • (L.F j.1.val).col b) ∈ L.transported m t := by
  let f : V → degreeLT K (m * ν) := fun v =>
    ⟨(L.F j.1.val) v b • fundamental K j,
      (degreeLT K _).smul_mem _ (mem_degreeLT.mpr (fundamental_degree _))⟩
  have entry (u : ℤ) (i : Slot m ν) :
      stack m u f i = matrix (u : K) i j • (L.F j.1.val).col b := by
    funext v
    rw [stack_apply]
    change sample _ (L.F _ v b • fundamental K j) i = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  refine ⟨f, Submodule.mem_comap.mpr (Submodule.mem_pi.mpr ?_), funext (entry t)⟩
  intro i _
  rw [entry, Int.cast_zero, zero_add]
  by_cases hi : i.1 = j.1
  · rw [hi]
    exact Submodule.smul_mem _ _ (L.col_mem _ _)
  · have hz : matrix (0 : K) i j = 0 := fundamental_off i j hi
    rw [hz, zero_smul]
    exact Submodule.zero_mem _

def delta (t : ℤ) : Matrix (Slot m ν × V) (Slot m ν × B) K :=
  discrepancy (fun j => L.F j.1.val) (fun i => L.F (t + i.1.val)) (matrix (t : K))

lemma col_delta (t : ℤ) (j : Slot m ν) (b : B) :
    LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) ∈
      L.joint m t ⊓ (L.project m).ker := by
  have eq : LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) =
      (fun i => matrix (t : K) i j • (L.F j.1.val).col b) -
      (fun i => matrix (t : K) i j • (L.F (t + i.1.val)).col b) := by
    funext i v
    exact mul_sub _ _ _
  rw [eq]
  constructor
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (L.in_transported m t j b))
      (Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ =>
        Submodule.smul_mem _ _ (L.col_mem _ _)))
  · apply LinearMap.mem_ker.mpr
    funext i
    change L.π.mulVecLin (_ • _ - _ • _) = 0
    rw [map_sub, map_smul, map_smul, L.project_col, L.project_col, sub_self]

lemma rank_joint (t : ℤ) :
    (m * ν) * Fintype.card B + (L.delta m t).rank ≤ finrank K (L.joint m t) := by
  let e := LinearEquiv.curry K K (Slot m ν) V
  have h : (L.delta m t).rank ≤ finrank K ↥(L.joint m t ⊓ (L.project m).ker) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← e.finrank_map_eq]
    refine Submodule.finrank_mono
      (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    rintro _ ⟨⟨j, b⟩, rfl⟩
    exact L.col_delta m t j b
  have eq := ((L.project m).domRestrict (L.joint m t)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, L.project_joint, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    finrank_top, Module.finrank_pi_fintype] at eq
  simp only [Module.finrank_pi, Finset.sum_const, Finset.card_univ, Slot,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at eq
  exact eq ▸ Nat.add_le_add_left h _

lemma rank_count (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    m * ν * Fintype.card B + (L.delta m t).rank + m * ν * Fintype.card B ≤
      finrank K (L.plusSpace m 0) + finrank K (L.plusSpace m t) + D * Fintype.card B := by
  have h := L.intersection_lower m t hinj
  rw [Nat.sub_mul] at h
  have h' := L.rank_joint m t
  unfold joint at h'
  have h'' := L.transported_size m t hinj
  have eq := (L.transported m t).finrank_sup_add_finrank_inf_eq (L.plusSpace m t)
  omega

lemma rank_estimate (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((L.delta m t).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (L.rank_count m t hinj)
  have h₁ := L.plusSpace_size m 0
  have h₂ := L.plusSpace_size m t
  push_cast at h h₁ h₂
  linarith only [h, h₁, h₂]

/-- Leakage numerator for the Hermite matrix: cost for two packet
enlargements plus the relative degree loss for interpolation. -/
lemma rank_bound (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((discrepancy (fun j : Slot m ν => L.F j.1.val) (fun i => L.F (t + i.1.val))
      (matrix (t : K))).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B :=
  L.rank_estimate m t hinj

end Line
end OAI.NumberTheory.ABC.Transport.Hermite
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_Matrix
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Discrepancy and cost identities

Elementary identities used in composing transports (Section 7.1).
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Matrix
open scoped Kronecker

variable {ι κ τ V B K : Type}

section Reduction

variable (p : ℕ)

theorem red_apply (R : Matrix ι κ ℤ) (i : ι) (k : κ) :
    red p R i k = R i k := rfl

theorem red_one [DecidableEq ι] : red p (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)

end Reduction

namespace RowCost

variable [Fintype κ] {R : Matrix ι κ ℤ} {h k : ℝ}

theorem entry_le (hR : RowCost R h) (i : ι) (j : κ) :
    |(R i j : ℝ)| ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => abs_nonneg (R i x : ℝ)) (Finset.mem_univ j)).trans (hR i)

theorem one [DecidableEq κ] : RowCost (1 : Matrix κ κ ℤ) 0 := by
  intro i
  simp [one_apply, apply_ite]

end RowCost

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

namespace LowRank

theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B

/-- Rank bound by number of possibly nonzero columns. -/
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val * V = A from this ▸ mul _ V
  ext i k
  rw [Matrix.mul_apply]
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [ite_eq_right (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [ite_eq_right (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]

end LowRank
end rank

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_Shuttle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

open Decoder

section General

variable {G H ι κ τ : Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h' : H} {ℓ ℓ' : ℝ} {D E : ℕ}

/-- Ability to transport between expanded lists of any length divisible by `D`. -/
structure Routing.Shuttle (R : Routing G H) (x : ι → G) (y : κ → G) (h : H) (ℓ : ℝ) (D : ℕ) :
    Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      R.ride (x ∘ f) (y ∘ g) h ℓ

variable {R : Routing G H}

/-- Repeat a ride in parallel along an even-fiber map. -/
theorem Routing.pullback (R : Routing G H) {x y : ι → G} (t : R.ride x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    R.ride (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : R.ride (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    R.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact R.reindex u (e.trans (.prodComm _ _)) (e.trans (.prodComm _ _))

namespace Routing.Shuttle

variable {x : ι → G} {y : κ → G}

/-- One pair of equal-length expansions suffices. -/
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : R.ride (x ∘ f) (y ∘ g) h ℓ) :
    Routing.Shuttle R x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact R.reindex (R.pullback t ha) e d

theorem mono (t : Routing.Shuttle R x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Routing.Shuttle R x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.mono (t.ride hd hf hg) hh hl⟩

theorem enlarge (t : Routing.Shuttle R x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Routing.Shuttle R x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩

/-- Compose at fixed length-divisibility parameter. -/
theorem trans_same {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' D) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact R.trans (t.ride hd hf ha) (u.ride hd ha hg)

/-- Compose by multiplying length-divisibility parameters. -/
theorem trans {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' E) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))

end Routing.Shuttle

end General

/-! ## Specialization to integer transport matrices -/

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_AxisPowers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dividing by powers of several variables

Helper lemmas for §4.5, on extracting a factor `∏ i, X (v i) ^ b i`.
If a polynomial has the divisibility by each separate power, witnessed on
the monomials individually, we can divide out the product. We save degree
for any weight, by the weighted degree of the product.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

theorem Deg.divMonomial {w : σ → ℝ} {d : ℝ} {f : MvPolynomial σ R} (hf : Deg w d f)
    (m : σ →₀ ℕ) :
    Deg w (d - Finsupp.weight w m) (divMonomial f m) := by
  intro n hn
  rw [support_divMonomial, Finset.mem_preimage] at hn
  rw [le_sub_iff_add_le, add_comm, ← map_add]
  exact hf _ hn

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Determinant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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

theorem Deg.of_frobenius (hf : Deg w (p * d) (f ^ p)) : Deg w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)

end

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Expand
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substituting Witt ring polynomials

Results for the slot expansion of ring polynomials (§2).
These combine with the evaluation bounds to control substitution
into scalar polynomials (e.g. `Deg.waeval_scaled` with `Deg.expandW`).

The weighted degree bounds are reductions to homogeneity on monomials.
The energy bound uses the energy results for ring operations, in
characteristic `p`. Finally the increment bound uses that an increment
in one factor suffices to get the lower weight bound for the product.
It is this bound that enables pulling jet congruences back along
ring polynomials.
-/

section

namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {σ τ R : Type*} [CommRing R]
variable {w : σ → ℝ} {d : ℝ}

/-! ## Weight and energy -/

section
variable {f : MvPolynomial σ (W p s R)}

omit [Fact p.Prime] in
theorem scaledWt_one_p0 : scaledWt p (σ := σ) (s := s) 1 = wt p := by
  funext; simp [scaledWt]

end

omit [Fact p.Prime] in
/-- Obtain a starting energy bound before any substitutions. -/
theorem Deg.to_energy [NeZero s] {f : WP σ s R} (hf : Deg (wt p) d f) :
    Deg (energy p) (((s : ℝ) - 1) * d) f := by
  have hs : 0 ≤ (s : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (NeZero.one_le (n := s)))
  refine (hf.scaled hs).mono_weight fun i =>
    mul_le_mul_of_nonneg_right ?_ (wt_nonneg p i)
  rw [le_sub_iff_add_le]
  exact_mod_cast i.2.isLt

/-! ## Increments and pullback -/

variable {z : σ → W p s R} {F : τ → MvPolynomial σ (W p s R)}
  {f g : WP τ s R}

/-- After centering at the evaluation points, substitution acts by
plugging in increments. -/
theorem shift_waeval_centered (x : τ → W p s R)
    (z : σ → W p s R) (Y : τ → W p s (WP σ s R)) (f : WP τ s R) :
    shift z (waeval Y f) =
      waeval (fun i => W.map (shift z) (Y i) - W.map C (x i)) (shift x f) := by
  simp [waeval_shift, algHom_waeval]

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_JetInverse
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded representatives, nilpotence and inversion on a Witt jet

A Witt jet through weight d can be represented by a polynomial of
weighted degree ≤ d (translate, truncate, translate back).
In particular we apply this to inversion of elements with invertible
value at the point.
-/

section

namespace OAI.NumberTheory.ABC.Witt

open MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]

variable {z : σ → W p s R} {d : ℝ} {f : WP σ s R}

theorem jet_pow_zero (hf : waeval z f = 0) {n : ℕ} (hn : d < n) :
    Jet z d (f ^ n) 0 := by
  rw [Jet, sub_zero, map_pow]
  have hl : Low (wt p) 1 (shift z f) := by
    intro m hm
    have hm' : m.degree ≠ 0 := fun h => mem_support_iff.mp hm
      (by rw [m.degree_eq_zero_iff.mp h, ← constantCoeff_eq, constantCoeff_shift, hf])
    refine le_trans ?_ (weight_mono (w := 1) (one_le_wt p) m)
    rw [weight_one, Nat.one_le_cast]
    exact Nat.pos_of_ne_zero hm'
  exact (hl.pow n).high (by simpa using hn)

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ844VE.ABC_Zero_Difference
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

/-- Suppose a family of functions on `M` with values in `R[X]` admits
finite expansion in the shift `h`: translation by `h` changes each
function by `X` times its derivative (also in the family), plus higher
terms `X^j` times higher derivatives. Then n-fold forward difference
starts with `X^n` times the n-fold iterated derivative at `X = 0`. -/
theorem iterate_diff_coeff (F : A → M → R[X]) (h : M) (D : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (x : M) (n : ℕ) (f : A) (m : ℕ) (hm : m ≤ n) :
    ((Δ_[h])^[n] (F f) x).coeff m =
      if m = n then (F ((D 1)^[n] f) x).coeff 0 else 0 := by
  induction n generalizing f m with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [this]
  | succ n ih =>
    obtain ⟨S, h0, h1, hS⟩ := step f
    have e : Δ_[h] (F f) = ∑ j ∈ S, (X ^ j : R[X]) • F (D j f) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hS y
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_finsetSum, Finset.sum_apply,
      finsetSum_coeff]
    simp only [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul']
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · split_ifs with a b
      · subst m
        rw [ih _ _ (by omega), ite_eq_left (by omega), Function.iterate_succ_apply]
      · rw [ih _ _ (by omega), ite_eq_right (by omega)]
      · omega
      · rfl
    · intro j hj jne
      have : j ≠ 0 := by rintro rfl; exact h0 hj
      split
      · rw [ih _ _ (by omega), ite_eq_right (by omega)]
      · rfl

/-- If translation by `p • h` has an expansion in `X ^ p` with first coefficient
`E 1`, this forces the p-fold iterate of `D 1` on evaluation at zero in `X`. -/
theorem iterate_infinitesimal (p : ℕ) [Fact p.Prime] [CharP R p]
    (F : A → M → R[X]) (h : M) (D E : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (step' : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + p • h) - F f x = ∑ j ∈ S, (X ^ p) ^ j * F (E j f) x)
    (x : M) (f : A) :
    (F ((D 1)^[p] f) x).coeff 0 = (F (E 1 f) x).coeff 0 := by
  obtain ⟨S, h0, h1, hS⟩ := step' f
  have aux := iterate_diff_coeff F h D step x p f p le_rfl
  rw [ite_eq_left rfl, iterate_diff_p, hS, finsetSum_coeff] at aux
  rw [← aux, Finset.sum_eq_single_of_mem 1 h1]
  · rw [pow_one, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  · intro j hj jne
    have : j ≠ 0 := by rintro rfl; exact h0 hj
    have hp := (Fact.out (p := p.Prime)).pos
    have : p < p * j := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) hp
    rw [← pow_mul, coeff_X_pow_mul', ite_eq_right this.not_ge]

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ844VE.ABC_Zero_Tangent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Invariant tangent derivations

For the §3 projection lemma. The key identity is that iterating a
tangent vector field `p` times gives the tangent vector field in the
next slot. We derive this from the formula for multiplication by `p`,
using forward differences.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]

variable (p) in
/-- Tangent derivation in one slot. -/
@[expose] def D (i : σ) (k : Fin s) : Derivation R (WP σ s R) (WP σ s R) :=
  Derivation.mk' (invDeriv p (Finsupp.single (i, k) 1)) (by
    classical
    intro f g
    rw [invDeriv_mul, Finsupp.antidiagonal_single]
    rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
    simp [mul_comm])

variable (p) in
lemma D_apply (i : σ) (k : Fin s) (f : WP σ s R) :
    D p i k f = invDeriv p (Finsupp.single (i, k) 1) f := rfl

variable (p) in
lemma commute_D (i j : σ) (k l : Fin s) :
    Function.Commute (D (R := R) p i k) (D p j l) :=
  fun f => invDeriv_comm p _ _ f

section
variable [DecidableEq σ]

def pulse (i : σ × Fin s) (a : A) (j : σ) : W p s A :=
  W.mk fun k => if (j, k) = i then a else 0

omit [Fact p.Prime] in
lemma slot_pulse (i j : σ × Fin s) (a : A) :
    (pulse (p := p) i a j.1).slot j.2 = if j = i then a else 0 := rfl

lemma pulse_p [CharP A p] (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) (a : A) :
    p • pulse (p := p) (i, k) a = pulse (i, l) (a ^ p) := by
  ext j m
  rw [Pi.smul_apply, nsmul_eq_mul, W.slot_p_mul]
  simp only [pulse, Prod.mk.injEq, ite_pow, zero_pow (Fact.out (p := p.Prime)).ne_zero]
  by_cases e : j = i
  · subst j
    simp only [Fin.ext_iff, true_and]
    split_ifs <;> first | rfl | omega
  · simp [e]

/-- Expansion of a translation in a single slot.
We preimage a suitable superset of the increment support under `Finsupp.single`. -/
lemma pulse_step [Algebra R A] (i : σ × Fin s) (a : A) (f : WP σ s R) :
    ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧ ∀ x : σ → W p s A,
      waeval (x + pulse i a) f - waeval x f =
        ∑ j ∈ S, a ^ j * waeval x (invDeriv p (Finsupp.single i j) f) := by
  let t := insert 0 (insert (Finsupp.single i 1) (invSupport p f))
  let u := t.preimage (Finsupp.single i) (Finsupp.single_injective i).injOn
  refine ⟨u.erase 0, by simp, by simp [u, t], fun x => ?_⟩
  rw [Finset.sum_erase_eq_sub (h := by simp [u, t]), pow_zero, one_mul,
    Finsupp.single_zero, invDeriv_zero]
  have h : invSupport p f ⊆ t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  rw [waeval_add_of_subset _ _ _ h]
  congr 1
  symm
  refine Finset.sum_of_injOn _ (Finsupp.single_injective i).injOn
    (fun _ hj => Finset.mem_preimage.mp hj) ?_ ?_
  · intro m hm hn
    have ne : Finsupp.single i (m i) ≠ m := by
      intro e
      exact hn ⟨_, Finset.mem_preimage.mpr (by rwa [e]), e⟩
    simp only [Ne, Finsupp.ext_iff, not_forall] at ne
    obtain ⟨j, hj⟩ := ne
    have ji : j ≠ i := by rintro rfl; simp at hj
    simp [ji.symm] at hj
    simp only [waeval_monomial, map_one, one_mul, slot_pulse]
    rw [Finsupp.prod, Finset.prod_eq_zero (i := j), mul_zero]
    · simpa using Ne.symm hj
    · simp [ji, Ne.symm hj]
  · intro j _
    simp [waeval_monomial, slot_pulse, mul_comm]

end

variable (p) [CharP R p]

/-- Iterating `p` times advances by one slot. -/
theorem iterate_D (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) :
    (D (R := R) p i k)^[p] = D p i l := by
  classical
  -- Evaluate at generic point, allowing a formal indeterminate for the increment.
  let A := WP σ s R
  let x (j : σ) : W p s (Polynomial A) := W.map Polynomial.C (wx j)
  have hx (f : A) : waeval x f = Polynomial.C f :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom R A (Polynomial A)) f).symm
  let op (n : Fin s) (j : ℕ) : A → A := invDeriv p (Finsupp.single (i, n) j)
  funext f
  have h := iterate_infinitesimal p (fun (g : A) (z : σ → W p s (Polynomial A)) => waeval z g)
    (pulse (i, k) Polynomial.X) (op k) (op l)
    (pulse_step _ _) (by rw [pulse_p i k l hl]; exact pulse_step _ _) x f
  rw [hx, hx, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero] at h
  exact h

variable [NeZero s]

theorem iterate_D_base (i : σ) (k : Fin s) :
    (D (R := R) p i 0)^[p ^ k.val] = D p i k := by
  obtain (_ | s) := s
  · exact Fin.elim0 k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, Function.iterate_mul, ih]
    exact iterate_D _ _ _ _ rfl

/-- The base tangent derivations suffice to detect p-th powers. -/
theorem root_of_D [Fintype σ] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (h : ∀ i, D p i 0 f = 0) :
    ∃ g : WP σ s K, g ^ p = f := by
  classical
  refine root_of_frame p (fun i => D p i.1 i.2) ?_ f ?_
  · intro i j
    simp [D_apply, coeff_X, eq_comm, Finsupp.single_eq_single_iff]
  · rintro ⟨i, k⟩
    rw [← iterate_D_base p i k]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero k.val (Fact.out (p := p.Prime)).ne_zero)
    rw [hn, Function.iterate_succ_apply, h]
    exact Function.iterate_fixed (map_zero _) _

end OAI.NumberTheory.ABC.Zero
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Zero_Eliminate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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
variable {S : Set (σ → W p s K)} {f : WP σ s K} {d r : ℝ}

local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

section
variable (i : σ) (k : Fin s)

theorem preserve {j : σ} {l : Fin s} (hf : D p j l f = 0) (n : ℕ) :
    D p j l ((D p i k)^[n] f) = 0 := by
  rw [(commute_D p j i l k).iterate_right n f, hf]
  exact Function.iterate_fixed (map_zero _) _

theorem lastD (hf : f ≠ 0) {a : ℕ} (ha : (D p i k)^[a] f = 0) :
    ∃ n < a, (D p i k)^[n] f ≠ 0 ∧ ∀ m > n, (D p i k)^[m] f = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz : (D p i k)^[a] f = 0
    · obtain ⟨n, hn, h⟩ := ih hz
      exact ⟨n, by omega, h⟩
    refine ⟨a, by omega, hz, ?_⟩
    intro m hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (map_zero _) _

end

end OAI.NumberTheory.ABC.Zero
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ReductionModel
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contact data: model option

This file forms part of the statement only.

`ModelContact`: exactly the model in Theorem A. Uses
`Vojta.Geometry.ReductionModel` for the proper model and specifies an arbitrary
closed target in that model with the given generic support. We only need
the underlying closed set of the input closed subscheme (conversely
one can use the reduced closed subscheme). Its `hit` predicate uses the
actual reduction of the point, as in `Vojta.Geometry.ReductionModel.contact`.
No flatness hypothesis, no requirement to take schematic closure.

`ContactCode`: the finite data used for contact (tags for model and
homogeneous modes, shared data type; homogeneous mode specified
elsewhere). The `Presented` relation below says the code contains the
relevant part of an affine presentation of the model data:

* A list covering exclusions. Think generators of excluded prime
  ideals, or just underlying rational primes.
* For each model chart: the recipe for the graph on field points
  (source patch to model chart), and the equations of the target,
  in chart coordinates. We only need equations for the *support*.

Concretely for model chart `U` use, on the given source patch, equations
for the graph into the generic fibre of `U`; a one-clause recipe (auxiliary
variables: coordinates in `U`) directly handles graph equations. Local
chart presentations can likewise use polynomial formulas with
auxiliary variables. We must cover all source points mapping into
`U`: if only a map into a different chart is presented at such a point,
include target chart transitions to `U`.

All polynomials are coded using the primitive element α of k.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

namespace ContactCode

/-- Data covering exclusions: at each excluded place some guard
is nonzero but not a local unit. -/
def Omits (C : ContactCode) (α : k) (S : Finset (FinPlace k)) : Prop :=
  ∀ v ∈ S, ∃ g ∈ C.guards, g.eval α ≠ 0 ∧ v.abv (g.eval α) ≠ 1

end ContactCode

namespace ModelContact

/-- Contact input promise (model mode). Each listed piece represents
a model chart; represented charts cover the model. -/
structure Presented (m : ModelContact π D) (α : k) (p : Patch π)
    (C : ContactCode) : Prop where
  flag : C.projective = false
  omits : C.Omits α m.S
  chart : ∀ piece ∈ C.charts, ∃ q, m.ChartAt α p q piece
  cover : ∀ y : m.Y, ∃ piece ∈ C.charts, ∃ q, m.ChartAt α p q piece ∧ y ∈ q.U

end ModelContact

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ContactTest
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary contact test

A positive test requires every nonzero guard to evaluate to a unit.
The guards may exclude more places than the specified finite set.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

/-- Two directions for correctness of the contact test.
* At standard points, places of positive test are actual contacts.
* At valuation rings on extension fields F, if k maps into the ring,
  a point specializing into D triggers positive test.

In both cases, although we will test specialization in the target,
the *generic* (F-valued) point must lie on the source patch. -/
structure TestCorrect (π : X ⟶ Sp k) (D : Set X)
    (hit : ∀ {F : Type} [Field F] [NumberField F], X.pt F → FinPlace F → Prop)
    (α : k) (p : Patch π) (C : ContactCode) : Prop where
  std {F : Type} [Field F] [NumberField F]
    (x : X.pt F) (hx : x.support ∈ p.U) (w : FinPlace F) :
    C.Test ((π.pt x).toRingHom α) (p.coord x) (fun a => w.abv a ≤ 1) →
    hit x w
  val {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ p.U)
    (R : ValuationSubring F) (y : X.pt R)
    (hy : y.map R.subtype = x) (hD : y.support ∈ D) :
    C.Test ((π.pt x).toRingHom α) (p.coord x) (fun a => a ∈ R)

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Program
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

theorem partrec_switch {z : α → ℕ} (hz : Computable z)
    {f g : α → Part ℕ} (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun x => if z x = 0 then f x else g x) := by
  obtain ⟨c,hc⟩ := exists_ueval hf
  obtain ⟨d,hd⟩ := exists_ueval hg
  have h : Computable (fun x => (Nat.casesOn (z x) c (fun _ => d) : Code)) :=
    Computable.nat_casesOn hz (.const c) (.to₂ (.const d))
  refine (Code.eval_part.comp h .encode).of_eq ?_
  intro x
  cases z x <;> simp [hc, hd]

/-! ### Programs -/

namespace EProg

def lam (e : EProg) : EProg :=
  let h := (e.partrec.comp (Computable.list_cons.comp .snd .fst)).to₂
  ⟨fun s => Part.some (closureCode h s), computable_closureCode h⟩

theorem call_lam (e : EProg) (s : EEnv) (n : ℕ) :
    callE (e.lam.run s) n = e.run (n :: s) := by
  simp [lam, run, callE_some, closureCode_spec]

/-- Choose `f` on true (1), `g` on false (0). -/
def branch (e f g : EProg) : EProg :=
  ⟨fun s => (e.run s).bind fun n => if n = 0 then g.run s else f.run s,
   e.partrec.bind (partrec_switch .snd (g.partrec.comp .fst) (f.partrec.comp .fst)).to₂⟩

end EProg

/-! ### Rules -/

open EProg

theorem Runs.wrap {s} {e} {A} (h : Solves A (EProg.run e s)) : Runs s e A := h

theorem Runs.can {s} {e} {A} (h : Runs s e A) : Can A := ⟨_, h.unwrap⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem solveArrow (s : EEnv) (e : EProg) (A B : ETask)
    (h : ∀ t, Runs (envMore s t) here A → Solves B (e.run (envMore s t))) :
    Solves ((OAI.NumberTheory.Transcendence.Effective.eArrow A B)) (e.lam.run s) := by
  intro x hx
  rw [call_lam]
  apply h x.num
  change Solves A (ueval x.num 0)
  exact x.spec.symm ▸ hx


theorem getE_true {p : Prop} (hp : p) : getE p = getE (1 : ℕ) := by
  classical
  change (if p then getE (1 : ℕ) else getE (0 : ℕ)) = _
  simp [hp]

theorem getE_false {p : Prop} (hp : ¬ p) : getE p = getE (0 : ℕ) := by
  classical
  change (if p then getE (1 : ℕ) else getE (0 : ℕ)) = _
  simp [hp]

theorem solveCases (s : EEnv) (e f g : EProg) (p : Prop) (A : ETask)
    (test : Solves (getE p) (e.run s))
    (pos : p → Solves A (f.run s)) (neg : ¬ p → Solves A (g.run s)) :
    Solves A ((branch e f g).run s) := by
  change Solves A ((e.run s).bind fun n => if n = 0 then g.run s else f.run s)
  by_cases hp : p
  · rw [getE_true hp] at test
    rw [show e.run s = Part.some 1 from test]
    simpa using pos hp
  · rw [getE_false hp] at test
    rw [show e.run s = Part.some 0 from test]
    simpa using neg hp

/-! ### Recursion -/


/-! ### I/O -/

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Steps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The eff tactics: synthesis steps

Expression builders for basic steps, shared between automatic search and
manual tactics.

An Evidence consists of a program e and a proof that it solves the task A
at environment s, i.e. `Solves A (e.run s)`. We can manipulate this pair as
a unit.

For manual tactics we also have an interface to Lean goals: these are of
type `Runs s e A` (a wrapper), with e a metavariable in the uniformity
context. That is, all program holes are created in a common outer context;
later when a tactic produces a program to assign to a hole, it must make
sense in that outer context.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective.Tactic

/-! ### Builder lemmas -/

open EProg

universe u

theorem liftEv (s : EEnv) (t : EToken) (e : EProg) (A : ETask)
    (h : Solves A (e.run s)) : Solves A (e.lift.run (envMore s t)) :=
  h

theorem applyEv (s : EEnv) (e f : EProg) (A B : ETask)
    (he : Solves (A ⟶ₑ B) (e.run s)) (hf : Solves A (f.run s)) :
    Solves B ((e.app f).run s) :=
  he (f.arg s) hf

/-! ### Expression builders -/

open Lean Meta


end OAI.NumberTheory.Transcendence.Effective.Tactic

/-! # Individual steps for eff manual proofs -/
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Logic -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_dite :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE ((p → α) → (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (p → α) (fun (x : p → α) ↦ (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun p (fun (a : p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof p) fun (x : p) ↦ inst) fun (x : p → α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (Not p → α) (fun (y : Not p → α) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Not p) (fun (a : Not p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (Not p)) fun (x : Not p) ↦ inst) fun (x : Not p → α) ↦ inst) fun (x : p → α) (y : Not p → α) ↦ @dite α p inst_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h))) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy))))) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE ((p → α) → (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun
    (p → α) (fun (x : p → α) ↦ (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun p (fun (a : p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof p) fun (x : p) ↦ inst) fun (x : p → α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (Not p → α) (fun (y : Not p → α) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Not p) (fun (a : Not p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (Not p)) fun (x : Not p) ↦ inst) fun (x : Not p → α) ↦ inst) fun (x : p → α) (y : Not p → α) ↦ @dite α p inst_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy))))) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE ((p → α) → (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (p → α) (fun (x : p → α) ↦ (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun p (fun (a : p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof p) fun (x : p) ↦ inst) fun (x : p → α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (Not p → α) (fun (y : Not p → α) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Not p) (fun (a : Not p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (Not p)) fun (x : Not p) ↦ inst) fun (x : Not p → α) ↦ inst) fun (x : p → α) (y : Not p → α) ↦ @dite α p inst_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h)) fun (α : Type u) [h : OAI.NumberTheory.Transcendence.Effective.ERep α] (p : Prop) [h_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift
    (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy)))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE ((p → α) → (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (p → α) (fun (x : p → α) ↦ (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun p (fun (a : p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof p) fun (x : p) ↦ h) fun (x : p → α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (Not p → α) (fun (y : Not p → α) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Not p) (fun (a : Not p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (Not p)) fun (x : Not p) ↦ h) fun (x : Not p → α) ↦ h) fun (x : p → α) (y : Not p → α) ↦ @dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (h_2 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here
    (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p)) (x : p → α) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy))) (@OAI.NumberTheory.Transcendence.Effective.getE (p → α) (@OAI.NumberTheory.Transcendence.Effective.repFun p (fun (a : p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof p) fun (x : p) ↦ h) x) (@OAI.NumberTheory.Transcendence.Effective.getE ((Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Not p → α) (fun (y : Not p → α) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Not p) (fun (a : Not p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (Not p)) fun (x : Not p) ↦ h) fun (x : Not p → α) ↦ h) fun (y : Not p → α) ↦ @dite α p h_1 (fun (h : p) ↦ x h) fun
    (h : Not p) ↦ y h) fun (token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (p → α) (@OAI.NumberTheory.Transcendence.Effective.repFun p (fun (a : p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof p) fun (x : p) ↦ h) x)) (y : Not p → α) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy)) (@OAI.NumberTheory.Transcendence.Effective.getE (Not p → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Not p) (fun
    (a : Not p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (Not p)) fun (x : Not p) ↦ h) y) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h)) fun (token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm_1 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Not p → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Not p) (fun (a : Not p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (Not p)) fun (x : Not p) ↦ h) y)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy)
    (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy)) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy)) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h)) (OAI.NumberTheory.Transcendence.Effective.solveCases (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2)
    (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy) p (@OAI.NumberTheory.Transcendence.Effective.getE α h (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h)) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift
    (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) h_2))))) (fun (h_3 : p) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2)
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h)) (@Eq.mpr (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h))) (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (x h_3))) (@id (@Eq Prop (OAI.NumberTheory.Transcendence.Effective.Runs
    (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h))) (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (x h_3)))) (@congrArg α Prop (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h) (x h_3) (fun (_a : α) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h _a)) (@dif_pos p h_1 h_3 α (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (x h_3)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.dummy (@OAI.NumberTheory.Transcendence.Effective.getE p (OAI.NumberTheory.Transcendence.Effective.repProof p) h_3) (@OAI.NumberTheory.Transcendence.Effective.getE α h (x h_3)) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore
    (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (p → α) (@OAI.NumberTheory.Transcendence.Effective.repFun p (fun (a : p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof p) fun (x : p) ↦ h) x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (p → α) (@OAI.NumberTheory.Transcendence.Effective.repFun p (fun (a : p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof p) fun (x : p) ↦ h) x) algorithm) h_3) True.intro)))) fun (h_3 : Not p) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h)) (@Eq.mpr (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore
    (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h))) (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (y h_3))) (@id (@Eq Prop (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h))) (OAI.NumberTheory.Transcendence.Effective.Runs
    (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h (y h_3)))) (@congrArg α Prop (@dite α p h_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h) (y h_3) (fun (_a : α) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy) (@OAI.NumberTheory.Transcendence.Effective.getE α h _a)) (@dif_neg p h_1 h_3 α (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.app OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy)
    (@OAI.NumberTheory.Transcendence.Effective.getE α h (y h_3)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here OAI.NumberTheory.Transcendence.Effective.EProg.dummy (@OAI.NumberTheory.Transcendence.Effective.getE (Not p) (OAI.NumberTheory.Transcendence.Effective.repProof (Not p)) h_3) (@OAI.NumberTheory.Transcendence.Effective.getE α h (y h_3)) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Not p → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Not p) (fun (a : Not p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (Not p)) fun (x : Not p) ↦ h) y) algorithm_1 h_3) True.intro)))))))

/-! ### Bool -/

/-! ### Prod -/

universe z

/-! ### Sigma -/

/-! ### Subtype -/

/-! ### Trivial types -/

/-! ### Function combinators, casts -/

end OAI.NumberTheory.Transcendence.Effective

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
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_DataOps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

@[reducible] noncomputable def ec78738_21225_1_191 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_160 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_193 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_162 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_199 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (j : Fin n) ↦ @Fin.val n j

@[reducible] noncomputable def ec78738_21225_1_200 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_47 n j

@[reducible] noncomputable def ec78738_21225_1_201 :
    (n : Nat) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (j : Fin n) ↦ @Fin.succ n j

@[reducible] noncomputable def ec78738_21225_1_202 :
    (n : Nat) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (j : Fin n) ↦ @Fin.castSucc n j

@[reducible] noncomputable def ec78738_21225_1_203 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_179 token token_1 token_2

@[reducible] noncomputable def ec78738_21225_1_204 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (j : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (ec78738_21225_1_202 n j)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (j : Fin n) ↦ h (ec78738_21225_1_202 n j)

@[reducible] noncomputable def ec78738_21225_1_205 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → (j : Fin n) → [OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (ec78738_21225_1_201 n j))] → P (ec78738_21225_1_201 n j) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (j : Fin n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u + 1} (P (ec78738_21225_1_201 n j))

@[reducible] noncomputable def ec78738_21225_1_207 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (s : (i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) ↦ ec78738_21225_1_189.{u} n P h s

@[reducible] noncomputable def ec78738_21225_1_211 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_51 n (ec78738_21225_1_202 n j)

@[reducible] noncomputable def ec78738_21225_1_212 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_193 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_214 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_191 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_215 :
    (n : Nat) → Fin n → Fin (ec78738_21225_1_40 n) → Prop :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_45 n (ec78738_21225_1_201 n j)

@[reducible] noncomputable def ec78738_21225_1_216 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (j : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n j)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (j : Fin n) ↦ ec78738_21225_1_181.{u} n P h j

@[reducible] noncomputable def ec78738_21225_1_218 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_182 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_219 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_42 n (ec78738_21225_1_201 n j)

@[reducible] noncomputable def ec78738_21225_1_223 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (j : Fin n) → P (ec78738_21225_1_201 n j) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (j : Fin n) ↦ @ec78738_21225_1_205.{u} n P j (h (ec78738_21225_1_201 n j))

@[reducible] noncomputable def ec78738_21225_1_224 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (j : Fin n) → P (ec78738_21225_1_202 n j) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (j : Fin n) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u + 1} (P (ec78738_21225_1_202 n j)) (ec78738_21225_1_204.{u} n P h j)

@[reducible] noncomputable def ec78738_21225_1_229 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_211 n j

@[reducible] noncomputable def ec78738_21225_1_230 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_199 n j

@[reducible] noncomputable def ec78738_21225_1_231 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_200 n j

@[reducible] noncomputable def ec78738_21225_1_232 :
    (n : Nat) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_201 n j

@[reducible] noncomputable def ec78738_21225_1_233 :
    (n : Nat) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_202 n j

@[reducible] noncomputable def ec78738_21225_1_234 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_203 token token_1 token_2

@[reducible] noncomputable def ec78738_21225_1_237 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (s : (i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) ↦ ec78738_21225_1_207.{u} n P h s

@[reducible] noncomputable def ec78738_21225_1_238 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (j : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n j)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (j : Fin n) ↦ ec78738_21225_1_216.{u} n P h j

@[reducible] noncomputable def ec78738_21225_1_242 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_21225_1_218 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_21225_1_244 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (j : Fin n) → P (ec78738_21225_1_201 n j) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (j : Fin n) ↦ ec78738_21225_1_223.{u} n P h j

@[reducible] noncomputable def ec78738_21225_1_253 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_231 n j

@[reducible] noncomputable def ec78738_21225_1_254 :
    (n : Nat) → Fin n → Nat :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_230 n j

@[reducible] noncomputable def ec78738_21225_1_255 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_229 n j

@[reducible] noncomputable def ec78738_21225_1_256 :
    (n : Nat) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (j : Fin n) ↦ ec78738_21225_1_233 n j

@[reducible] noncomputable def ec78738_21225_1_257 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (j : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n j)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (j : Fin n) ↦ ec78738_21225_1_238.{u} n P h j

@[reducible] noncomputable def ec78738_21225_1_258 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (s : (i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) ↦ ec78738_21225_1_237.{u} n P h s

@[reducible] noncomputable def ec78738_21225_1_264 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (j : Fin n) → P (ec78738_21225_1_201 n j) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (j : Fin n) ↦ ec78738_21225_1_244.{u} n P h j

@[reducible] noncomputable def ec78738_21225_1_273 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → ((i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (s : (i : Fin n) → P (@Fin.castSucc n i) → P (@Fin.succ n i)) ↦ ec78738_21225_1_258.{u} n P h s

@[reducible] noncomputable def ec78738_21225_1_274 :
    (n : Nat) → (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) → ((i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (j : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P (@Fin.succ n j)) :=
  fun (n : Nat) (P : Fin (ec78738_21225_1_13 n ec78738_21225_1_7) → Type u) (h : (i : Fin (ec78738_21225_1_13 n ec78738_21225_1_7)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (j : Fin n) ↦ ec78738_21225_1_257.{u} n P h j

@[reducible] noncomputable def ec78738_22561_1_0 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec78738_22561_1_1 :
    Prop → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Prop OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec78738_22561_1_2 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec78738_22561_1_0

@[reducible] noncomputable def ec78738_22561_1_3 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec78738_22561_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec78738_22561_1_2

@[reducible] noncomputable def ec78738_22561_1_5 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec78738_22561_1_2

@[reducible] noncomputable def ec78738_22561_1_7 :
    Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)

@[reducible] noncomputable def ec78738_22561_1_8 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Nat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{0} (Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin n)

@[reducible] noncomputable def ec78738_22561_1_12 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Nat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin n → Fin n → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Fin n) (fun (i : Fin n) ↦ Fin n → Prop) (OAI.NumberTheory.Transcendence.Effective.repFin n) fun (x : Fin n) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Fin n) (fun (j : Fin n) ↦ Prop) (OAI.NumberTheory.Transcendence.Effective.repFin n) fun (x : Fin n) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (i j : Fin n) ↦ @LT.lt.{0} (Fin n) (@instLTFin n) i j

@[reducible] noncomputable def ec78738_22561_1_16 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} α fun (y : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@Eq.{1} α x y) fun (h : @Eq.{1} α x y) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 2} ((z : α) → @Eq.{1} α x z → Type u) fun (motive : (z : α) → @Eq.{1} α x z → Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 1} ((z : α) → (e : @Eq.{1} α x z) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (motive z e)) fun [inst : (z : α) → (e : @Eq.{1} α x z) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (motive z e)] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{u + 1} (motive x (@Eq.refl.{1} α x)) (inst x (@Eq.refl.{1} α x)) fun (z : motive x (@Eq.refl.{1} α x)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u + 1} (motive y h) (inst y h) (@Eq.rec.{u + 1, 1} α x motive z y h)

@[reducible] noncomputable def ec78738_22561_1_20 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 2} (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec78738_22561_1_1 p) (@OAI.NumberTheory.Transcendence.Effective.getE.{u + 1} ((p → α) → (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u + 1, u} (p → α) (fun (x : p → α) ↦ (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{0, u} p (fun (a : p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof p) fun (x : p) ↦ inst) fun (x : p → α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u + 1, u} (Not p → α) (fun (y : Not p → α) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{0, u} (Not p) (fun (a : Not p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (Not p)) fun (x : Not p) ↦ inst) fun (x : Not p → α) ↦ inst) fun (x : p → α) (y : Not p → α) ↦ @dite.{u + 1} α p inst_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h)

@[reducible] noncomputable def ec78738_22561_1_23 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec78738_22561_1_20.{u} OAI.NumberTheory.Transcendence.Effective.can_dite.{u}

@[reducible] noncomputable def ec78738_22561_1_25 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec78738_22561_1_23.{u}

@[reducible] noncomputable def ec78738_22561_1_28 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Nat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → @Ne.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) i (Fin.last n) → Fin n) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (fun (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ @Ne.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) i (Fin.last n) → Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin (ec78738_22561_1_7 n ec78738_22561_1_3)) fun (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{0, 0} (@Ne.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) x (Fin.last n)) (fun (h : @Ne.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) x (Fin.last n)) ↦ Fin n) (OAI.NumberTheory.Transcendence.Effective.repProof (@Ne.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) x (Fin.last n))) fun (x : @Ne.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) x (Fin.last n)) ↦ OAI.NumberTheory.Transcendence.Effective.repFin n) (@Fin.castPred n)

@[reducible] noncomputable def ec78738_22561_1_44 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Nat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 2} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) fun (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u + 1} ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) fun [inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u + 1} ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P i → ((j : Fin n) → P (@Fin.succAbove n i j)) → (j : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P j) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, u} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (fun (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ P i → ((j : Fin n) → P (@Fin.succAbove n i j)) → (j : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P j) (OAI.NumberTheory.Transcendence.Effective.repFin (ec78738_22561_1_7 n ec78738_22561_1_3)) fun (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u + 1, u} (P x) (fun (x_1 : P x) ↦ ((j : Fin n) → P (@Fin.succAbove n x j)) → (j : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P j) (inst x) fun (x_1 : P x) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u + 1, u} ((j : Fin n) → P (@Fin.succAbove n x j)) (fun (p : (j : Fin n) → P (@Fin.succAbove n x j)) ↦ (j : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P j) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, u} (Fin n) (fun (j : Fin n) ↦ P (@Fin.succAbove n x j)) (OAI.NumberTheory.Transcendence.Effective.repFin n) fun (x_2 : Fin n) ↦ inst (@Fin.succAbove n x x_2)) fun (x : (j : Fin n) → P (@Fin.succAbove n x j)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, u} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) P (OAI.NumberTheory.Transcendence.Effective.repFin (ec78738_22561_1_7 n ec78738_22561_1_3)) inst) fun (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x : P i) (p : (j : Fin n) → P (@Fin.succAbove n i j)) (j : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ @dite.{u + 1} (P j) (@Eq.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) j i) (instDecidableEqFin (ec78738_22561_1_7 n ec78738_22561_1_3) j i) (fun (hj : @Eq.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) j i) ↦ @Eq.rec.{u + 1, 1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) i (fun (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : @Eq.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) i x) ↦ P x) x j (@Fin.succAboveCases._proof_1 n i j hj)) fun (hj : Not (@Eq.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) j i)) ↦ @dite.{u + 1} (P j) (@LT.lt.{0} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (@instLTFin (ec78738_22561_1_7 n ec78738_22561_1_3)) j i) (@Fin.decLt (ec78738_22561_1_7 n ec78738_22561_1_3) j i) (fun (hlt : @LT.lt.{0} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (@instLTFin (ec78738_22561_1_7 n ec78738_22561_1_3)) j i) ↦ @Eq.rec.{u + 1, 1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (@Fin.succAbove n i (@Fin.castPred n j (@Fin.succAboveCases._proof_2 n i j hlt))) (fun (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (h : @Eq.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (@Fin.succAbove n i (@Fin.castPred n j (@Fin.succAboveCases._proof_2 n i j hlt))) x) ↦ P x) (p (@Fin.castPred n j (@Fin.succAboveCases._proof_2 n i j hlt))) j (@Fin.succAbove_castPred_of_lt n i j hlt)) fun (hlt : Not (@LT.lt.{0} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (@instLTFin (ec78738_22561_1_7 n ec78738_22561_1_3)) j i)) ↦ @Eq.rec.{u + 1, 1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (@Fin.succAbove n i (@Fin.pred n j (@Fin.succAboveCases._proof_3 n i j hj hlt))) (fun (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (h : @Eq.{1} (Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (@Fin.succAbove n i (@Fin.pred n j (@Fin.succAboveCases._proof_3 n i j hj hlt))) x) ↦ P x) (p (@Fin.pred n j (@Fin.succAboveCases._proof_3 n i j hj hlt))) j (@Fin.succAboveCases._proof_4 n i j hj hlt)

@[reducible] noncomputable def ec78738_22561_1_52 :
    Nat → Nat :=
  fun (n : Nat) ↦ ec78738_22561_1_7 n ec78738_22561_1_3

@[reducible] noncomputable def ec78738_22561_1_53 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ @Fin.succAbove n x

@[reducible] noncomputable def ec78738_22561_1_56 :
    (n : Nat) → {β : Fin n → Type u} → [OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin n)] → [(x : Fin n) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} ((x : Fin n) → β x) :=
  fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, u} (Fin n)

@[reducible] noncomputable def ec78738_22561_1_60 :
    (n : Nat) → DecidableEq.{1} (Fin (ec78738_22561_1_52 n)) :=
  fun (n : Nat) ↦ instDecidableEqFin (ec78738_22561_1_52 n)

@[reducible] noncomputable def ec78738_22561_1_61 :
    (n : Nat) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec78738_22561_1_52 n)) :=
  fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repFin (ec78738_22561_1_52 n)

@[reducible] noncomputable def ec78738_22561_1_62 :
    (n : Nat) → (a b : Fin (ec78738_22561_1_52 n)) → Decidable (@LT.lt.{0} (Fin (ec78738_22561_1_52 n)) (@instLTFin (ec78738_22561_1_52 n)) a b) :=
  fun (n : Nat) ↦ @Fin.decLt (ec78738_22561_1_52 n)

@[reducible] noncomputable def ec78738_22561_1_64 :
    (n : Nat) → Fin n → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin n)

@[reducible] noncomputable def ec78738_22561_1_65 :
    (n : Nat) → {a : Fin (ec78738_22561_1_52 n)} → {motive : (a_1 : Fin (ec78738_22561_1_52 n)) → @Eq.{1} (Fin (ec78738_22561_1_52 n)) a a_1 → Type u} → motive a (@Eq.refl.{1} (Fin (ec78738_22561_1_52 n)) a) → {a_1 : Fin (ec78738_22561_1_52 n)} → (t : @Eq.{1} (Fin (ec78738_22561_1_52 n)) a a_1) → motive a_1 t :=
  fun (n : Nat) ↦ @Eq.rec.{u + 1, 1} (Fin (ec78738_22561_1_52 n))

@[reducible] noncomputable def ec78738_22561_1_66 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) ↦ @Eq.{1} (Fin (ec78738_22561_1_52 n))

@[reducible] noncomputable def ec78738_22561_1_67 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u + 1} (P x) (inst x)

@[reducible] noncomputable def ec78738_22561_1_69 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin (ec78738_22561_1_52 n)) (ec78738_22561_1_61 n)

@[reducible] noncomputable def ec78738_22561_1_70 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) ↦ @LT.lt.{0} (Fin (ec78738_22561_1_52 n)) (@instLTFin (ec78738_22561_1_52 n))

@[reducible] noncomputable def ec78738_22561_1_71 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_69 n x

@[reducible] noncomputable def ec78738_22561_1_72 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} ((x : Fin (ec78738_22561_1_52 n)) → P x) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, u} (Fin (ec78738_22561_1_52 n)) P (ec78738_22561_1_61 n) inst

@[reducible] noncomputable def ec78738_22561_1_73 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (z : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x z → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P z) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (z : Fin (ec78738_22561_1_52 n)) (e : ec78738_22561_1_66 n x z) ↦ inst z

@[reducible] noncomputable def ec78738_22561_1_74 :
    (n : Nat) → (Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x x_1 → Type u :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) (x_2 : ec78738_22561_1_66 n x x_1) ↦ P x_1

@[reducible] noncomputable def ec78738_22561_1_75 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ec78738_22561_1_74.{u} n P x x (@Eq.refl.{1} (Fin (ec78738_22561_1_52 n)) x) → {a : Fin (ec78738_22561_1_52 n)} → (t : @Eq.{1} (Fin (ec78738_22561_1_52 n)) x a) → ec78738_22561_1_74.{u} n P x a t :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ @ec78738_22561_1_65.{u} n x (ec78738_22561_1_74.{u} n P x)

@[reducible] noncomputable def ec78738_22561_1_76 :
    (n : Nat) → (Fin (ec78738_22561_1_52 n) → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin (ec78738_22561_1_52 n) → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Fin (ec78738_22561_1_52 n)) (fun (j : Fin (ec78738_22561_1_52 n)) ↦ Prop) (ec78738_22561_1_61 n) fun (x : Fin (ec78738_22561_1_52 n)) ↦ OAI.NumberTheory.Transcendence.Effective.repProp)

@[reducible] noncomputable def ec78738_22561_1_77 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ((j : Fin n) → P (ec78738_22561_1_53 n x j)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u + 1} ((j : Fin n) → P (ec78738_22561_1_53 n x j)) (@ec78738_22561_1_56.{u} n (fun (j : Fin n) ↦ P (ec78738_22561_1_53 n x j)) (OAI.NumberTheory.Transcendence.Effective.repFin n) fun (x_1 : Fin n) ↦ inst (ec78738_22561_1_53 n x x_1))

@[reducible] noncomputable def ec78738_22561_1_78 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (((j : Fin n) → P (@Fin.succAbove n x j)) → (j : Fin (ec78738_22561_1_52 n)) → P j) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u + 1, u} ((j : Fin n) → P (@Fin.succAbove n x j)) (fun (p : (j : Fin n) → P (@Fin.succAbove n x j)) ↦ (j : Fin (ec78738_22561_1_52 n)) → P j) (@ec78738_22561_1_56.{u} n (fun (j : Fin n) ↦ P (@Fin.succAbove n x j)) (OAI.NumberTheory.Transcendence.Effective.repFin n) fun (x_1 : Fin n) ↦ inst (@Fin.succAbove n x x_1)) fun (x : (j : Fin n) → P (@Fin.succAbove n x j)) ↦ ec78738_22561_1_72.{u} n P inst

@[reducible] noncomputable def ec78738_22561_1_79 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (j : Fin (ec78738_22561_1_52 n)) → (c : Prop) → [h : Decidable c] → (c → P j) → (Not c → P j) → P j :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (j : Fin (ec78738_22561_1_52 n)) ↦ @dite.{u + 1} (P j)

@[reducible] noncomputable def ec78738_22561_1_80 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (Fin.last n) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ @Fin.castPred n j

@[reducible] noncomputable def ec78738_22561_1_81 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ @Fin.pred n j

@[reducible] noncomputable def ec78738_22561_1_82 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_53 n x

@[reducible] noncomputable def ec78738_22561_1_85 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (Fin.last n) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_80 n j

@[reducible] noncomputable def ec78738_22561_1_86 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_81 n j

@[reducible] noncomputable def ec78738_22561_1_87 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_82 n x

@[reducible] noncomputable def ec78738_22561_1_94 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_71 n x

@[reducible] noncomputable def ec78738_22561_1_96 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_53 n x

@[reducible] noncomputable def ec78738_22561_1_97 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec78738_22561_1_104 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec78738_22561_1_97 token)

@[reducible] noncomputable def ec78738_22561_1_105 :
    (n : Nat) → (Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x x_1 → Type u :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_74.{u} n P x

@[reducible] noncomputable def ec78738_22561_1_106 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (z : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x z → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P z) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_73.{u} n P inst x

@[reducible] noncomputable def ec78738_22561_1_107 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P x → {a : Fin (ec78738_22561_1_52 n)} → (t : @Eq.{1} (Fin (ec78738_22561_1_52 n)) x a) → ec78738_22561_1_74.{u} n P x a t :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : P x) ↦ @ec78738_22561_1_75.{u} n P x x_1

@[reducible] noncomputable def ec78738_22561_1_108 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ((j : Fin n) → P (ec78738_22561_1_53 n x j)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_77.{u} n P inst x

@[reducible] noncomputable def ec78738_22561_1_109 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : P x) ↦ ec78738_22561_1_67.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_111 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (Fin.last n) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ @Fin.castPred n j

@[reducible] noncomputable def ec78738_22561_1_112 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (j : Fin (ec78738_22561_1_52 n)) → (c : Prop) → [h : Decidable c] → (c → P j) → (Not c → P j) → P j :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (j : Fin (ec78738_22561_1_52 n)) ↦ @dite.{u + 1} (P j)

@[reducible] noncomputable def ec78738_22561_1_113 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ @Fin.pred n j

@[reducible] noncomputable def ec78738_22561_1_114 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_96 n x

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PolynomialEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coverage and correctness of polynomial codes

Every number field admits a coded presentation using a primitive element.
For any such presentation, taking a root of the defining polynomial is
precisely choosing a structural map; the multivariate codes cover all
polynomials; and computing on codes agrees with the usual evaluation.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

variable {K F : Type} [Field K] [Field F]

namespace Coeff

open IntermediateField Polynomial

theorem map_eval (q : Coeff) (f : K →+* F) (α : K) :
    f (q.eval α) = q.eval (f α) := by
  induction q with
  | nil => rw [eval_nil, eval_nil, map_zero]
  | cons r q ih =>
    rw [eval_cons, eval_cons, map_add, map_mul, map_div₀, map_intCast, map_natCast, ih]

end Coeff

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ContactCode_Exclusions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Excluding finite places

A list containing a nonzero element of each excluded prime ideal suffices
to skip all the excluded places. One can use ideal generators or the
underlying rational primes. The test may also skip other places.
-/

section

open OAI.NumberTheory.Transcendence.Arith IsLocalRing

namespace OAI.NumberTheory.EffectiveVojta.ContactCode

variable {k : Type} [Field k] {F : Type} [Field F] {R : ValuationSubring F}

variable {C : ContactCode} {α : k} {f : k →+* F}

section std

variable [NumberField F] {w : FinPlace F} {a : F}

theorem unit_std : Unit (fun t => w.abv t ≤ 1) a ↔ w.abv a = 1 := by
  constructor
  · rintro ⟨hne, h, hi⟩
    rw [map_inv₀, inv_le_one₀ (w.abv.pos hne)] at hi
    exact h.antisymm hi
  · intro h
    exact ⟨w.abv.pos_iff.mp (by rw [h]; exact zero_lt_one), h.le, by simp [h]⟩

theorem maximal_std : Maximal (fun t => w.abv t ≤ 1) a ↔ w.abv a < 1 := by
  rw [Maximal, unit_std, lt_iff_le_and_ne]

theorem unit_fin : Unit (fun t => w.abv t ≤ 1) a ↔ w.valuation F a = 1 := by
  rw [unit_std]
  simpa [le_antisymm_iff] using and_congr (w.abv_le_iff a 1) (w.abv_le_iff 1 a)

theorem maximal_fin : Maximal (fun t => w.abv t ≤ 1) a ↔ w.valuation F a < 1 := by
  rw [maximal_std]
  simpa using not_congr (w.abv_le_iff 1 a)

/-- Passing all guards implies non-exclusion of the base place. -/
theorem Pass.std [NumberField k] {S : Finset (FinPlace k)}
    (h : C.Pass (f α) (fun t => w.abv t ≤ 1)) (he : C.Omits α S) :
    w.comap f ∉ S := by
  intro hw
  obtain ⟨g, hg, hne, hbad⟩ := he _ hw
  specialize h g hg
  rw [unit_std, ← Coeff.map_eval] at h
  rw [FinPlace.abv_comap] at hbad
  exact hbad (h.resolve_left ((map_ne_zero f).mpr hne))

end std

open scoped NumberField

end OAI.NumberTheory.EffectiveVojta.ContactCode
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebraic operations in many-sorted models

`M.N`, `M.Z`, `M.Q` and `M.R` are numerical sorts. Arithmetic operations
and relations on a sort are interpreted through tagged sections over the
standard contexts.

`M.ofNat` takes an internal natural number. The external cast constructs an
internal numeral from zero and successor before applying `M.ofNat`. Powers
with external natural exponents convert the exponent in the same way.
For an internal exponent use `M.pow`.
-/

section

noncomputable section

universe u

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

variable {C : Type u} (M : ManySortedModel C)

variable (A : Fam C)

variable {A}

variable (A)

instance instPowTyNatOfTy [∀ c, Pow (A c) ℕ] : Pow (M.ty A) ℕ :=
  ⟨fun x n => M.pow x n⟩

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Arithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic on the internal numerical sorts

`M.Basic` supplies an ordered semiring of internal naturals, an ordered ring of
internal integers and ordered fields of internal rationals and reals. It also
records logarithm and exponential laws. For an additional field sort `A`,
`M.FieldLaws A` supplies the field laws and `(M.oRat A).toAlgebra` gives the
algebra over the internal rationals.

For transfer to a standard context, express formulas using the basic operations
on the sorts. The bundled structures need not agree definitionally with the
standard ones. In particular, use `nsmul_eq_mul`, `M.ofInt_intCast` and
`M.ofRat_ratCast` to express external scalar operations internally.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C) (A : Fam C)

/-! ## Classes -/

export SemiringLaws (ofNat_injective ofNat_zero ofNat_one ofNat_add ofNat_mul)
export RingLaws (ofInt_injective ofInt_zero ofInt_one ofInt_add ofInt_mul ofInt_ofNat)
export FieldLaws (ofRat_zero ofRat_one ofRat_add ofRat_mul ofRat_ofNat ofRat_ofInt)
export OrderLaws (ofNat_le)
export Basic (ofInt_le ofRat_le ofNat_self ofInt_self ofRat_self)
export LogLaws (log_zero log_one log_mul log_div log_inv log_neg_eq_log log_pow' log_le_log
  log_nonneg log_nonpos log_pos log_le_sub_one_of_pos log_exp exp_log exp_zero exp_pos
  exp_add exp_neg exp_le_exp exp_one_lt_three)

/-! ## Installing algebraic structure -/

variable [M.Basic]

/-! ## Internal casts and towers -/

variable {A}

section
variable [∀ c, CommSemiring (A c)] [∀ c, LinearOrder (A c)] [M.OrderLaws A]

variable [M.SemiringLaws A]

theorem ofNat_nonneg (x) : (0 : M.ty A) ≤ M.ofNat x := by
  rw [← M.ofNat_zero, M.ofNat_le]
  exact Basic.n_nonneg x

end

/-! ## Standard naturals -/

/-! ## Logarithms -/

theorem log_pow (x : M.R) (n : ℕ) : M.log (x ^ n) = n * M.log x := by
  change M.log (M.pow x (n : M.N)) = _
  rw [M.log_pow', M.ofNat_natCast]

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ProofSearchAlgorithms
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

/-- Query and answer types for the proof search subroutine. -/
abbrev Query := (Coeff × List (EqPatch × Packet)) × Params

def issue (u : Input) (m : Mode) : Query :=
  (u.1, (u.1.1.length * u.2.1, u.2.2), m)

attribute [local irreducible] Partrec Primrec

abbrev Step := Query → ℕ → Option Answer

end Algorithm
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_UniqueLift
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points lifting over an open in the isomorphism locus -/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

theorem existsUnique_lift {X Y : Scheme.{0}} {f : Y ⟶ X} {U : X.Opens}
    (h : IsIso (f ∣_ U)) {R : Type} [CommRing R] [IsLocalRing R]
    (x : X.pt R) (hx : x.support ∈ U) :
    ∃! y : Y.pt R, f.pt y = x := by
  have hs : Set.range x.hom ⊆ OAI.NumberTheory.Vojta.Geometry.isoLocus f := by
    rintro _ ⟨z, rfl⟩
    exact OAI.NumberTheory.Vojta.Geometry.mem_isoLocus.mpr ⟨_, h, (x.specializes_support z).mem_open U.isOpen hx⟩
  obtain ⟨y, he, hu⟩ := OAI.NumberTheory.Vojta.Geometry.existsUnique_lift_of_range_subset_isoLocus x.hom hs
  exact ⟨⟨y⟩, Scheme.pt.ext he,
    fun z hz => Scheme.pt.ext (hu z.hom (congrArg Scheme.pt.hom hz))⟩

end OAI.NumberTheory.EffectiveVojta
end

section
-- module Solutions.OAIQ844VE.Transcendence_CurvePeriods_Approx_Form
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim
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

lemma growth (g : ι → A) {D : ℕ} (hdim : ringKrullDim A ≤ D) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ U : Submodule k A, Module.Finite k U ∧
      finrank k U ≤ C * (n+1)^D ∧
      ∀ t ≤ n, ∀ w : Fin t → ι, (∏ i, g (w i)) ∈ U := by
  obtain ⟨d,f,hf,hm⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨p,hp⟩ := Ideal.exists_maximal A
  let R := MvPolynomial (Fin d) k
  let : Algebra R A := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun _ ↦ (f.commutes _).symm
  have : Module.Finite R A := hm
  rw [(AffineDimension.dimension_of_normalization p d f hf
    (Algebra.IsIntegral.isIntegral (R := R))).2] at hdim
  have hd : d ≤ D := by exact_mod_cast hdim
  obtain ⟨r,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := A)
  have gen (x : A) : ∃ c : Fin r → R, ∑ i, c i • v i = x :=
    (Submodule.mem_span_range_iff_exists_fun R).mp (hv.symm ▸ Submodule.mem_top)
  obtain ⟨c,hc⟩ := gen 1
  choose a ha using fun i j ↦ gen (g i * v j)
  obtain ⟨b,hb⟩ := ((Set.finite_range fun i ↦ totalDegree (c i)).union
    (Set.finite_range fun t : ι × Fin r × Fin r ↦ totalDegree (a t.1 t.2.1 t.2.2))).bddAbove
  have repr (t) (w : Fin t → ι) : ∃ e : Fin r → R,
      ∑ i, e i • v i = ∏ i, g (w i) ∧ ∀ i, totalDegree (e i) ≤ b*(t+1) := by
    induction t with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.reduceAdd, mul_one]
      exact ⟨c,hc,fun i ↦ hb (Or.inl ⟨i,rfl⟩)⟩
    | succ t ih =>
      obtain ⟨e,he,hle⟩ := ih (fun i ↦ w i.succ)
      refine ⟨fun i ↦ ∑ j, e j * a (w 0) j i, ?_, fun i ↦ totalDegree_finsetSum_le fun j _ ↦ ?_⟩
      · rw [Fin.prod_univ_succ, ← he]
        dsimp only
        simp_rw [Finset.sum_smul (R := R), mul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.smul_sum, ha, ← mul_smul_comm, ← Finset.mul_sum]
      · rw [Nat.mul_add, mul_one]
        exact totalDegree_mul _ _ |>.trans <| add_le_add (hle _)
          (hb (Or.inr ⟨⟨w 0,j,i⟩,rfl⟩))
  refine ⟨r * (b+1)^d, fun n ↦ ?_⟩
  let U := restrictTotalDegree (Fin d) k (b*(n+1))
  let L : (Fin r → U) →ₗ[k] A := {
    toFun x := ∑ i, ((x i).val : R) • v i
    map_add' x y := by simp [add_smul, Finset.sum_add_distrib, R]
    map_smul' z x := by simp [smul_assoc, Finset.smul_sum, R]
  }
  refine ⟨L.range, inferInstance, L.finrank_range_le.trans ?_, fun t ht w ↦ ?_⟩
  · rw [finrank_pi_fintype, mul_assoc]
    simpa using Nat.mul_le_mul_left r (show finrank k U ≤ (b+1)^d * (n+1)^D from
      (finrank_box _ _).trans (calc
        _ ≤ ((b+1)*(n+1))^d := Nat.pow_le_pow_left (by rw [add_mul]; omega) _
        _ ≤ _ := by rw [mul_pow]; gcongr <;> omega))
  · obtain ⟨e,he,h⟩ := repr t w
    exact ⟨fun i ↦ ⟨e i,(mem_restrictTotalDegree _ _ _).mpr ((h i).trans (by gcongr))⟩,he⟩

end Growth

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Prelog
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pre-log structures

Root API for log differential forms. Multiplicative notation throughout.
`Prelog A` bundles a commutative monoid mapping to a given ring `A`.
`Prelog.IsLog` says units lift uniquely (no integrality assumptions implicit).
`Prelog.Hom P Q f` is a map over a given ring hom `f`; `.map` is the monoid map.

`PLRing`, `PLRing.Hom` are wrappers also bundling the ring component.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

namespace Prelog

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

def unitsMap (f : A →+* B) : Hom (units A) (units B) f :=
  ⟨Units.map f, fun _ => rfl⟩

end Prelog

namespace PLRing.Hom

variable {P : PLRing} {Q : PLRing} {R : PLRing}

lemma comp_assoc {S : PLRing} (τ : R.Hom S) (ψ : Q.Hom R) (φ : P.Hom Q) :
    (τ.comp ψ).comp φ = τ.comp (ψ.comp φ) := rfl

end PLRing.Hom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Assoc
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Associated log structure

`P.assoc` is initial among maps from `P` to log structures (also for maps
over varying rings). We give the explicit equation criterion
`assoc_eq` as well as a pushout elimination principle.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Prelog

open Function

variable {A B : Type*} [CommRing A] [CommRing B]
variable (P : Prelog A)
variable {N : Type*} [CommMonoid N]

lemma assoc_eq (m n : P.M) (u v : Aˣ) :
    P.toAssoc.map m * P.assoc_isLog.unit u = P.toAssoc.map n * P.assoc_isLog.unit v ↔
    ∃ x y, IsUnit (P.α x) ∧ IsUnit (P.α y) ∧ m*x = n*y ∧
      (u : A) * P.α y = (v : A) * P.α x := by
  rw [pair, pair]
  exact Con.eq _

section

instance instIsCancelMulMAssoc [IsCancelMul P.M] : IsCancelMul P.assoc.M := by
  suffices hc : ∀ x y z : P.assoc.M, x*z = y*z → x = y by
    exact {
      mul_right_cancel := by intro _ _ _ e; exact hc _ _ _ e
      mul_left_cancel := by intro z x y e; exact hc x y z ((mul_comm ..).trans (e.trans (mul_comm ..)))
    }
  intro x y z e
  obtain ⟨m,u,rfl⟩ := P.assoc_surj x
  obtain ⟨n,v,rfl⟩ := P.assoc_surj y
  obtain ⟨a,w,rfl⟩ := P.assoc_surj z
  rw [← mul_assoc, ← mul_assoc _ (P.toAssoc.map a)] at e
  replace e := ((Group.isUnit w).map P.assoc_isLog.unit).mul_left_inj.mp e
  rw [mul_right_comm, mul_right_comm _ (P.assoc_isLog.unit v), ← map_mul, ← map_mul] at e
  obtain ⟨x,y,h,k,s,t⟩ := (P.assoc_eq ..).mp e
  rw [mul_right_comm, mul_right_comm n, mul_left_inj] at s
  exact (P.assoc_eq ..).mpr ⟨x,y,h,k,s,t⟩

variable {P} {Q : Prelog B} {f : A →+* B}

lemma IsLog.bijective_toAssoc (h : P.IsLog) : Bijective P.toAssoc.map := by
  let φ := (Hom.id P).liftAssoc h
  have a : LeftInverse φ.map P.toAssoc.map := (Hom.id P).liftAssoc_toAssoc _
  have b : P.toAssoc.comp φ = Hom.id P.assoc :=
    Hom.assoc_ext P.assoc_isLog (by simp [φ])
  have c : RightInverse φ.map P.toAssoc.map := fun x =>
    congrArg (fun ψ => Hom.map ψ x) b
  exact ⟨a.injective, c.surjective⟩

/-! ## Strict maps -/

namespace Hom

variable {C : Type*} [CommRing C] {R : Prelog C} {g : B →+* C}

namespace IsStrict

variable {φ : P.Hom Q f}

lemma of_comp {ψ : Q.Hom R g} (k : (ψ.comp φ).IsStrict) (h : φ.IsStrict) :
    ψ.IsStrict := by
  let τ := (Q.push g).toAssoc.comp (Q.pushHom g)
  let u := k.desc (assoc_isLog _) (RingHom.id C) (τ.comp φ)
  refine criterion u ?_ ?_
  · have v : u.comp ψ = τ :=
      h.ext (assoc_isLog _) (k.desc_apply _ _ _)
    intro m
    exact congrArg (fun y => Hom.map y m) v
  · intro r s e
    exact k.ext (assoc_isLog _) (fun _ => e _)

lemma iff_lift_bijective (hq : Q.IsLog) :
    φ.IsStrict ↔ Bijective (φ.push.liftAssoc hq).map := by
  have e : φ.push.assoc = Q.toAssoc.comp (φ.push.liftAssoc hq) :=
    assoc_ext (assoc_isLog _) (by simp)
  rw [IsStrict, e]
  exact hq.bijective_toAssoc.of_comp_iff' _

end IsStrict

end Hom

namespace Hom

lemma IsStrict.of_trivial (φ : P.Hom Q f)
    (hp : ∀ x, IsUnit (f (P.α x))) (hq : ∀ y, IsUnit (Q.α y)) : φ.IsStrict := by
  refine ⟨?_,?_⟩
  · intro x y e
    apply (assoc_isLog _).inj
    · obtain ⟨m,u,rfl⟩ := (P.push f).assoc_surj x
      rw [map_mul, α_toAssoc, IsLog.α_unit]
      exact (hp m).mul u.isUnit
    · simpa using congrArg Q.assoc.α e
  · intro y
    have hy : IsUnit (Q.assoc.α y) := by
      obtain ⟨n,v,rfl⟩ := Q.assoc_surj y
      rw [map_mul, α_toAssoc, IsLog.α_unit]
      exact (hq n).mul v.isUnit
    exact ⟨(assoc_isLog _).unit hy.unit, (Q.assoc_isLog.inj hy (by simp)).symm⟩

lemma IsStrict.eq (φ : P.Hom Q f) (hq : Q.IsLog) (h : φ.IsStrict)
    (m n : P.M) (u v : Bˣ) :
    φ.map m * hq.unit u = φ.map n * hq.unit v ↔
    ∃ x y, IsUnit (f (P.α x)) ∧ IsUnit (f (P.α y)) ∧ m*x = n*y ∧
      (u : B) * f (P.α y) = (v : B) * f (P.α x) := by
  have t := (P.push f).assoc_eq m n u v
  rw [← ((IsStrict.iff_lift_bijective hq).mp h).1.eq_iff] at t
  rw [map_mul, map_mul, liftAssoc_toAssoc, liftAssoc_toAssoc, map_unit _ _ hq,
    map_unit _ _ hq] at t
  exact t

/-- Strict local map between logs realizes contraction of the source
along the map on units. Explicit equality criterion. -/
lemma IsStrict.eq_local {φ : P.Hom Q f} (h : φ.IsStrict)
    (hp : P.IsLog) (hq : Q.IsLog) (loc : ∀ a, IsUnit (f a) → IsUnit a)
    (m n : P.M) (u v : Bˣ) :
    φ.map m * hq.unit u = φ.map n * hq.unit v ↔
    ∃ a : Aˣ, m = n * hp.unit a ∧ v = u * Units.map f a := by
  constructor
  · intro e
    obtain ⟨x,y,hx,hy,t,s⟩ := (h.eq _ hq ..).mp e
    let a := (loc _ hx).unit
    let b := (loc _ hy).unit
    have ax : hp.unit a = x := hp.unit_of ..
    have by' : hp.unit b = y := hp.unit_of ..
    refine ⟨b/a,?_,?_⟩
    · apply ((Group.isUnit a).map hp.unit).mul_left_inj.mp
      rw [mul_assoc n, ← map_mul, div_mul_cancel, ax, by']
      exact t
    · rw [map_div, ← mul_div_assoc]
      apply mul_right_cancel (b := Units.map f a)
      rw [div_mul_cancel]
      exact Units.ext s.symm
  · rintro ⟨a,rfl,rfl⟩
    rw [map_mul, map_unit _ _ hq, map_mul, mul_assoc,
      mul_comm (hq.unit u)]

end Hom

lemma unitsMap_strict (f : A →+* B) : (unitsMap f).IsStrict :=
  .of_trivial _ (fun x => x.isUnit.map f) (fun y => y.isUnit)

end

end OAI.NumberTheory.Transcendence.Prelog
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_Free
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx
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

variable {A : Type u} {B : Type*} [CommRing A] [CommRing B]

/-- Pre-log structure on the free commutative monoid. -/
abbrev free (z : ι → A) : Prelog A where
  M := FreeM ι
  α := FreeM.lift z

@[simp]
lemma free_α_gen (z : ι → A) (i : ι) : (free z).α (FreeM.gen i) = z i :=
  FreeM.lift_gen z i

variable {P : Prelog A} {Q : Prelog B}
variable {z : ι → A} {f : A →+* B}
def freeHom (x : ι → Q.M) (hx : ∀ i, Q.α (x i) = f (z i)) :
    (free z).Hom Q f where
  map := FreeM.lift x
  comm k := by
    induction k using FreeM.induction with
    | one => simp
    | gen i => simp [hx]
    | mul a b ha hb => simp [ha, hb]

@[simp]
lemma freeHom_gen (x : ι → Q.M) (hx : ∀ i, Q.α (x i) = f (z i)) (i : ι) :
    (freeHom x hx).map (FreeM.gen i) = x i :=
  FreeM.lift_gen _ _

/-- The chart determined by these log elements. -/
def freeChart (x : ι → P.M) : (free (P.α ∘ x)).Hom P (RingHom.id A) :=
  freeHom x (fun _ => rfl)

@[simp]
lemma freeChart_gen (x : ι → P.M) (i : ι) :
    (freeChart x).map (FreeM.gen i) = x i :=
  FreeM.lift_gen _ _

/-- The given log elements generate after logification, with no extra relations. -/
def IsFreeChart (P : Prelog A) (x : ι → P.M) : Prop := (freeChart x).IsStrict

namespace IsFreeChart

variable {x : ι → P.M} (h : P.IsFreeChart x)

lemma strict (h : P.IsFreeChart x) : (freeChart x).IsStrict := h

/-- Defining a morphism by specified values on the chart. -/
def desc (h : P.IsFreeChart x) (hq : Q.IsLog)
    (y : ι → Q.M) (hy : ∀ i, Q.α (y i) = f (P.α (x i))) :
    P.Hom Q f :=
  h.strict.desc hq f (freeHom y hy)
@[simp]
lemma desc_gen (hq : Q.IsLog)
    (y : ι → Q.M) (hy : ∀ i, Q.α (y i) = f (P.α (x i))) (i : ι) :
    (h.desc hq y hy).map (x i) = y i := by
  have e := h.strict.desc_apply hq f (freeHom y hy) (FreeM.gen i)
  rw [freeChart_gen, freeHom_gen] at e
  exact e

include h

lemma ext (hq : Q.IsLog) {φ ψ : P.Hom Q f}
    (hx : ∀ i, φ.map (x i) = ψ.map (x i)) :
    φ = ψ :=
  h.strict.ext hq (DFunLike.congr_fun
    (show φ.map.comp (freeChart x).map = ψ.map.comp (freeChart x).map from
      FreeM.hom_ext (by
        intro i
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, freeChart_gen, hx])))

omit h

lemma iff_strict (φ : (free z).Hom Q f)
    (y : ι → Q.M) (hy : ∀ i, φ.map (FreeM.gen i) = y i) :
    Q.IsFreeChart y ↔ φ.IsStrict := by
  let L : (free z).Hom (free (Q.α ∘ y)) f :=
    ⟨MonoidHom.id _, DFunLike.congr_fun
      (show (free (Q.α ∘ y)).α = f.toMonoidHom.comp (free z).α from
        FreeM.hom_ext fun i => by
          rw [free_α_gen, Function.comp_apply, ← hy, φ.comm]; rfl)⟩
  have e : (freeChart y).comp L = φ := Hom.ext (FreeM.hom_ext fun i =>
    (freeChart_gen _ _).trans (hy i).symm)
  rw [← e]
  have hl : L.IsStrict := .of_bijective Function.bijective_id
  exact ⟨fun a => a.strict.comp hl, fun a => a.of_comp hl⟩

lemma of_strict {φ : (free z).Hom Q f} (hφ : φ.IsStrict)
    (y : ι → Q.M) (hy : ∀ i, φ.map (FreeM.gen i) = y i) :
    Q.IsFreeChart y :=
  (iff_strict φ y hy).2 hφ

include h in
lemma map {φ : P.Hom Q f} (hφ : φ.IsStrict) :
    Q.IsFreeChart (φ.map ∘ x) :=
  of_strict (hφ.comp h.strict) _ fun _ => congrArg φ.map (freeChart_gen _ _)

/-- A simple sufficient condition, applicable for a sharp chart. -/
lemma of_bijective (hp : P.IsLog)
    (hb : Function.Bijective
      (fun t : FreeM ι × Aˣ => FreeM.lift x t.1 * hp.unit t.2)) :
    P.IsFreeChart x := by
  apply (Hom.IsStrict.iff_lift_bijective hp).mpr
  let R := (free (P.α ∘ x)).push (RingHom.id A)
  let s (t : FreeM ι × Aˣ) := R.toAssoc.map t.1 * R.assoc_isLog.unit t.2
  have hs : Function.Surjective s := by
    intro r
    obtain ⟨k, u, rfl⟩ := R.assoc_surj r
    exact ⟨(k, u), rfl⟩
  suffices hb' : Function.Bijective (((freeChart x).push.liftAssoc hp).map ∘ s) from
    (Function.Bijective.of_comp_iff _ ⟨hb'.1.of_comp, hs⟩).mp hb'
  convert hb using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  dsimp only [Function.comp_apply, s]
  rw [map_mul, Hom.liftAssoc_toAssoc, Hom.map_unit _ _ hp]
  rfl

variable {κ : Type*}

/-- Omitting unit generators. -/
lemma restrict (e : κ → ι) (he : Function.Injective e)
    (hu : ∀ i, i ∉ Set.range e → IsUnit (P.α (x i))) :
    P.IsFreeChart (x ∘ e) ↔ P.IsFreeChart x := by
  let z := P.α ∘ x
  let φ : (free (z ∘ e)).Hom (free z) (RingHom.id A) :=
    freeHom (FreeM.gen ∘ e) fun j => free_α_gen z _
  have φ_gen (j) : φ.map (FreeM.gen j) = FreeM.gen (e j) := freeHom_gen ..
  suffices hφ : φ.IsStrict by
    rw [iff_strict ((freeChart x).comp φ) (x ∘ e)
      (fun j => by rw [Hom.comp_map, MonoidHom.comp_apply, φ_gen, freeChart_gen]; rfl)]
    exact ⟨fun h => h.of_comp hφ, fun h => h.strict.comp hφ⟩
  let R := (free (z ∘ e)).push (RingHom.id A)
  let g (j : κ) := R.toAssoc.map (FreeM.gen j)
  have ex (i : ι) : ∃ y : R.assoc.M, R.assoc.α y = z i ∧ ∀ j, e j = i → y = g j := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      refine ⟨g j, (α_toAssoc ..).trans (free_α_gen _ _), fun j' h => congrArg g (he h).symm⟩
    · exact ⟨_, R.assoc_isLog.α_unit (hu i hi).unit, fun j h => (hi ⟨j, h⟩).elim⟩
  choose y hy hy' using ex
  let β : (free z).Hom R.assoc (RingHom.id A) := freeHom y hy
  refine .criterion β ?_ ?_
  · change ∀ m, (β.map.comp φ.map) m = R.toAssoc.map m
    refine DFunLike.congr_fun (FreeM.hom_ext fun j => ?_)
    rw [MonoidHom.comp_apply, φ_gen]
    exact (freeHom_gen ..).trans (hy' _ j rfl)
  · intro ψ τ h
    refine Hom.ext (FreeM.hom_ext fun i => ?_)
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [← φ_gen, h]
    · apply (assoc_isLog _).inj
      · rw [ψ.comm, free_α_gen]
        exact hu i hi
      · rw [ψ.comm, τ.comm]

end IsFreeChart

lemma Hom.IsStrict.isCancel_target {φ : P.Hom Q f} (h : φ.IsStrict)
    (hq : Q.IsLog) (hp : IsCancelMul P.M) :
    IsCancelMul Q.M := by
  have : IsCancelMul (P.push f).M := hp
  let e := MulEquiv.ofBijective _ ((iff_lift_bijective hq).mp h)
  exact Function.Injective.isCancelMul e.symm e.symm.injective (map_mul _)

lemma IsFreeChart.isCancel {x : ι → P.M} (h : P.IsFreeChart x) (hp : P.IsLog) :
    IsCancelMul P.M :=
  h.strict.isCancel_target hp (inferInstanceAs (IsCancelMul (FreeM ι)))

end OAI.NumberTheory.Transcendence.Prelog
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_Lift
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dlog _root_.OAI.NumberTheory.Transcendence.Diff.Allows.omegaMap_dx _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dlog _root_.OAI.NumberTheory.Transcendence.Diff.IsDeriv.lift_dx _root_.OAI.NumberTheory.Transcendence.Diff.dlog_one _root_.OAI.NumberTheory.Transcendence.Diff.dx_one _root_.OAI.NumberTheory.Transcendence.Diff.rel_dlog _root_.OAI.NumberTheory.Transcendence.Diff.rel_dx _root_.OAI.NumberTheory.Transcendence.Prelog.IsFreeChart.desc_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeChart_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeHom_gen _root_.OAI.NumberTheory.Transcendence.Prelog.free_α_gen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log infinitesimal coordinates

We use a concrete log smoothness criterion for crystalline cohomology.
A tuple consisting of elements and/or log elements forms coordinates if
any chosen lifts of them determine a unique lifting map. We test against
strict nil thickenings (kernel elementwise nilpotent;
note PD ideals in positive characteristic need not be nilpotent).

This file has basic compositional properties and sets up the log difference
operation: across such a thickening of integral log rings, two lifts of a
log element differ uniquely by multiplication by a unit reducing to 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace PLRing

universe w

/-- An element or a log element. -/
abbrev Term (P : PLRing) := P.A ⊕ P.M

namespace Hom

open Function
variable {P Q R T S : PLRing}

def term (f : P.Hom Q) : P.Term → Q.Term :=
  Sum.map f.ring f.map

@[simp] lemma term_inl (f : P.Hom Q) (x : P.A) : f.term (.inl x) = .inl (f.ring x) := rfl
@[simp] lemma term_inr (f : P.Hom Q) (m : P.M) : f.term (.inr m) = .inr (f.map m) := rfl

@[simp] lemma id_term (z : P.Term) : (id P).term z = z := by cases z <;> rfl
@[simp] lemma comp_term (g : Q.Hom R) (f : P.Hom Q) (z : P.Term) :
    (g.comp f).term z = g.term (f.term z) := by cases z <;> rfl

lemma ext_term {f g : P.Hom Q} (h : ∀ z, f.term z = g.term z) : f = g :=
  ext (RingHom.ext fun x => Sum.inl.inj (h (.inl x)))
    (MonoidHom.ext fun x => Sum.inr.inj (h (.inr x)))

lemma comp_eq {P' : PLRing} {f : P.Hom T} {g : T.Hom S}
    {f' : P.Hom P'} {g' : P'.Hom S}
    (h : g.comp f = g'.comp f') (z : P.Term) :
    g.term (f.term z) = g'.term (f'.term z) := by
  rw [← comp_term, h, comp_term]

/-- Strict infinitesimal thickening of integral log rings. -/
structure IsThick (i : T.Hom S) : Prop where
  tlog : T.log.IsLog
  slog : S.log.IsLog
  cancel : IsCancelMul T.M
  strict : i.log.IsStrict
  surj : Surjective i.ring
  nil (x : T.A) (hx : i.ring x = 0) : IsNilpotent x

variable {ι κ : Type*}

structure LiftsAgainst (f : P.Hom Q) (z : ι → Q.Term) (g : T.Hom S) : Prop where
  lift {a : P.Hom T} {b : Q.Hom S}
      (h : g.comp a = b.comp f)
      (t : ι → T.Term) (ht : ∀ i, g.term (t i) = b.term (z i)) :
      ∃ c : Q.Hom T, g.comp c = b ∧ c.comp f = a ∧ ∀ i, c.term (z i) = t i
  uniq {a b : Q.Hom T} (h : g.comp a = g.comp b)
      (k : a.comp f = b.comp f)
      (l : ∀ i, a.term (z i) = b.term (z i)) :
      a = b

/-- Log infinitesimal coordinates. -/
def IsCoord (f : P.Hom Q) (z : ι → Q.Term) : Prop :=
  ∀ ⦃T S : PLRing.{w, w}⦄ ⦃g : T.Hom S⦄, g.IsThick → f.LiftsAgainst z g

namespace IsThick

variable {i : T.Hom S}
variable (h : i.IsThick)
include h

lemma unit (a : T.A) (ha : IsUnit (i.ring a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := h.surj ↑(ha.unit⁻¹)
  have hn := h.nil (a * b-1) (by rw [map_sub, map_mul, hb, map_one, ha.mul_val_inv, sub_self])
  have hu := hn.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

lemma unitOneAdd (δ : RingHom.ker i.ring) : IsUnit (1 + δ.1) :=
  (h.nil _ δ.2).isUnit_one_add

/-- Unit in the log structure reducing to 1. -/
def twist (δ : RingHom.ker i.ring) : T.M := h.tlog.unit (h.unitOneAdd δ).unit

@[simp]
lemma α_twist (δ : RingHom.ker i.ring) : T.α (h.twist δ) = 1 + δ.1 :=
  h.tlog.α_unit _

lemma twist_ext (δ : RingHom.ker i.ring) {m : T.M}
    (hm : T.α m = 1 + δ.1) : m = h.twist δ := h.tlog.eq_unit hm

@[simp] lemma twist_zero : h.twist 0 = 1 := (h.twist_ext _ (by simp)).symm

@[simp] lemma map_twist (δ : RingHom.ker i.ring) : i.map (h.twist δ) = 1 :=
  (h.slog.inj (x := 1) (by simp) (by
    change S.α 1 = S.α _
    rw [i.comm, h.α_twist, map_add, RingHom.mem_ker.mp δ.2]
    simp)).symm

lemma twist_injective : Injective h.twist := by
  intro x y e
  have a := congrArg T.α e
  rw [h.α_twist, h.α_twist] at a
  exact Subtype.ext (add_left_cancel a)

lemma exists_twist {m n : T.M} (he : i.map m = i.map n) :
    ∃ δ, m = n * h.twist δ := by
  obtain ⟨a, ha, hu⟩ := (h.strict.eq_local h.tlog h.slog h.unit m n 1 1).mp
    (congrArg (· * _) he)
  rw [one_mul] at hu
  have hδ : a.val - 1 ∈ RingHom.ker i.ring := RingHom.mem_ker.mpr (by
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val hu.symm)
  refine ⟨⟨_, hδ⟩, ha.trans (congrArg (n * ·) (h.twist_ext _ ?_))⟩
  simp [PLRing.α]

/-- Modify one lifted coordinate. -/
def shift (z : T.Term) (δ : RingHom.ker i.ring) : T.Term :=
  Sum.map (· + δ) (· * h.twist δ) z

@[simp]
lemma shift_inl (a : T.A) (δ : RingHom.ker i.ring) :
    h.shift (.inl a) δ = .inl (a + δ) := rfl

@[simp]
lemma shift_inr (m : T.M) (δ : RingHom.ker i.ring) :
    h.shift (.inr m) δ = .inr (m * h.twist δ) := rfl

@[simp] lemma shift_zero (z : T.Term) : h.shift z 0 = z := by cases z <;> simp

@[simp]
lemma term_shift (z : T.Term) (δ : RingHom.ker i.ring) :
    i.term (h.shift z δ) = i.term z := by
  cases z <;> simp [RingHom.mem_ker.mp δ.2]

lemma shift_injective (z : T.Term) : Injective (h.shift z) := by
  have := h.cancel
  intro x y e
  cases z with
  | inl a => exact Subtype.ext (add_left_cancel (Sum.inl.inj e))
  | inr m => exact h.twist_injective (mul_left_cancel (Sum.inr.inj e))

lemma exists_shift {x y : T.Term} (he : i.term x = i.term y) : ∃ δ, x = h.shift y δ := by
  cases x <;> cases y <;> simp at he
  · rename_i a b
    exact ⟨⟨a-b, RingHom.mem_ker.mpr (by rw [map_sub, he, sub_self])⟩, by simp⟩
  · obtain ⟨δ, hδ⟩ := h.exists_twist he
    exact ⟨δ, congrArg Sum.inr hδ⟩

end IsThick

end Hom
end PLRing
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Diff
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Prelog.instIsCancelMulMAssoc
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.map_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.shift_inr _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.twist_zero _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.IsThick.α_twist _root_.OAI.NumberTheory.Transcendence.PLRing.Hom.term_inr _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict.desc_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.apply_inv _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_id _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.assoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.inv_apply _root_.OAI.NumberTheory.Transcendence.Prelog.Hom.liftAssoc_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.IsFreeChart.desc_gen _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_toAssoc _root_.OAI.NumberTheory.Transcendence.Prelog.assocLift_unit _root_.OAI.NumberTheory.Transcendence.Prelog.freeChart_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeHom_gen _root_.OAI.NumberTheory.Transcendence.Prelog.free_α_gen _root_.OAI.NumberTheory.Transcendence.Prelog.α_toAssoc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Presentations for modules of differential forms

`Diff P`, for `P : Prelog A`, specifies what sort of differential forms
we are considering. In addition to the standard Kähler and log relations,
it can require:

* vanishing of d on specified scalars, and dlog on specified monoid elements;
* specified chain rules in finitely many variables (admitting symmetric
  second derivatives).

These suffice for relative, analytic, and PD situations, retaining
a simple generators-and-relations description and enabling one construction
of the de Rham complex. The presentation need not be saturated.

`D.Omega` is the actual `A`-module. Its universal property, in semilinear form,
is `IsDeriv.lift` and `omega_ext`.
Functoriality: `D.Allows E φ` is the condition that a pre-log ring map
`φ` respects the relations (in the resulting module); it gives `.omegaMap`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

namespace Diff

variable {A : Type u} [CommRing A] {P : Prelog.{u,v} A}
variable {B C : Type*} [CommRing B] [CommRing C] {f : A →+* B}
variable {N : Type*} [AddCommGroup N] [Module B N]
variable (D : Diff P)

variable {D} {δ : A → N} {τ : P.M → N}
section

namespace IsDeriv

variable (h : D.IsDeriv f δ τ)

include h

lemma zero : δ 0 = 0 := by simpa using h.add 0 0

end IsDeriv

variable (D)

variable {Q : Prelog B} {R : Prelog C} {g : B →+* C}

variable {D} {E : Diff Q} {φ : P.Hom Q f} {F : Diff R} {ψ : Q.Hom R g}

/-! ## Basic presentations -/

lemma allows_constants {c : A → Prop} {l : P.M → Prop}
    (dx : ∀ x, c x → E.dx (f x) = 0)
    (dlog : ∀ x, l x → E.dlog (φ.map x) = 0) :
    (constants P c l).Allows E φ :=
  ⟨dx _, dlog _, False.elim⟩

lemma allows_rel (dx : ∀ x, F.dx (g (f x)) = 0)
    (dlog : ∀ x, F.dlog (ψ.map (φ.map x)) = 0) :
    (rel φ).Allows F ψ :=
  allows_constants (by rintro _ ⟨x,rfl⟩; exact dx _) (by rintro _ ⟨x,rfl⟩; exact dlog _)

end

end Diff

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_LiftSquare
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Prelog.IsFreeChart.desc_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeChart_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeHom_gen _root_.OAI.NumberTheory.Transcendence.Prelog.free_α_gen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Factoring log thickenings and changing infinitesimal coordinates

With a finite tuple of log coordinates known, to check that another finite tuple
works it suffices to test square-zero thickenings. Indeed against a general nil-kernel
test object one already has lifts by the first tuple; one just needs to adjust a finite
list of coordinates. The finitely many errors generate a nilpotent ideal.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PLRing.Hom

universe w

variable {P Q R : PLRing}

variable {ι κ : Type*} {f : P.Hom Q} {z : ι → Q.Term}


/-! ## Log deformation theory -/

open Module
variable {T S : PLRing}

/-- Logarithmic differential, relative to base. -/
def dTerm (f : P.Hom Q) : Q.Term → (Diff.rel f.log).Omega :=
  Sum.elim (Diff.rel f.log).dx (Diff.rel f.log).dlog

@[simp] lemma dTerm_inl (a : Q.A) :
    f.dTerm (.inl a) = (Diff.rel f.log).dx a := rfl

@[simp] lemma dTerm_inr (m : Q.M) :
    f.dTerm (.inr m) = (Diff.rel f.log).dlog m := rfl

@[simp] lemma dTerm_zero (x : P.Term) : f.dTerm (f.term x) = 0 := by
  cases x with
  | inl a => exact Diff.rel_dx _ _
  | inr m => exact Diff.rel_dlog _ _

namespace IsThick

variable {i : T.Hom S}
variable (h : i.IsThick) (sq : RingHom.ker i.ring ^ 2 = ⊥)
include sq

lemma prod_zero (x y : RingHom.ker i.ring) : x.1 * y.1 = 0 :=
  Ideal.mem_bot.mp (sq ▸ by rw [pow_two]; exact Ideal.mul_mem_mul x.2 y.2)

lemma twist_add (x y : RingHom.ker i.ring) :
    h.twist (x + y) = h.twist x * h.twist y := by
  symm
  apply h.twist_ext
  rw [map_mul, α_twist, α_twist, add_mul, one_mul, mul_add, mul_one, prod_zero sq, add_zero]
  simp [add_assoc, add_comm]

variable {a b : Q.Hom T}

lemma characterization (f : P.Hom Q) (a : Q.Hom T)
    (δ : Q.Term → RingHom.ker i.ring) :
    (∃ b : Q.Hom T, b.comp f = a.comp f ∧
      ∀ x, b.term x = h.shift (a.term x) (δ x)) ↔
    (Diff.rel f.log).IsDeriv a.ring (δ ∘ Sum.inl) (δ ∘ Sum.inr) := by
  let F (x : Q.A) : T.A := a.ring x + δ (.inl x)
  let G (m : Q.M) : T.M := a.map m * h.twist (δ (.inr m))
  have ad (x y : Q.A) : F (x + y) = F x + F y ↔
      δ (.inl (x + y)) = δ (.inl x) + δ (.inl y) := by
    dsimp only [F]
    rw [map_add, add_add_add_comm (a.ring x) ↑(δ (.inl x)),
      add_right_inj, Subtype.ext_iff]
    rfl
  have mul (x y : Q.A) : F (x * y) = F x * F y ↔
      δ (.inl (x * y)) = a.ring x • δ (.inl y) + a.ring y • δ (.inl x) := by
    dsimp only [F]
    rw [map_mul, add_mul, mul_add, mul_add, prod_zero sq, add_zero, add_assoc,
      mul_comm (δ (.inl x)).1, add_right_inj, Subtype.ext_iff]
    rfl
  have logMul (m n : Q.M) : G (m * n) = G m * G n ↔
      δ (.inr (m * n)) = δ (.inr m) + δ (.inr n) := by
    dsimp only [G]
    have := h.cancel
    rw [map_mul, mul_mul_mul_comm, mul_right_inj, ← twist_add h sq, h.twist_injective.eq_iff]
  have al (m : Q.M) : F (Q.α m) = T.α (G m) ↔
      δ (.inl (Q.α m)) = a.ring (Q.α m) • δ (.inr m) := by
    dsimp only [F, G]
    rw [map_mul, a.comm, α_twist, mul_add, mul_one, add_right_inj, Subtype.ext_iff]
    rfl
  constructor
  · rintro ⟨b, hb, hx⟩
    have hf (x : Q.A) : F x = b.ring x := (Sum.inl.inj (hx (.inl x))).symm
    have hg (m : Q.M) : G m = b.map m := (Sum.inr.inj (hx (.inr m))).symm
    have he (x : P.Term) : δ (f.term x) = 0 := by
      apply h.shift_injective (a.term (f.term x))
      rw [← hx, shift_zero]
      exact comp_eq hb x
    exact {
      add x y := (ad x y).mp (by simp [hf])
      mul x y := (mul x y).mp (by simp [hf])
      log_mul m n := (logMul m n).mp (by simp [hg])
      α m := (al m).mp (by rw [hf, hg, b.comm])
      const := by rintro _ ⟨x, rfl⟩; exact he (.inl x)
      logConst := by rintro _ ⟨m, rfl⟩; exact he (.inr m)
      chain := False.elim }
  · intro d
    let b : Q.Hom T := {
      ring := {
        toFun := F
        map_zero' := by dsimp only [F]; simp [show δ (.inl 0) = 0 from d.zero]
        map_one' := by dsimp only [F]; simp [show δ (.inl 1) = 0 from d.one]
        map_add' x y := (ad x y).mpr (d.add x y)
        map_mul' x y := (mul x y).mpr (d.mul x y) }
      log := {
        map := {
          toFun := G
          map_one' := by dsimp only [G]; simp [show δ (.inr 1) = 0 from d.log_one]
          map_mul' m n := (logMul m n).mpr (d.log_mul m n) }
        comm m := ((al m).mpr (d.α m)).symm } }
    have hb (x) : b.term x = h.shift (a.term x) (δ x) := by cases x <;> rfl
    refine ⟨b, ext_term fun x => ?_, hb⟩
    have he : δ (f.term x) = 0 := by
      cases x with
      | inl y => exact d.const ⟨y, rfl⟩
      | inr m => exact d.logConst ⟨m, rfl⟩
    simp [hb, he]

/-- Perturb a lift by a relative vector into a square-zero ideal. -/
lemma perturb (a : Q.Hom T)
    (D : (Diff.rel f.log).Omega →ₛₗ[a.ring] RingHom.ker i.ring) :
    ∃ b : Q.Hom T, i.comp b = i.comp a ∧ b.comp f = a.comp f ∧
      ∀ x, b.term x = h.shift (a.term x) (D (f.dTerm x)) := by
  obtain ⟨b, e, hb⟩ := (characterization h sq f a (fun x => D (f.dTerm x))).mpr
    ((Diff.rel f.log).isDeriv.map D)
  exact ⟨b, ext_term (by simp [hb]), e, hb⟩

/-- Two lifts differ by a vector. -/
lemma difference (hi : i.comp b = i.comp a) (hf : b.comp f = a.comp f) :
    ∃ D : (Diff.rel f.log).Omega →ₛₗ[a.ring] RingHom.ker i.ring,
      ∀ x, b.term x = h.shift (a.term x) (D (f.dTerm x)) := by
  choose δ hδ using fun x => h.exists_shift (comp_eq hi x)
  let d := (characterization h sq f a δ).mp ⟨b, hf, hδ⟩
  refine ⟨d.lift, fun x => (hδ x).trans (congrArg (h.shift _) ?_)⟩
  cases x with
  | inl y => exact (d.lift_dx y).symm
  | inr m => exact (d.lift_dlog m).symm

end IsThick


open TrivSqZeroExt

lemma tangent {Q : PLRing.{w, w}} (hq : IsCancelMul Q.M)
    (M : Type w) [AddCommGroup M] [Module Q.A M] :
    ∃ (T S : PLRing.{w, w}) (g : T.Hom S) (a : Q.Hom T),
      g.IsThick ∧ RingHom.ker g.ring ^ 2 = ⊥ ∧
      letI := Module.compHom (RingHom.ker g.ring) a.ring
      Nonempty (M ≃ₗ[Q.A] RingHom.ker g.ring) := by
  let := Module.compHom M ((RingHom.id Q.A).fromOpposite fun _ _ => mul_comm ..)
  have : IsCentralScalar Q.A M := ⟨fun _ _ => rfl⟩
  let i := inlHom Q.A M
  let p := (fstHom Q.A Q.A M).toRingHom
  let T := (Q.log.push i).assoc.bundle
  let S := (T.log.push p).assoc.bundle
  let a : Q.Hom T := ⟨i, (Q.log.push i).toAssoc.comp (Q.log.pushHom i)⟩
  let g : T.Hom S := ⟨p, (T.log.push p).toAssoc.comp (T.log.pushHom p)⟩
  refine ⟨T, S, g, a, ?_, kerIdeal_sq .., ?_⟩
  · have : IsCancelMul (Q.log.push i).M := hq
    refine ⟨(Q.log.push i).assoc_isLog, (T.log.push p).assoc_isLog,
      inferInstanceAs (IsCancelMul (Q.log.push i).assoc.M),
      .comp (Prelog.toAssoc_strict _) (Prelog.pushHom_strict ..),
      fun x => ⟨i x, rfl⟩, fun x hx => ⟨2, ?_⟩⟩
    change (x : TrivSqZeroExt Q.A M) ^ 2 = 0
    rw [(mem_kerIdeal_iff_inr _ _ _).mp hx, pow_two, inr_mul_inr]
  · let := Module.compHom (RingHom.ker g.ring) a.ring
    refine ⟨{
      toFun m := ⟨inr m, rfl⟩
      invFun x := snd x.val
      left_inv _ := rfl
      right_inv x := Subtype.ext ((mem_kerIdeal_iff_inr _ _ _).mp x.2).symm
      map_add' x y := Subtype.ext (inr_add ..)
      map_smul' r x := Subtype.ext ?_ }⟩
    change inr (r • x) = inl r * inr x
    rw [inl_mul_eq_smul, inr_smul]

end OAI.NumberTheory.Transcendence.PLRing.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_MainPD
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace MainPD

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable (P : MainPD A)

lemma pow_mul (n : ℕ) (a : A) : P.pow n (a * P.π) = a ^ n * P.coeff n := by
  have ha := P.ideal.mul_mem_left a P.π_mem
  unfold pow
  rw [dite_eq_left ha]
  by_cases hn : n = 0
  · simp [hn]
  let b := (P.mem_iff'.mp ha).choose
  have hb : a * P.π = b * P.π := (P.mem_iff'.mp ha).choose_spec
  change b ^ n * _ = _
  obtain ⟨c, hc⟩ := P.mem hn
  rw [hc, ← mul_assoc, ← mul_assoc]
  congr 1
  clear hn hc
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ]
    rw [mul_assoc b, ih, mul_assoc, mul_left_comm b, ← hb]

lemma pow_π (n : ℕ) : P.pow n P.π = P.coeff n := by
  simpa using P.pow_mul n 1

def pd : DividedPowers P.ideal where
  dpow := P.pow
  dpow_null h := by unfold pow; rw [dite_eq_right h]
  dpow_zero h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.zero, pow_zero, one_mul]
  dpow_one h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.one, pow_one]
  dpow_mem hn h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul]
    exact P.ideal.mul_mem_left _ (P.mem_iff.mpr (P.mem hn))
  dpow_add hx hy := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp hx
    obtain ⟨b, rfl⟩ := P.mem_iff'.mp hy
    rw [← add_mul, P.pow_mul, add_pow, Finset.sum_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    rw [P.pow_mul, P.pow_mul, mul_mul_mul_comm, P.mul,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_assoc]
  dpow_mul h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [← mul_assoc, P.pow_mul, P.pow_mul, mul_pow, mul_assoc]
  mul_dpow h := by
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp h
    rw [P.pow_mul, P.pow_mul, P.pow_mul, mul_mul_mul_comm, P.mul, ← pow_add, mul_left_comm]
  dpow_comp := by
    intro m n x hn hx
    obtain ⟨a, rfl⟩ := P.mem_iff'.mp hx
    obtain ⟨b, hb, h⟩ := P.comp m hn
    rw [P.pow_mul, hb, ← mul_assoc, P.pow_mul, P.pow_mul, mul_pow, ← pow_mul',
      mul_assoc, h, mul_left_comm]

lemma dpow_π (n : ℕ) : P.pd.dpow n P.π = P.coeff n := P.pow_π n

lemma compatible (f : A →+* B) {J : Ideal B} (D : DividedPowers J)
    (hmem : f P.π ∈ J) (heq : ∀ n, D.dpow n (f P.π) = f (P.coeff n)) :
    P.pd.IsDPMorphism D f := by
  refine .on_span _ _ rfl (by simpa) ?_
  simp [dpow_π, heq]

lemma isDPMorphism (f : A →+* B) : P.pd.IsDPMorphism (P.map f).pd f :=
  P.compatible f _ (P.map f).π_mem fun n => (P.map f).dpow_π n

end MainPD
end OAI.NumberTheory.Transcendence.Deep
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Lisse_Near
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

namespace Site

theorem refine_family (S : Site) {ι : Type*} [Finite ι] {U : ι → S.Obj} {p : S.pt}
    (x : ∀ i, S.ptOver (U i) p) :
    ∃ V y, ∃ f : ∀ i, V ⟶ U i, ∀ i, S.map (f i) p y = x i := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ t : Finset ι, ∃ V y, ∀ i ∈ t, ∃ f : V ⟶ U i, S.map f p y = x i by
    obtain ⟨V, y, h⟩ := h Finset.univ
    exact ⟨V, y, Classical.skolem.mp (fun i => h i (Finset.mem_univ i))⟩
  intro t
  induction t using Finset.induction with
  | empty => simpa using S.inhabited p
  | @insert i _ _ ih =>
    obtain ⟨V, y, h⟩ := ih
    obtain ⟨W, z, g, f, hg, rfl⟩ := S.refine_pair (x i) y
    refine ⟨W, z, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨g, hg⟩
    obtain ⟨k, hk⟩ := h j hj
    exact ⟨f ≫ k, by simpa⟩

end Site

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

section Stages
variable (I : Type*) [Preorder I] [OrderTop I]

variable {I} [Stages I]

instance instNeBotStages : (stages I).NeBot :=
  hasBasis_stages.neBot_iff.mpr fun _ => Set.nonempty_Ici

lemma eventually_ge_stages {i : I} (hi : i ≠ ⊤) : ∀ᶠ j in stages I, i ≤ j :=
  eventually_stages.mpr ⟨i, hi, fun _ => id⟩

end Stages

lemma Stages.of (I : Type*) [Preorder I] [OrderTop I] (h : ∃ i : I, i ≠ ⊤)
    (d : ∀ i : I, i ≠ ⊤ → ∀ j, j ≠ ⊤ → ∃ k ≠ ⊤, i ≤ k ∧ j ≤ k) :
    Stages I where
  nonempty := ⟨⟨_, h.choose_spec⟩⟩
  directed := ⟨fun i j ↦ by
    obtain ⟨k, hk, h⟩ := d i i.2 j j.2
    exact ⟨⟨k, hk⟩, h⟩⟩

section
variable {I : Type*} [Preorder I] [Nonempty I] [IsDirectedOrder I]

instance instStagesWithTop : Stages (WithTop I) := by
  let a : I := Classical.ofNonempty
  refine .of _ ⟨↑a, WithTop.coe_ne_top⟩ ?_
  intro i hi j hj
  obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  obtain ⟨j, rfl⟩ := WithTop.ne_top_iff_exists.mp hj
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact ⟨↑k, WithTop.coe_ne_top, WithTop.coe_le_coe.mpr hik, WithTop.coe_le_coe.mpr hjk⟩

end

variable {I J : Type u} [Preorder I] [Preorder J]

namespace Tower

variable (X Y : Tower I) {Z : Tower I}

variable [OrderTop I]

/-- Restricted to stages, as a functor. -/
abbrev diagram : (Stage I)ᵒᵖ ⥤ Scheme.{u} where
  obj i := X.obj i.unop
  map f := X.map (leOfHom f.unop)
  map_id _ := X.map_refl _
  map_comp _ _ := (X.map_comp ..).symm

/-- The evident cone from the apex. -/
abbrev cone : Cone X.diagram where
  pt := X.obj ⊤
  π := {
    app := fun _ => X.map le_top
    naturality := fun _ _ _ => (Category.id_comp _).trans (X.map_comp ..).symm
  }

/-- The apex is the limit of the stages. -/
def Limiting : Prop := Nonempty (IsLimit X.cone)

/-- A tower is good if all its schemes are qcqs, all transition maps are affine, and
the apex is the limit over stages. -/
class Good : Prop where
  qc (i : I) : CompactSpace (X.obj i)
  qs (i : I) : QuasiSeparatedSpace (X.obj i)
  affine {i j : I} (h : i ≤ j) : IsAffineHom (X.map h)
  limiting : X.Limiting

attribute [instance] Good.qc Good.qs Good.affine

lemma limiting [X.Good] : X.Limiting := Good.limiting

noncomputable def isLimit [X.Good] : IsLimit X.cone := Classical.choice X.limiting

end Tower

/-- Compatibility with approximation. For cartesian fp maps of good towers,
if P holds for the map at the apex, it holds eventually. -/
class Spreads (P : MorphismProperty Scheme.{u}) : Prop where
  eventually {I : Type u} [Preorder I] [OrderTop I] [Stages I]
      {X Y : Tower I} [X.Good] [Y.Good] {f : ∀ i, X.obj i ⟶ Y.obj i}
      (hf : X.Cartesian Y f) (hlfp : ∀ i, LocallyOfFinitePresentation (f i))
      (hp : P (f ⊤)) :
    ∀ᶠ i in stages I, P (f i)

lemma Tower.Cartesian.spread [OrderTop I] [Stages I] {X Y : Tower I} [X.Good] [Y.Good]
    {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f)
    (P : MorphismProperty Scheme.{u}) [Spreads P]
    (hlfp : ∀ i, LocallyOfFinitePresentation (f i)) (hp : P (f ⊤)) :
    ∀ᶠ i in stages I, P (f i) :=
  Spreads.eventually hf hlfp hp

/-- Every finitely presented scheme over the limit descends. -/
class Approximation : Prop where
  descends {I : Type u} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good] {X : Scheme.{u}} (f : X ⟶ S.obj ⊤) [IsFP f] :
    ∀ᶠ i in stages I, ∃ (Y : Scheme.{u}) (g : Y ⟶ S.obj i) (a : X ⟶ Y),
      IsFP g ∧ IsPullback a f g (S.map le_top)

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Base
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

lemma limiting_reindex_iff [Stages J]
    (r : J → I) (hr : Monotone r) (ht : r ⊤ = ⊤) (hne : ∀ j, j ≠ ⊤ → r j ≠ ⊤)
    (hcf : ∀ i, i ≠ ⊤ → ∃ j ≠ ⊤, i ≤ r j) :
    (X.reindex r hr).Limiting ↔ X.Limiting := by
  let r' : Stage J → Stage I := fun j => ⟨r j, hne _ j.2⟩
  have hm : Monotone r' := fun _ _ h => hr h
  have : hm.functor.Final := by
    refine hm.final_functor_iff.mpr fun i => ?_
    obtain ⟨j, hj, h⟩ := hcf i i.2
    exact ⟨⟨j, hj⟩, h⟩
  let e : X.obj (r ⊤) ≅ X.obj ⊤ := {
    hom := X.map ht.ge
    inv := X.map le_top
    hom_inv_id := by simp
    inv_hom_id := by simp
  }
  let ie : (X.reindex r hr).cone ≅ X.cone.whisker hm.functor.op :=
    Cone.ext e (fun _ => (X.map_comp ..).symm)
  unfold Limiting
  exact ((IsLimit.equivIsoLimit ie).trans
    (Functor.Initial.isLimitWhiskerEquiv _ _)).nonempty_congr

lemma good_reindex [X.Good] [Stages J]
    (r : J → I) (hr : Monotone r) (ht : r ⊤ = ⊤) (hne : ∀ j, j ≠ ⊤ → r j ≠ ⊤)
    (hcf : ∀ i, i ≠ ⊤ → ∃ j ≠ ⊤, i ≤ r j) :
    (X.reindex r hr).Good where
  qc j := Good.qc (X := X) (r j)
  qs j := Good.qs (X := X) (r j)
  affine h := Good.affine (X := X) (hr h)
  limiting := (X.limiting_reindex_iff r hr ht hne hcf).mpr X.limiting

section

variable {i : I}

namespace After
variable {hi : i ≠ ⊤}

variable [Stages I]

instance instStages : Stages (After hi) := by
  refine .of _ ⟨⊥, bot_ne⟩ fun a ha b hb => ?_
  obtain ⟨c, hc, hac, hbc⟩ := exists_stage_ge_ge (ne ha) (ne hb)
  exact ⟨⟨c, a.le.trans hac⟩, fun h => hc (congrArg val h), hac, hbc⟩

lemma cofinal (j : I) (hj : j ≠ ⊤) : ∃ a : After hi, a ≠ ⊤ ∧ j ≤ a.val := by
  obtain ⟨c, hc, hic, hjc⟩ := exists_stage_ge_ge hi hj
  exact ⟨⟨c, hic⟩, fun h => hc (congrArg val h), hjc⟩

end After

lemma eventually_after [Stages I] (hi : i ≠ ⊤) {p : I → Prop} :
    (∀ᶠ j in stages I, p j) ↔ (∀ᶠ a in stages (After hi), p a.val) := by
  rw [eventually_stages, eventually_stages]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨a, ha, hja⟩ := After.cofinal (hi := hi) j hj
    exact ⟨a, ha, fun _ hab => h _ (hja.trans hab)⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a.val, After.ne ha, fun j haj => h ⟨j, a.le.trans haj⟩ haj⟩

/-- Restrict to a tail. -/
@[implicit_reducible] def after (hi : i ≠ ⊤) : Tower (After hi) :=
  X.reindex After.val After.mono

@[simp] lemma after_obj (hi : i ≠ ⊤) (a : After hi) :
    (X.after hi).obj a = X.obj a.val := rfl

@[simp] lemma after_map (hi : i ≠ ⊤) {a b : After hi} (h : a ≤ b) :
    (X.after hi).map h = X.map (After.mono h) := rfl

instance instGoodAfterAfterOfStages [Stages I] [X.Good] (hi : i ≠ ⊤) : (X.after hi).Good :=
  X.good_reindex _ _ rfl (fun _ => After.ne) After.cofinal

variable {X} {Y : Tower I} {f : ∀ j, X.obj j ⟶ Y.obj j}

lemma Natural.after (hf : X.Natural Y f) (hi : i ≠ ⊤) :
    (X.after hi).Natural (Y.after hi) (fun a => f a.val) :=
  hf.reindex _ _

lemma Cartesian.after (hf : X.Cartesian Y f) (hi : i ≠ ⊤) :
    (X.after hi).Cartesian (Y.after hi) (fun a => f a.val) :=
  hf.reindex _ _

end

section
variable {X}

lemma Limiting.exists_lift (hx : X.Limiting) {W : Scheme.{u}}
    (a : ∀ i : Stage I, W ⟶ X.obj i)
    (ha : ∀ i j : Stage I, ∀ h : i.val ≤ j.val, a j ≫ X.map h = a i) :
    ∃ f : W ⟶ X.obj ⊤, ∀ i, f ≫ X.map le_top = a i := by
  let c : Cone X.diagram := {
    pt := W
    π := {
      app := fun i => a i.unop
      naturality := fun _ _ _ => (Category.id_comp _).trans (ha ..).symm
    }
  }
  obtain ⟨l⟩ := hx
  exact ⟨l.lift c, fun i => l.fac c (.op i)⟩

lemma Limiting.hom_ext (hx : X.Limiting) {W : Scheme.{u}} {f g : W ⟶ X.obj ⊤}
    (h : ∀ i : Stage I, f ≫ X.map (le_top (a := i.val)) = g ≫ X.map le_top) :
    f = g :=
  (Classical.choice hx).hom_ext fun i => h i.unop

lemma Limiting.mk
    (lift : ∀ (W : Scheme.{u}) (a : ∀ i : Stage I, W ⟶ X.obj i),
      (∀ i j : Stage I, ∀ h : i.val ≤ j.val, a j ≫ X.map h = a i) →
      ∃ f : W ⟶ X.obj ⊤, ∀ i, f ≫ X.map le_top = a i)
    (uniq : ∀ (W : Scheme.{u}) (f g : W ⟶ X.obj ⊤),
      (∀ i : Stage I, f ≫ X.map (le_top (a := i.val)) = g ≫ X.map le_top) → f = g) :
    X.Limiting := by
  have hl (c : Cone X.diagram) : ∃ f : c.pt ⟶ X.cone.pt,
      ∀ i, f ≫ X.cone.π.app i = c.π.app i := by
    obtain ⟨f, hf⟩ := lift _ (fun i => c.π.app (.op i)) fun i j h =>
      c.w (homOfLE (show i ≤ j from h)).op
    exact ⟨f, fun i => hf i.unop⟩
  choose f hf using hl
  refine ⟨.mk f hf fun c g hg => uniq _ _ _ fun i => ?_⟩
  exact (hg (.op i)).trans (hf c (.op i)).symm

end

variable [Stages I]

lemma const_of_le {A : Type*} (a : Stage I → A)
    (h : ∀ i j, i ≤ j → a i = a j) (i j : Stage I) : a i = a j := by
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  exact (h _ _ hi).trans (h _ _ hj).symm

section
variable {X} {Y : Tower I} {f : ∀ i, X.obj i ⟶ Y.obj i}

/-- Cartesian change of limit. -/
lemma Cartesian.limiting (hf : X.Cartesian Y f) (hy : Y.Limiting) :
    X.Limiting := by
  let i₀ : Stage I := Classical.ofNonempty
  apply Limiting.mk
  · intro W a ha
    obtain ⟨b, hb⟩ := hy.exists_lift (fun i => a i ≫ f i) (by
      intro i j h
      rw [Category.assoc, ← hf.w h, ← Category.assoc, ha i j])
    choose x hx hx' using fun i => (hf le_top).exists_lift _ _ (hb i).symm
    have eq (i j : Stage I) (h : i.val ≤ j.val) : x i = x j := by
      apply (hf (le_top (a := i.val))).hom_ext
      · rw [hx i, ← ha i j h, ← hx j, Category.assoc, map_comp]
      · rw [hx' i, hx' j]
    exact ⟨x i₀, fun i => by rw [const_of_le x eq i₀ i, hx i]⟩
  · intro W a b h
    apply (hf le_top).hom_ext (h i₀)
    apply hy.hom_ext
    intro i
    rw [Category.assoc, Category.assoc, ← hf.w le_top, ← Category.assoc, ← Category.assoc, h i]

lemma Cartesian.good_of_qcqs (hf : X.Cartesian Y f) [Y.Good]
    (qc : ∀ i, QuasiCompact (f i)) (qs : ∀ i, QuasiSeparated (f i)) :
    X.Good where
  qc i := (quasiCompact_iff_compactSpace (f i)).mp (qc i)
  qs i := quasiSeparatedSpace_of_quasiSeparated (f i)
  affine h := MorphismProperty.of_isPullback (P := @IsAffineHom) (hf h).flip inferInstance
  limiting := hf.limiting Y.limiting

lemma Cartesian.good (hf : X.Cartesian Y f) [Y.Good]
    (hfp : ∀ i, IsFP (f i)) : X.Good :=
  hf.good_of_qcqs (fun _ => inferInstance) fun _ => inferInstance

end

section FixedTarget
variable [X.Good] {Y Z : Scheme.{u}} {i : I}

abbrev afterBase (hi : i ≠ ⊤) (a : X.obj i ⟶ Z) :
    (X.after hi).diagram ⟶ (Functor.const _).obj Z where
  app j := X.map j.unop.val.le ≫ a
  naturality _ _ _ := (X.map_comp_assoc ..).trans (Category.comp_id _).symm

lemma eventually_map_eq (hi : i ≠ ⊤)
    (f : Y ⟶ Z) [LocallyOfFiniteType f]
    {a b : X.obj i ⟶ Y} (h : a ≫ f = b ≫ f)
    (e : X.map le_top ≫ a = X.map le_top ≫ b) :
    ∀ᶠ j in stages I, ∃ hij : i ≤ j, X.map hij ≫ a = X.map hij ≫ b := by
  have ha : X.map (le_refl i) ≫ a ≫ f = a ≫ f := by simp
  obtain ⟨j, g, ej⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    _ (X.afterBase hi (a ≫ f)) f _ (X.after hi).isLimit
    (i := .op ⟨⊥, After.bot_ne⟩) a b ha (ha.trans h) e
  have hij := j.unop.val.le
  change X.map hij ≫ a = X.map hij ≫ b at ej
  filter_upwards [eventually_ge_stages (After.ne j.unop.property)] with k hjk
  refine ⟨hij.trans hjk, ?_⟩
  rw [← X.map_comp hij hjk, Category.assoc, ej, Category.assoc]

lemma descends_map (hi : i ≠ ⊤)
    (f : Y ⟶ Z) [LocallyOfFinitePresentation f]
    (a : X.obj i ⟶ Z) (b : X.obj ⊤ ⟶ Y) (h : b ≫ f = X.map le_top ≫ a) :
    ∀ᶠ j in stages I, ∃ hij : i ≤ j, ∃ g : X.obj j ⟶ Y,
      X.map le_top ≫ g = b ∧ g ≫ f = X.map hij ≫ a := by
  obtain ⟨j, g, hg, he⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    _ (X.afterBase hi a) f _ (X.after hi).isLimit b (by
      apply NatTrans.ext
      funext k
      exact (X.map_comp_assoc k.unop.val.le le_top a).trans h.symm)
  let g' : X.obj j.unop.val.val ⟶ Y := g
  have hij := j.unop.val.le
  change X.map le_top ≫ g' = b at hg
  change g' ≫ f = X.map hij ≫ a at he
  filter_upwards [eventually_ge_stages (After.ne j.unop.property)] with k hjk
  exact ⟨hij.trans hjk, X.map hjk ≫ g', by rw [map_comp_assoc, hg],
    by rw [Category.assoc, he, map_comp_assoc]⟩

end FixedTarget

section Relative
variable {X} {Y Z : Tower I} {f : ∀ i, Y.obj i ⟶ Z.obj i}
variable {a : ∀ i, X.obj i ⟶ Z.obj i}

lemma Cartesian.eventually_eq (hf : Y.Cartesian Z f) [X.Good]
    (hlft : ∀ i, LocallyOfFiniteType (f i))
    {g g' : ∀ i, X.obj i ⟶ Y.obj i}
    (hg : X.Natural Y g) (hg' : X.Natural Y g')
    (h : ∀ i, g i ≫ f i = g' i ≫ f i)
    (e : g ⊤ = g' ⊤) :
    ∀ᶠ i in stages I, g i = g' i := by
  obtain ⟨i, hi⟩ := exists_stage I
  have ei : X.map le_top ≫ g i = X.map le_top ≫ g' i := by
    rw [hg le_top, hg' le_top, e]
  filter_upwards [X.eventually_map_eq hi (f i) (h i) ei] with j hj
  obtain ⟨hij, hij'⟩ := hj
  exact (hf hij).hom_ext (by rw [← hg hij, ← hg' hij, hij']) (h j)

lemma Cartesian.descends (hf : Y.Cartesian Z f) [X.Good]
    (hlfp : ∀ i, LocallyOfFinitePresentation (f i))
    (ha : X.Natural Z a) (b : X.obj ⊤ ⟶ Y.obj ⊤)
    (h : b ≫ f ⊤ = a ⊤) :
    ∀ᶠ i in stages I, ∃ g : X.obj i ⟶ Y.obj i,
      g ≫ f i = a i ∧ X.map le_top ≫ g = b ≫ Y.map le_top := by
  obtain ⟨i, hi⟩ := exists_stage I
  have e : (b ≫ Y.map le_top) ≫ f i = X.map le_top ≫ a i := by
    rw [Category.assoc, hf.w, ← Category.assoc, h, ha le_top]
  filter_upwards [X.descends_map hi (f i) (a i) _ e] with j hj
  obtain ⟨hij, g, hg, hg'⟩ := hj
  obtain ⟨l, hl, hl'⟩ := (hf hij).exists_lift g _ (hg'.trans (ha hij))
  refine ⟨l, hl', (hf hij).hom_ext ?_ ?_⟩
  · rw [Category.assoc, hl, hg, Category.assoc, map_comp]
  · rw [Category.assoc, hl', ha le_top, Category.assoc, hf.w, ← Category.assoc, h]

omit [Stages I] [OrderTop I] in
lemma Cartesian.extend (hf : Y.Cartesian Z f) [OrderBot I]
    (ha : X.Natural Z a) (b : X.obj ⊥ ⟶ Y.obj ⊥) (h : b ≫ f ⊥ = a ⊥) :
    ∃ g, X.Natural Y g ∧ (∀ i, g i ≫ f i = a i) ∧ g ⊥ = b := by
  choose g hg hg' using fun i => (hf bot_le).exists_lift (X.map bot_le ≫ b) (a i)
    (by rw [Category.assoc, h, ha bot_le])
  refine ⟨g, ?_, hg', by simpa using hg ⊥⟩
  intro i j hij
  apply (hf (bot_le (a := i))).hom_ext
  · rw [Category.assoc, hg, map_comp_assoc, Category.assoc, map_comp, hg]
  · rw [Category.assoc, hg', ha hij, Category.assoc, hf.w, ← Category.assoc, hg']

omit [Stages I] in
lemma Cartesian.extend_top (hf : Y.Cartesian Z f) [OrderBot I]
    (ha : X.Natural Z a) (b : X.obj ⊤ ⟶ Y.obj ⊤) (h : b ≫ f ⊤ = a ⊤)
    (hl : ∃ l : X.obj ⊥ ⟶ Y.obj ⊥,
      l ≫ f ⊥ = a ⊥ ∧ X.map le_top ≫ l = b ≫ Y.map le_top) :
    ∃ g, X.Natural Y g ∧ (∀ i, g i ≫ f i = a i) ∧ g ⊤ = b := by
  obtain ⟨l, hl, e⟩ := hl
  obtain ⟨g, hg, hg', he⟩ := hf.extend ha l hl
  exact ⟨g, hg, hg', (hf (le_top (a := ⊥))).hom_ext
    (by rw [← hg le_top, he, e]) ((hg' _).trans h.symm)⟩

lemma Cartesian.descends_natural (hf : Y.Cartesian Z f) [X.Good]
    (hlfp : ∀ i, LocallyOfFinitePresentation (f i))
    (ha : X.Natural Z a) (b : X.obj ⊤ ⟶ Y.obj ⊤)
    (h : b ≫ f ⊤ = a ⊤) :
    ∀ᶠ i in stages I, ∀ hi : i ≠ ⊤,
      ∃ g, (X.after hi).Natural (Y.after hi) g ∧
        (∀ j, g j ≫ f j.val = a j.val) ∧ g ⊤ = b := by
  filter_upwards [hf.descends hlfp ha b h] with i hi' hi
  exact (hf.after hi).extend_top (ha.after hi) b h hi'

end Relative

section Pullback
omit [OrderTop I] [Stages I]

variable {X} {Y S : Tower I}
  {f : ∀ i, X.obj i ⟶ S.obj i} {g : ∀ i, Y.obj i ⟶ S.obj i}

lemma Cartesian.of_isPullback (hf : X.Cartesian S f) (hg : Y.Natural S g)
    {W : Tower I} {a : ∀ i, W.obj i ⟶ X.obj i} {b : ∀ i, W.obj i ⟶ Y.obj i}
    (ha : W.Natural X a) (hb : W.Natural Y b)
    (sq : ∀ i, IsPullback (a i) (b i) (f i) (g i)) :
    W.Cartesian Y b := by
  intro i j h
  refine IsPullback.of_right ?_ (hb h) (sq i)
  rw [ha h, hg h]
  exact (sq j).paste_horiz (hf h)

section
variable (hf : X.Natural S f) (hg : Y.Natural S g)
  {W : I → Scheme.{u}} {a : ∀ i, W i ⟶ X.obj i} {b : ∀ i, W i ⟶ Y.obj i}
  (sq : ∀ i, IsPullback (a i) (b i) (f i) (g i))

include hf hg sq

def pbMap {i j : I} (h : i ≤ j) : W j ⟶ W i :=
  (sq i).lift (a j ≫ X.map h) (b j ≫ Y.map h) (by
    rw [Category.assoc, hf h, (sq j).w_assoc, ← hg h, Category.assoc])

@[reassoc] lemma pbMap_fst {i j : I} (h : i ≤ j) :
    pbMap hf hg sq h ≫ a i = a j ≫ X.map h := (sq i).lift_fst ..

@[reassoc] lemma pbMap_snd {i j : I} (h : i ≤ j) :
    pbMap hf hg sq h ≫ b i = b j ≫ Y.map h := (sq i).lift_snd ..

/-- Make a tower of chosen pullbacks. -/
@[implicit_reducible] def ofPullback : Tower I where
  obj := W
  map := pbMap hf hg sq
  map_refl i := by apply (sq i).hom_ext <;> simp [pbMap_fst, pbMap_snd]
  map_comp {i j k} _ _ := by
    apply (sq i).hom_ext
    · rw [Category.assoc, pbMap_fst, pbMap_fst_assoc, map_comp, pbMap_fst]
    · rw [Category.assoc, pbMap_snd, pbMap_snd_assoc, map_comp, pbMap_snd]

lemma ofPullback_fst : (ofPullback hf hg sq).Natural X a :=
  fun _ _ h => pbMap_fst hf hg sq h

lemma ofPullback_snd : (ofPullback hf hg sq).Natural Y b :=
  fun _ _ h => pbMap_snd hf hg sq h

omit hf in
lemma Cartesian.ofPullback (hc : X.Cartesian S f) :
    (ofPullback hc.natural hg sq).Cartesian Y b :=
  hc.of_isPullback hg (ofPullback_fst ..) (ofPullback_snd ..) sq

end

variable (hf : X.Natural S f) (hg : Y.Natural S g)

/-- Tower of pullbacks. -/
@[implicit_reducible] def pb : Tower I :=
  ofPullback hf hg (fun _ => IsPullback.of_hasPullback _ _)

lemma natural_pb_fst : (pb hf hg).Natural X (fun i => pullback.fst (f i) (g i)) :=
  ofPullback_fst ..

lemma Cartesian.pb_snd (hc : X.Cartesian S f) :
    (pb hc.natural hg).Cartesian Y (fun i => pullback.snd (f i) (g i)) :=
  hc.ofPullback ..

end Pullback

omit [OrderTop I] [Stages I] in
lemma cartesian_const {A B : Scheme.{u}} (f : A ⟶ B) :
    (const I A).Cartesian (const I B) (fun _ => f) := by
  intro i j h
  simp only [const_obj, const_map]
  exact .of_horiz_isIso ⟨by simp⟩

omit [OrderTop I] [Stages I] in
lemma natural_bot [OrderBot I] :
    X.Natural (const I (X.obj ⊥)) (fun _ => X.map bot_le) := by
  intro i j h
  simp

end OAI.NumberTheory.Transcendence.Spread.Tower
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_BasicFacts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic approximation theorems: interface -/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Spread
universe u

/-- Package of approximation theorems. -/
class BasicFacts : Prop extends Approximation.{u} where
  iso : Spreads (MorphismProperty.isomorphisms Scheme.{u})
  mono : Spreads (MorphismProperty.monomorphisms Scheme.{u})
  affine : Spreads @IsAffineHom.{u}
  separated : Spreads @IsSeparated.{u}
  openImm : Spreads @IsOpenImmersion.{u}
  closedImm : Spreads @IsClosedImmersion.{u}
  immersion : Spreads @IsImmersion.{u}
  surjective : Spreads @Surjective.{u}
  formallyUnramified : Spreads @FormallyUnramified.{u}
  smooth : Spreads @Smooth.{u}
  etale : Spreads @Etale.{u}

namespace BasicFacts

attribute [instance] iso mono affine separated openImm closedImm immersion surjective
  formallyUnramified smooth etale

end BasicFacts

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Rings
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace RingTower

variable (R : RingTower I)

/-- Corresponding tower of spectra. -/
@[implicit_reducible] def spec : Tower I where
  obj i := Spec (R.obj i)
  map h := Spec.map (R.map h)
  map_refl _ := by simp
  map_comp _ _ := by rw [← Spec.map_comp, map_comp]

@[simp] lemma spec_obj (i : I) : R.spec.obj i = Spec (R.obj i) := rfl

@[simp] lemma spec_map {i j : I} (h : i ≤ j) : R.spec.map h = Spec.map (R.map h) := rfl

instance instIsAffineObjSpec (i : I) : IsAffine (R.spec.obj i) := by rw [spec_obj]; infer_instance

variable [OrderTop I]

/-- Elementwise conditions for colimit at apex. -/
class Good : Prop where
  surj (x : R.obj ⊤) : ∃ i ≠ ⊤, ∃ a : R.obj i, R.map le_top a = x
  inj {i : I} (hi : i ≠ ⊤) (a b : R.obj i)
    (h : R.map le_top a = R.map le_top b) :
    ∃ j ≠ ⊤, ∃ hij : i ≤ j, R.map hij a = R.map hij b

abbrev diagram : Stage I ⥤ CommRingCat where
  obj i := R.obj i
  map f := R.map (leOfHom f)
  map_id _ := R.map_refl _
  map_comp _ _ := (R.map_comp ..).symm

abbrev cocone : Cocone R.diagram where
  pt := R.obj ⊤
  ι := {
    app := fun _ => R.map le_top
    naturality := fun _ _ _ => (R.map_comp ..).trans (Category.comp_id _).symm
  }

variable [Stages I]

lemma good_iff : R.Good ↔ Nonempty (IsColimit R.cocone) := by
  constructor
  · intro h
    have := reflectsColimit_of_reflectsIsomorphisms R.diagram (forget _)
    refine ⟨isColimitOfReflects (forget _) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)⟩
    · intro x
      obtain ⟨i, hi, a, ha⟩ := Good.surj (R := R) x
      exact ⟨⟨i, hi⟩, a, ha.symm⟩
    · intro i a b e
      obtain ⟨j, hj, hij, ej⟩ := Good.inj (R := R) i.2 a b e
      exact ⟨⟨j, hj⟩, homOfLE hij, ej⟩
  · rintro ⟨h⟩
    let h' := isColimitOfPreserves (forget _) h
    constructor
    · intro x
      obtain ⟨i, a, e⟩ := Types.jointly_surjective_of_isColimit h' x
      exact ⟨i, i.2, a, e⟩
    · intro i hi a b e
      obtain ⟨j, f, ej⟩ :=
        (Types.FilteredColimit.isColimit_eq_iff' h' (i := ⟨i, hi⟩) a b).mp e
      exact ⟨j, j.2, leOfHom f, ej⟩

instance instGoodSpecOfGood [R.Good] : R.spec.Good where
  qc _ := inferInstance
  qs _ := inferInstance
  affine _ := inferInstance
  limiting := by
    obtain ⟨h⟩ := R.good_iff.mp inferInstance
    exact ⟨isLimitOfPreserves Scheme.Spec h.op⟩

omit [Stages I] [OrderTop I] in
@[implicit_reducible] def reindex (r : J → I) (hr : Monotone r) : RingTower J where
  obj j := R.obj (r j)
  map h := R.map (hr h)
  map_refl _ := R.map_refl _
  map_comp _ _ := R.map_comp _ _

end RingTower

namespace Tower

variable (X : Tower I)

/-- Ring tower of global sections. -/
@[implicit_reducible] def gamma : RingTower I where
  obj i := Γ(X.obj i, ⊤)
  map h := (X.map h).appTop
  map_refl _ := by simp
  map_comp _ _ := by rw [← Scheme.Hom.comp_appTop, X.map_comp]

@[simp] lemma gamma_obj (i : I) : X.gamma.obj i = Γ(X.obj i, ⊤) := rfl
@[simp] lemma gamma_map {i j : I} (h : i ≤ j) :
    X.gamma.map h = (X.map h).appTop := rfl

end Tower

namespace RingTower

section
variable (R : RingTower I) {A : CommRingCat.{u}} (φ : ∀ i, R.obj i ⟶ A)

@[implicit_reducible] def withTopObj (A : CommRingCat.{u}) : WithTop I → CommRingCat.{u} :=
  WithTop.recTopCoe A R.obj

def withTopMap : ∀ i j, i ≤ j → (R.withTopObj A i ⟶ R.withTopObj A j) :=
  WithTop.recTopCoe
    (WithTop.recTopCoe (fun _ => 𝟙 A) (fun j h => (WithTop.not_top_le_coe j h).elim))
    (fun i => WithTop.recTopCoe (fun _ => φ i) (fun _ h => R.map (WithTop.coe_le_coe.mp h)))

variable (hφ : ∀ i j (h : i ≤ j), R.map h ≫ φ j = φ i)

/-- Adjoin apex. -/
@[implicit_reducible] def withTop : RingTower (WithTop I) where
  obj := R.withTopObj A
  map := R.withTopMap φ _ _
  map_refl i := by
    cases i using WithTop.recTopCoe
    · rfl
    · exact R.map_refl _
  map_comp {i j k} hij hjk := by
    cases j using WithTop.recTopCoe with
    | top =>
      cases k using WithTop.recTopCoe with
      | top => exact Category.comp_id _
      | coe k => exact (WithTop.not_top_le_coe k hjk).elim
    | coe j =>
      cases i using WithTop.recTopCoe with
      | top => exact (WithTop.not_top_le_coe j hij).elim
      | coe i =>
        cases k using WithTop.recTopCoe with
        | top => exact hφ i j (WithTop.coe_le_coe.mp hij)
        | coe k => exact R.map_comp (WithTop.coe_le_coe.mp hij) (WithTop.coe_le_coe.mp hjk)

@[simp] lemma withTop_obj_top : (R.withTop φ hφ).obj ⊤ = A := rfl
@[simp] lemma withTop_obj_coe (i : I) : (R.withTop φ hφ).obj (↑i) = R.obj i := rfl

@[simp] lemma withTop_map_top (i : I) :
    (R.withTop φ hφ).map (i := ↑i) le_top = φ i := rfl

@[simp] lemma withTop_map_coe {i j : I} (h : (↑i : WithTop I) ≤ ↑j) :
    (R.withTop φ hφ).map h = R.map (WithTop.coe_le_coe.mp h) := rfl

lemma good_withTop
    (surj : ∀ x : A, ∃ i a, φ i a = x)
    (inj : ∀ i a b, φ i a = φ i b → ∃ j, ∃ h : i ≤ j, R.map h a = R.map h b) :
    (R.withTop φ hφ).Good where
  surj x := by
    obtain ⟨i, a, e⟩ := surj x
    exact ⟨↑i, WithTop.coe_ne_top, a, e⟩
  inj {i} hi := by
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    intro a b e
    obtain ⟨j, h, e'⟩ := inj i a b e
    exact ⟨↑j, WithTop.coe_ne_top, WithTop.coe_le_coe.mpr h, e'⟩

end

section
variable {A : Type u} [CommRing A] {B : Type*} [SetLike B A] [SubringClass B A]
  [Preorder B] [IsConcreteLE B A]
  (s : I → B) (hs : Monotone s)

@[implicit_reducible] def subrings : RingTower I where
  obj i := CommRingCat.of (s i)
  map {i j} h := CommRingCat.ofHom ((SubringClass.subtype (s i)).codRestrict (s j)
    (fun x => SetLike.coe_subset_coe.mpr (hs h) x.2))
  map_refl _ := rfl
  map_comp _ _ := rfl

/-- Tower for an increasing system of subrings. Uses the commutative ring instance
from `SubringClass`; for e.g. subalgebras check defeq at default transparency
(not necessarily instance transparency). Similarly, reduction on `WithTop`
constructors may need default transparency. -/
@[implicit_reducible] def union : RingTower (WithTop I) :=
  (subrings s hs).withTop (A := CommRingCat.of A)
    (fun i => CommRingCat.ofHom (SubringClass.subtype (s i))) (fun _ _ _ => rfl)

@[simp] lemma union_obj_top : (union s hs).obj ⊤ = CommRingCat.of A := rfl

@[simp] lemma union_obj_coe (i : I) :
    (union s hs).obj (↑i) = CommRingCat.of (s i) := rfl

@[simp] lemma union_map_top (i : I) :
    (union s hs).map (i := ↑i) le_top =
      CommRingCat.ofHom (SubringClass.subtype (s i)) := rfl

end

end RingTower

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Examples
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

section FG

variable {R : Type*} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
variable {I : Type u} [Preorder I] (s : I → Subalgebra R A) (hs : Monotone s)

@[implicit_reducible]
def subalgebrasStages : RingTower I where
  obj i := CommRingCat.of (s i)
  map h := CommRingCat.ofHom (Subalgebra.inclusion (hs h)).toRingHom
  map_refl _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[implicit_reducible]
def subalgebras : RingTower (WithTop I) :=
  (subalgebrasStages s hs).withTop (A := CommRingCat.of A)
    (fun i => CommRingCat.ofHom (s i).val.toRingHom)
    (fun _ _ _ => by ext; rfl)

variable (R A)

@[implicit_reducible]
def fg : RingTower (WithTop (Finset A)) :=
  subalgebras (fun i => Algebra.adjoin R (i : Set A)) (fun _ _ h => Algebra.adjoin_mono h)

@[simp] lemma fg_obj_top : (fg R A).obj ⊤ = CommRingCat.of A := rfl

@[simp] lemma fg_obj_coe (i : Finset A) :
    (fg R A).obj ↑i = CommRingCat.of (Algebra.adjoin R (i : Set A)) := rfl

@[simp] lemma fg_map_top (i : Finset A) :
    (fg R A).map (i := ↑i) le_top =
      CommRingCat.ofHom (Algebra.adjoin R (i : Set A)).val.toRingHom := rfl

@[simp] lemma fg_map_coe {i j : Finset A} (h : (i : WithTop (Finset A)) ≤ ↑j) :
    (fg R A).map h =
      CommRingCat.ofHom (Subalgebra.inclusion (Algebra.adjoin_mono (R := R)
        (show (i : Set A) ⊆ (j : Set A) from (WithTop.coe_le_coe.mp h : i ≤ j)))).toRingHom := rfl

end FG

section Alg

variable {K : Type*} [Field K] {L : Type u} [Field L] [Algebra K L]
variable {I : Type u} [Preorder I] (s : I → IntermediateField K L) (hs : Monotone s)

@[implicit_reducible]
def intermediateFieldsStages : RingTower I where
  obj i := CommRingCat.of (s i)
  map h := CommRingCat.ofHom (IntermediateField.inclusion (hs h)).toRingHom
  map_refl _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[implicit_reducible]
def intermediateFields : RingTower (WithTop I) :=
  (intermediateFieldsStages s hs).withTop (A := CommRingCat.of L)
    (fun i => CommRingCat.ofHom (s i).val.toRingHom)
    (fun _ _ _ => by ext; rfl)

lemma good_intermediateFields (h : ∀ x : L, ∃ i, x ∈ s i) : (intermediateFields s hs).Good := by
  unfold intermediateFields
  apply good_withTop
  · intro x
    obtain ⟨i,hi⟩ := h x
    exact ⟨i,(⟨x,hi⟩ : s i),rfl⟩
  · intro i a b e
    have : a = b := Subtype.ext e
    exact ⟨i, le_rfl, by rw [this]⟩

variable (K L)

@[implicit_reducible]
def alg : RingTower (WithTop (Finset L)) :=
  intermediateFields (fun i => IntermediateField.adjoin K (i : Set L)) (fun _ _ h => IntermediateField.adjoin.mono K _ _ h)

@[simp] lemma alg_obj_top : (alg K L).obj ⊤ = CommRingCat.of L := rfl

@[simp] lemma alg_obj_coe (i : Finset L) :
    (alg K L).obj ↑i = CommRingCat.of (IntermediateField.adjoin K (i : Set L)) := rfl

@[simp] lemma alg_map_top (i : Finset L) :
    (alg K L).map (i := ↑i) le_top =
      CommRingCat.ofHom (IntermediateField.adjoin K (i : Set L)).val.toRingHom := rfl

@[simp] lemma alg_map_coe {i j : Finset L} (h : (i : WithTop (Finset L)) ≤ ↑j) :
    (alg K L).map h =
      CommRingCat.ofHom (IntermediateField.inclusion (IntermediateField.adjoin.mono K _ _
        (show (i : Set L) ⊆ (j : Set L) from (WithTop.coe_le_coe.mp h : i ≤ j)))).toRingHom := rfl

instance instGoodWithTopFinsetAlg : (alg K L).Good :=
  good_intermediateFields _ _ (fun x => ⟨{x}, IntermediateField.subset_adjoin K _ (by simp)⟩)

end Alg

end OAI.NumberTheory.Transcendence.Spread.RingTower
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Formal
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal spreading arguments

Consequences of spreading morphisms and equalities, notably:
* descend a factorization with properties
* isomorphisms spread
* diagonal criterion for spreading (monos, separated, formally unramified)
* projective spreads, given closed immersions; quasi-projective, given immersions
-/

section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

namespace Tower

variable {I : Type u} [Preorder I] [OrderTop I] [Stages I]
  {X Y Z : Tower I} [X.Good] [Y.Good]

lemma Cartesian.descends_with
    {f : ∀ i, Y.obj i ⟶ Z.obj i} (hf : Y.Cartesian Z f)
    (hf' : ∀ i, LocallyOfFinitePresentation (f i))
    {a : ∀ i, X.obj i ⟶ Z.obj i} (ha : X.Cartesian Z a)
    (ha' : ∀ i, LocallyOfFinitePresentation (a i))
    (b : X.obj ⊤ ⟶ Y.obj ⊤) (h : b ≫ f ⊤ = a ⊤)
    (P : MorphismProperty Scheme.{u}) [Spreads P] (hp : P b) :
    ∀ᶠ i in stages I, ∃ g : X.obj i ⟶ Y.obj i,
      g ≫ f i = a i ∧ IsPullback (X.map le_top) b g (Y.map le_top) ∧ P g := by
  obtain ⟨i,hi,hi'⟩ := (hf.descends_natural hf' ha.natural b h).exists_stage
  obtain ⟨g,hg,he,rfl⟩ := hi' hi
  have hc := hg.cartesian_of_comp_eq (hf.after hi) (ha.after hi) he
  have hg' (j) : LocallyOfFinitePresentation (g j) := by
    have : LocallyOfFinitePresentation (g j ≫ f j.val) := by rw [he]; exact ha' _
    exact IsFP.lfp_of_comp (g j) (f j.val)
  exact (eventually_after hi).mpr ((hc.spread P hg' hp).mono
    fun j hj => ⟨g j,he j,hc le_top,hj⟩)

lemma Cartesian.eventually_isIso
    {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f)
    (hf' : ∀ i, LocallyOfFinitePresentation (f i)) (h : IsIso (f ⊤)) :
    ∀ᶠ i in stages I, IsIso (f i) := by
  obtain ⟨i,hi,hi'⟩ := (hf.descends_natural hf' (cartesian_id Y).natural (inv _)
    (IsIso.inv_hom_id _)).exists_stage
  obtain ⟨g,hg,he,ht⟩ := hi' hi
  refine (eventually_after hi).mpr (((hf.after hi).eventually_eq ?_
    ((hf.after hi).natural.comp hg) (cartesian_id _).natural ?_ ?_).mono
      fun j hj => ⟨g j, hj, he j⟩)
  · exact fun _ => inferInstance
  · intro j
    rw [Category.assoc, he, Category.id_comp]
    exact Category.comp_id (f j.val)
  · rw [ht]
    exact IsIso.hom_inv_id _

end Tower

instance instSpreadsIsIsoScheme : Spreads (@IsIso Scheme.{u} _) where
  eventually := Tower.Cartesian.eventually_isIso

instance instSpreadsIsomorphismsScheme : Spreads (MorphismProperty.isomorphisms Scheme.{u}) :=
  inferInstanceAs (Spreads (@IsIso Scheme.{u} _))

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Map
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps of modules over ringed sites

We consider maps of modules not just on the same ringed site, but relative to
an arbitrary geometric map and compatible ring map (`RingSh.Map`). Equivalently
they are maps from the pullback module. Many arguments with pullback modules are
simpler using relative maps plus the stalkwise base change predicate
(`ModSh.Map.IsBC`, in a subsequent file).

Under composition, raw maps `M.Raw → N.Raw` simply compose. This makes it
easy to relate different composites with propositionally equal base maps,
or work with prescribed base maps with the help of `ModSh.Map.compAs`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {Z : Site}

variable {f : Geom X Y} {g : Geom Y Z}

variable {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}

namespace ModSh.Map

variable (u : Map φ N M)

lemma rawMap_apply (s : N.Raw) (p : X.pt) : u.rawMap s p = u p (s (f p)) := rfl

lemma ext_raw {u v : Map φ N M} (h : ∀ s, u.rawMap s = v.rawMap s) : u = v := by
  classical
  ext p w
  let s := Function.update (0 : N.Raw) (f p) w
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p

end ModSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_TopSite_Reg
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local API for sheaves on a space

For sheaves with nonempty stalks (e.g. sheaves of groups), it's convenient
to work with total dependent functions `s` and a predicate `RegAt x s`
saying it is regular at a point, i.e., restricts to a section near `x`.

* `TopSheets A`: short for `Sheets (S := TopSite X) A`
* `Sheets.RegAt`, `Sheets.RegOn`
* `SheetGerms`: data of sheets specified via regularity predicate
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {A : X → Type*} {B : X → Type*} {D : X → Type*}

namespace Sheets

variable {a : TopSheets A} {b : TopSheets B} {d : TopSheets D}
variable {x : X} {U V : Opens X} {W W' : Set X}
variable {s t : ∀ y, A y}

section

variable {f : ∀ x, A x → B x} {g : ∀ x, A x → B x → D x} {r : ∀ x, B x}

variable [∀ x, Nonempty (A x)]

theorem map_iff_regAt :
    a.Map b f ↔ ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y)) :=
  ⟨fun hf _ _ => hf.regAt, map_of_regAt⟩

end

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_TopSite_Local
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local API for inverse image, sections, constant sheaves
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace Sheets

section Local

variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}
variable {s : ∀ x, A x} {x : X} {m : ∀ x, A x → B x}

/-- Regularity at the image point can be checked after an open (at
the source point) base change. -/
theorem regAt_of_pull (f : C(Y, X)) (y : Y) (hf : 𝓝 (f y) ≤ Filter.map f (𝓝 y))
    (h : ((TopSite.map f).pullSheets a).RegAt y (fun z => s (f z))) :
    a.RegAt (f y) s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp h
  exact ht.congr (Eventually.filter_mono hf (eventually_map.mpr he))

end Local

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_TopMap
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps of modules on spaces
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
  {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {g : C(Y, Z)}
  {φ : RingSh.Map (TopSite.map f) S R}
variable {U : Opens X} {V : Opens Y} {x : X} {W : Set X}

namespace ModSh

variable {P : ModSh R}

lemma homRegOn_iff_map {u : ∀ x, M x →ₗ[R x] P x} (ho : IsOpen W) :
    M.HomRegOn P W u ↔
      (M.onSet W).sheets.Map (P.onSet W).sheets (fun x ↦ u x) := by
  refine ⟨fun h ↦ h.onSet.good, ?_⟩
  intro h x hx s hs
  apply Sheets.regAt_of_pull (TopSite.val W) ⟨x,hx⟩
    (ho.isOpenMap_subtype_val.nhds_le _)
  let w : W := ⟨x, hx⟩
  have hs' : M.sheets.RegAt ((TopSite.val W) w) s := hs
  have hp := Sheets.RegAt.pull (TopSite.val W) (x := w) hs'
  exact h.regAt hp

lemma Hom.exists_extend (v : (M.onSet W).Hom (P.onSet W)) (ho : IsOpen W) :
    ∃ u : ∀ x, M x →ₗ[R x] P x, M.HomRegOn P W u ∧
      ∀ (x : W) t, u x t = v x t := by
  classical
  let u (x : X) : M x →ₗ[R x] P x :=
    if h : x ∈ W then v ⟨x,h⟩ else 0
  have e : ∀ (x : W) t, u x t = v x t := by
    rintro ⟨x,h⟩ t
    simp only [u, dite_eq_left h]
  exact ⟨u, (homRegOn_iff_map ho).mpr fun _ _ hs ↦
    (v.good hs).congr (fun _ _ ↦ (e _ _).symm), e⟩

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on a ringed space

Concrete model: identify each stalk with the ring (discontinuous framing).
We then have a sheaf structure with the property that locally it is just a
(possibly discontinuous) unit times the ring sheaf. Raw sections of every
line bundle all have the same type. The line bundles form an actual commutative
group, while isomorphisms correspond to nowhere-vanishing sections of quotients.

For ergonomic calculations we recommend working directly with regularity
predicates `L.RegAt`, `L.RegOn`, `L.Reg` on raw sections. To construct a line bundle
from local data, use `LineBundle.Atlas`. For extensionality it suffices to exhibit a
common local frame around each point (see `LineBundle.ext_frame`).

Also defines `ModSh.twist` on modules (same stalks, twisted regularity).
-/

section

namespace OAI.NumberTheory.Transcendence
noncomputable section
open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

namespace LineBundle

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem regAt_prod {ι : Type*} {I : Finset ι} {N : ι → LineBundle R} {f : ι → R.Raw}
    (h : ∀ i ∈ I, (N i).RegAt x (f i)) :
    (∏ i ∈ I, N i).RegAt x (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact regAt_one R x
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Reg.add (hs : L.Reg s) (ht : L.Reg t) :
    L.Reg (s + t) :=
  fun x => (hs x).add (ht x)

theorem Reg.neg (hs : L.Reg s) : L.Reg (-s) :=
  fun x => (hs x).neg

theorem Reg.eq_principal (h : L.Reg u) : L = principal R u :=
  ext_frame fun x => ⟨u, h x, reg_principal R u x⟩

theorem principal_mul_eq_iff :
    principal R u * L = M ↔ (M / L).Reg u := by
  constructor
  · rintro rfl
    rw [mul_div_cancel_right]
    exact reg_principal R u
  · exact fun h => (div_eq_iff_eq_mul.mp h.eq_principal).symm

namespace Isomorphic

theorem mul {N P} (h : L.Isomorphic M) (h' : Isomorphic N P) :
    (L * N).Isomorphic (M * P) := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨u * v, by rw [map_mul, mul_mul_mul_comm]⟩

end Isomorphic

end LineBundle

end
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_LineScheme
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

variable {L M : X.Line} {s t : X.Raw} {u : X.Rawˣ} {x : X} {U : Set X}

theorem RegAt.scheme (h : (1 : X.Line).RegAt x s) : X.RegAt x s :=
  X.regAt_𝒪.mp h

theorem RegOn.scheme (h : (1 : X.Line).RegOn U s) : X.RegOn U s :=
  X.regOn_𝒪.mp h

end

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Finite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finiteness properties on ringed spaces

This file records stalk consequences of finite type / finite presentation /
vector bundle hypotheses and criteria for propagating facts at one stalk to a
neighborhood. It also shows how to extract finitely many generators over a
compact set. Finally we show that pullback preserves presentations, hence
quasi-coherence and the finiteness properties.

Highlights:
* `FTAt.eventually_surjective`, `FPAt.eventually_bijective`
* `FPAt.exists_homRegAt`: spreading a map from the stalk
* `FPAt.vbAt_of_free`
* `RingSh.freeSec`, `FreeOn.isBC_germ`: sections on compact opens
* `IsPullOn`: local realization of a pullback; preservation properties
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh (TopSite X)} {M N P : ModSh R}
variable {x : X} {U : Set X} {ι κ : Type*}

/-! ## Descending and lifting maps -/

namespace QC

lemma free_bijective_iff {A D : Type*} [Semiring A] [AddCommMonoid D] [Module A D]
    (f : (ι →₀ A) →ₗ[A] D) :
    Bijective f ↔ ∃ b : Module.Basis ι A D, ∀ i, b i = f (Finsupp.single i 1) := by
  constructor
  · intro h
    exact ⟨.ofRepr (LinearEquiv.ofBijective f h).symm, fun _ ↦ rfl⟩
  · rintro ⟨b, hb⟩
    have e : f = b.repr.symm.toLinearMap := free_ext fun i ↦ (hb i).symm
    rw [e]
    exact b.repr.symm.bijective

lemma linearCombination_bijective_iff {A D : Type*} [Semiring A] [AddCommMonoid D]
    [Module A D] (s : ι → D) :
    Bijective (Finsupp.linearCombination A s) ↔
      ∃ b : Module.Basis ι A D, ∀ i, b i = s i := by
  simp [free_bijective_iff]

end QC

/-! ## Sections of a free sheaf -/

/-! ## Pullback -/

namespace ModSh

variable {Y : Type} [TopologicalSpace Y] {S : RingSh (TopSite Y)}

/-- A realization on `W` of a pullback of `M`. This pointwise interface lets us
also handle maps of ringed spaces defined on open subsets only (in particular
a ring hom on stalks needn't extend as a ring hom). As for `HomRegOn`, use
mainly on *open* `W`. -/
structure IsPullOn (M : ModSh R) (L : ModSh S)
    (W : Set Y) (f : Y → X)
    (σ : ∀ y, R (f y) → S y) (i : ∀ y, M (f y) → L y) : Prop where
  continuousAt : ∀ y ∈ W, ContinuousAt f y
  map_zero : ∀ y, σ y 0 = 0
  regAt_ring {y} : y ∈ W → ∀ ⦃s⦄, R.RegAt (f y) s →
    S.RegAt y (fun z ↦ σ z (s (f z)))
  regAt {y} : y ∈ W → ∀ ⦃s⦄, M.RegAt (f y) s →
    L.RegAt y (fun z ↦ i z (s (f z)))
  bc : ∀ y ∈ W, ∃ φ : R (f y) →+* S y, ⇑φ = σ y ∧ IsBC φ (i y)

namespace IsPullOn

open OAI.NumberTheory.Transcendence.QC

variable {L : ModSh S} {W : Set Y} {f : Y → X}
  {σ : ∀ y, R (f y) → S y} {i : ∀ y, M (f y) → L y}
  (h : IsPullOn M L W f σ i)

include h

lemma mono {W' : Set Y} (he : W' ⊆ W) : IsPullOn M L W' f σ i where
  continuousAt _ hy := h.continuousAt _ (he hy)
  map_zero := h.map_zero
  regAt_ring hy _ hs := h.regAt_ring (he hy) hs
  regAt hy _ hs := h.regAt (he hy) hs
  bc _ hy := h.bc _ (he hy)

variable {y : Y}

lemma regOn (hf : Set.MapsTo f W U) {s : M.Raw} (hs : M.RegOn U s) :
    L.RegOn W (fun y ↦ i y (s (f y))) :=
  fun _ hy ↦ h.regAt hy (hs (hf hy))

end IsPullOn

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Place
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

structure Place (k : Type) [Field k] [CharZero k] where
  X : Scheme.{0}
  x : X
  π : X ⟶ Sp k
  smooth : π.SmoothAt x

namespace Place

variable (P : Place k)

def A : Type := P.X.Os P.x

instance instCommRingA : CommRing P.A := inferInstanceAs (CommRing (P.X.Os P.x))
instance instIsLocalRingA : IsLocalRing P.A := inferInstanceAs (IsLocalRing (P.X.Os P.x))

abbrev m : Ideal P.A := IsLocalRing.maximalIdeal P.A

def scalar : k →+* P.A :=
  (P.π.pt (P.X.ptOs P.x)).toRingHom

variable {ι : Type}

def Coord (z : ι → P.A) : Prop := P.π.Coord P.x z
def Chart (z : ι → P.A) : Prop := P.π.Chart P.x z

abbrev Diff : Type := P.scalar.Tangent (RingHom.id _)


lemma isUnit_cast {n : ℕ} (hn : n ≠ 0) : IsUnit (n : P.A) := by
  simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n : k) ≠ 0)).map P.scalar

lemma scalar_eq :
    P.scalar = ((P.π.mapOs P.x).comp ((Sp k).ptOs (P.π P.x)).toRingHom : k →+* P.A) := by
  unfold scalar
  rw [Scheme.pt_ptOs, Sp.toRingHom_map]

omit [CharZero k] in
lemma base_bijective (x : Sp k) :
    Function.Bijective ((Sp k).ptOs x).toRingHom := by
  let e := ((Sp k).ptOs x).toRingHom
  refine ⟨e.injective, ?_⟩
  let p := Sp.pt (RingHom.id k)
  have h : p.support = x := Subsingleton.elim ..
  have h' : p.map e = (Sp k).ptOs x := by
    apply Sp.ptEquiv.injective
    change (p.map _).toRingHom = e
    rw [Sp.toRingHom_map, show p.toRingHom = _ from Sp.toRingHom_pt _, RingHom.comp_id]
  have : e.comp (p.evalOs' x h) = RingHom.id _ := by
    apply Scheme.ptOs_map_injective x
    rw [← Scheme.pt.map_map, Scheme.pt.ptOs_map_evalOs', h', Scheme.pt.map_id]
  exact fun b => ⟨_, RingHom.congr_fun this b⟩

omit [CharZero k] in
lemma base_etale (x : Sp k) :
    ((Sp k).ptOs x).toRingHom.FormallyEtale :=
  RingHom.FormallyEtale.of_bijective (base_bijective x)

lemma formallySmooth : P.scalar.FormallySmooth := by
  rw [scalar_eq]
  exact (base_etale _).formallySmooth.comp P.smooth.formal

variable {P} {z : ι → P.A} {κ : Type}

lemma coord_iff :
    P.Coord z ↔ P.scalar.FormalCoord z := by
  rw [scalar_eq]
  unfold Coord
  exact ⟨fun h => h.formal.precomp (base_etale _).formallySmooth,
    fun h => ⟨P.smooth.fpAt, h.of_precomp (base_etale _).formallyUnramified⟩⟩

lemma chart_iff :
    P.Chart z ↔ P.scalar.FormalChart z := by
  rw [scalar_eq]
  unfold Chart
  exact ⟨fun h => h.formal.precomp (base_etale _),
    fun h => ⟨P.smooth.fpAt, h.of_precomp (base_etale _).formallyUnramified⟩⟩

lemma Chart.coord (h : P.Chart z) : P.Coord z :=
  Scheme.Hom.Chart.coord h

lemma Coord.restrict (h : P.Coord z) {f : κ → ι} (hf : Function.Injective f) :
    P.Coord (z ∘ f) :=
  Scheme.Hom.Coord.restrict h hf

lemma coord_empty [IsEmpty ι] (z : ι → P.A) : P.Coord z :=
  Scheme.Hom.coord_empty.mpr P.smooth

lemma Coord.left {w : κ → P.A} (h : P.Coord (Sum.elim z w)) : P.Coord z :=
  h.restrict Sum.inl_injective

lemma Diff.mul (δ : P.Diff) (a b : P.A) :
    δ (a * b) = a * δ b + b * δ a := δ.leibniz a b

lemma Diff.pow_step (δ : P.Diff) (a : P.A) (n : ℕ) :
    δ (a ^ (n+1)) = ((n+1 : ℕ) : P.A) * a ^ n * δ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, δ.mul, ih, pow_succ]; push_cast <;> ring

end Place

variable {P : Place k} {H C : Ideal P.A} {c : ℕ} {ι : Type}

lemma Place.proper (P : Place k) : P.m ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal _).ne_top

lemma le_m (h : H ≠ ⊤) : H ≤ P.m := IsLocalRing.le_maximalIdeal h

lemma le_m_iff : H ≤ P.m ↔ H ≠ ⊤ := ⟨fun h => proper_of_le h P.proper, le_m⟩

/-- Ideal of a smooth center of codimension `c`.
True for all `c` for the unit ideal. -/
def Clean (H : Ideal P.A) (c : ℕ) : Prop :=
  H ≠ ⊤ → ∃ z : Fin c → P.A, P.Coord z ∧ gen z = H

def Neat (H : Ideal P.A) : Prop := ∃ c, Clean H c

lemma Clean.neat (h : Clean H c) : Neat H := ⟨_, h⟩

lemma Place.Coord.clean [Finite ι] {z : ι → P.A} (hz : P.Coord z) :
    Clean (gen z) (Nat.card ι) := by
  let e := (Finite.equivFin ι).symm
  exact fun _ => ⟨z ∘ e, hz.restrict e.injective, gen_comp e.surjective _⟩

lemma Place.Coord.clean_fin {z : Fin c → P.A} (hz : P.Coord z) : Clean (gen z) c :=
  fun _ => ⟨z, hz, rfl⟩

lemma clean_top : Clean (P := P) ⊤ c := fun h => (h rfl).elim
lemma neat_top : Neat (P := P) ⊤ := ⟨0, clean_top⟩

lemma clean_bot : Clean (P := P) ⊥ 0 :=
  fun _ => ⟨_, P.coord_empty 0, gen_empty _⟩

lemma neat_bot : Neat (P := P) ⊥ := clean_bot.neat

lemma Clean.exists_generator (h : Clean H 1) : ∃ t, van t = H := by
  by_cases he : H = ⊤
  · exact ⟨1, van_one.trans he.symm⟩
  obtain ⟨z, _, rfl⟩ := h he
  refine ⟨z 0, le_antisymm (van_le.mpr (mem_gen _ _)) (gen_le.mpr fun i => ?_)⟩
  rw [Subsingleton.elim i 0]; exact mem_van _

/-- Differential preserves ideal. -/
def Logs (δ : P.Diff) (H : Ideal P.A) : Prop :=
  ∀ ⦃x⦄, x ∈ H → δ x ∈ H

lemma gen_induction {R : Type} [CommRing R] {z : ι → R} {p : R → Prop}
    (gen : ∀ i, p (z i))
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (mul : ∀ a x, x ∈ Resolution.gen z → p x → p (a*x))
    {x} (hx : x ∈ Resolution.gen z) : p x :=
  Submodule.span_induction (p := fun x _ => p x) (by rintro _ ⟨i, rfl⟩; exact gen i)
    zero (fun x y _ _ => add x y) mul hx

lemma diff_gen {z : ι → P.A} {δ : P.Diff}
    (h : gen z ≤ H) (d : ∀ i, δ (z i) ∈ H)
    {x} (hx : x ∈ gen z) : δ x ∈ H := by
  refine gen_induction (p := fun x => δ x ∈ H) d (by simp) ?_ ?_ hx
  · intro x y hx hy
    rw [map_add]; exact H.add_mem hx hy
  · intro a x hx ih
    rw [δ.mul]
    exact H.add_mem (H.mul_mem_left _ ih) (H.mul_mem_right _ (h hx))

lemma logs_gen {z : ι → P.A} {δ : P.Diff}
    (d : ∀ i, δ (z i) ∈ gen z) : Logs δ (gen z) :=
  fun _ hx => diff_gen le_rfl d hx

lemma card_ne_add_one [Finite ι] (i : ι) :
    Nat.card {j // j ≠ i} + 1 = Nat.card ι := by
  classical
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe i)

/-! ## Exchange -/

variable [Finite ι]

lemma exchange_one {a : P.A} (w : ι → P.A)
    (h : H ⊔ gen w ≤ P.m) (ha : a ∈ H ⊔ gen w)
    {δ : P.Diff} (dH : Logs δ H) (da : δ a ∉ P.m) :
    ∃ i : ι, gen w ≤ H ⊔ van a ⊔ gen (fun j : {j // j ≠ i} => w j) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp ha
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun P.A).mp hy
  simp only [smul_eq_mul] at e
  have : ∃ i, IsUnit (b i) := by
    by_contra! hb
    apply da
    rw [← e, map_add, map_sum]
    refine P.m.add_mem (h (Submodule.mem_sup_left (dH hx))) (P.m.sum_mem fun i _ => ?_)
    rw [δ.mul]
    exact P.m.add_mem (P.m.mul_mem_right _ (hb i))
      (P.m.mul_mem_right _ (h (Submodule.mem_sup_right (mem_gen w i))))
  obtain ⟨i, hi⟩ := this
  let v : {j // j ≠ i} → P.A := fun j => w j
  let J := H ⊔ van a ⊔ gen v
  refine ⟨i, gen_le.mpr fun j => ?_⟩
  have hh : ∀ j : {j // j ≠ i}, w j ∈ J :=
    fun j => Submodule.mem_sup_right (mem_gen v j)
  by_cases hji : j ≠ i
  · exact hh ⟨j, hji⟩
  rw [not_ne_iff.mp hji]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at e
  have ha' : a ∈ J := Submodule.mem_sup_left (Submodule.mem_sup_right (mem_van _))
  have hx' : x ∈ J := Submodule.mem_sup_left (Submodule.mem_sup_left hx)
  have hs : ∑ j : {j // j ≠ i}, b j * w j ∈ J :=
    J.sum_mem fun j _ => J.mul_mem_left _ (hh j)
  rwa [← e, J.add_mem_iff_right hx', J.add_mem_iff_left hs,
    J.unit_mul_mem_iff_mem hi] at ha'

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Difference
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite differences and partial derivatives in étale coordinates; critical points

Given a regular function `g` on `X`, on `X ×_S X`, locally along the diagonal,

  `g(x₁) - g(x₂) = ∑ i, (zᵢ(x₁) - zᵢ(x₂)) uᵢ(x₁,x₂)`

for any given étale coordinates `z` over `S` (see `Chart.exists_difference`).
Restricting `uᵢ` to the diagonal yields the i-th partial derivative.
This gives an algebraic proof of regularity of the stalkwise-defined raw
partial derivatives (`Chart.regAt_derivRaw`).

We also introduce predicates `Critical` at local-ring-valued points, and
`Morse` meaning nondegenerate critical point at field-valued points (though
we state the definitions and some lemmas generally). These are phrased via
tangent vectors for ease of functoriality under base change and étale maps.
See `Chart.critical_iff`, `Chart.morse_iff` for coordinate descriptions.
-/

section
noncomputable section

open CategoryTheory Limits Filter Topology

universe u

namespace RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]
  {ι : Type*} {f : R →+* A} {z : ι → A}

lemma Tangent.apply_mem_pow (v : f.Tangent (RingHom.id A))
    {I : Ideal A} {a : A} {n : ℕ} (h : a ∈ I ^ (n + 1)) :
    v a ∈ I ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h
    refine Submodule.smul_induction_on h (fun b hb c hc ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    rw [smul_eq_mul, Tangent.leibniz]
    refine add_mem ?_ (Ideal.mul_mem_right _ _ hc)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hb (ih hc)

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Filtration
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Order in a clean flag

On a smooth subspace, consider order along a smaller smooth center.
We work in the ambient ring, representing the subspace by
its ideal `H` and the center by `C`. Here we define the filtration,
prove differential detection by the elementary Euler identity, and
prepare to show that order is additive.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C I J : Ideal P.A} {a b : P.A} {n m : ℕ}

def fil (H C : Ideal P.A) (n : ℕ) : Ideal P.A :=
  H ⊔ C ^ n

structure Sharp (H C : Ideal P.A) (n : ℕ) (a : P.A) : Prop where
  mem : a ∈ fil H C n
  notMem : a ∉ fil H C (n+1)

structure Flag (H C : Ideal P.A) : Prop where
  left : Neat H
  right : Neat C
  le : H ≤ C


lemma le_fil : H ≤ fil H C n := le_sup_left
lemma pow_le_fil : C ^ n ≤ fil H C n := le_sup_right

lemma fil_zero : fil H C 0 = ⊤ := by simp [fil, Ideal.one_eq_top]
lemma fil_top_left : fil ⊤ C n = ⊤ := top_sup_eq _
lemma fil_top_right : fil H ⊤ n = ⊤ := by rw [fil, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, sup_top_eq]

lemma fil_one (le : H ≤ C) : fil H C 1 = C := by rw [fil, pow_one, sup_eq_right.mpr le]
lemma Flag.fil_one (h : Flag H C) : fil H C 1 = C := Resolution.fil_one h.le

lemma fil_anti (h : n ≤ m) : fil H C m ≤ fil H C n :=
  sup_le_sup le_rfl (Ideal.pow_le_pow_right h)

lemma fil_mem_weaken (h : n ≤ m) (ha : a ∈ fil H C m) : a ∈ fil H C n := fil_anti h ha

lemma fil_le (le : H ≤ C) (hn : 0 < n) : fil H C n ≤ C :=
  (fil_anti hn).trans (fil_one le).le

lemma fil_mono (h : H ≤ I) (c : C ≤ J) : fil H C n ≤ fil I J n :=
  sup_le_sup h (Ideal.pow_right_mono c n)

lemma fil_mul : fil H C n * fil H C m ≤ fil H C (n+m) := by
  have hleft : H * (H ⊔ C ^ m) ≤ H := Ideal.mul_le_left
  have hright : C ^ n * H ≤ H := Ideal.mul_le_right
  unfold fil
  rw [Ideal.sup_mul, Ideal.mul_sup (C ^ n), pow_add]
  exact sup_le (hleft.trans le_sup_left) (sup_le (hright.trans le_sup_left) le_sup_right)

lemma mul_le_fil (hi : I ≤ fil H C n) (hj : J ≤ fil H C m) :
    I * J ≤ fil H C (n+m) :=
  (Ideal.mul_mono hi hj).trans fil_mul

lemma mul_mem_fil (ha : a ∈ fil H C n) (hb : b ∈ fil H C m) :
    a * b ∈ fil H C (n+m) :=
  fil_mul (Ideal.mul_mem_mul ha hb)

lemma power_le_fil (hi : I ≤ fil H C n) (r : ℕ) :
    I ^ r ≤ fil H C (r * n) := by
  induction r with
  | zero => rw [zero_mul, fil_zero]; exact le_top
  | succ r ih => rw [pow_succ, Nat.succ_mul]; exact mul_le_fil ih hi

lemma pow_mem_fil (ha : a ∈ fil H C n) (r : ℕ) :
    a ^ r ∈ fil H C (r * n) :=
  power_le_fil le_rfl r (Ideal.pow_mem_pow ha r)

lemma fil_succ : fil H C (n+1) = H ⊔ C * fil H C n := by
  unfold fil
  rw [pow_succ', Ideal.mul_sup, ← sup_assoc, sup_eq_left.mpr (Ideal.mul_le_right : C * H ≤ H)]

lemma map_fil {Q : Place k} (f : P.A →+* Q.A) :
    (fil H C n).map f = fil (H.map f) (C.map f) n := by
  unfold fil; rw [Ideal.map_sup, Ideal.map_pow]

lemma Logs.fil {δ : P.Diff} (h : Logs δ H)
    (ha : a ∈ fil H C (n+1)) : δ a ∈ Resolution.fil H C n := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add]
  exact Ideal.add_mem _ (le_fil (h hx)) (pow_le_fil (δ.apply_mem_pow hy))

lemma Sharp.proper (ha : Sharp H C n a) : C ≠ ⊤ := by
  intro e
  apply ha.notMem
  rw [e, fil_top_right]
  trivial

lemma sharp_zero_iff (le : H ≤ C) : Sharp H C 0 a ↔ a ∉ C := by
  constructor
  · intro h
    exact (fil_one le) ▸ h.notMem
  · intro h
    exact ⟨by rw [fil_zero]; trivial, by rw [fil_one le]; exact h⟩

lemma fil_gen_induction {ι : Type} {v : ι → P.A} (he : H ⊔ gen v = C) {p : P.A → Prop}
    (base : ∀ x ∈ H, p x) (step : ∀ i x, x ∈ fil H C n → p (v i * x))
    (add : ∀ x y, p x → p y → p (x+y))
    (ha : a ∈ fil H C (n+1)) : p a := by
  rw [fil_succ] at ha
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
  refine add _ _ (base x hx) ?_
  refine Submodule.smul_induction_on hy ?_ add
  intro r hr t ht
  rw [← he] at hr
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hr
  rw [smul_eq_mul, add_mul]
  refine add _ _ (base _ (H.mul_mem_right _ hu)) ?_
  revert t
  refine gen_induction (p := fun w => ∀ t ∈ fil H C n, p (w*t)) step ?_ ?_ ?_ hw
  · intro t _
    rw [zero_mul]
    exact base _ (H.zero_mem)
  · intro a b ha hb t ht
    rw [add_mul]
    exact add _ _ (ha t ht) (hb t ht)
  · intro a b _ hb t ht
    rw [mul_comm a, mul_assoc]
    exact hb _ (Ideal.mul_mem_left _ _ ht)

/-! ## Euler's identity -/

lemma euler {ι : Type} {v : ι → P.A} (he : H ⊔ gen v = C)
    (E : P.Diff) (hl : Logs E H) (hE : ∀ x, E x ∈ C) (hv : ∀ i, E (v i) = v i)
    (ha : a ∈ fil H C n) :
    E a - n*a ∈ fil H C (n+1) := by
  have le : H ≤ C := le_sup_left.trans he.le
  induction n generalizing a with
  | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero, fil_one le] using hE a
  | succ n ih =>
    refine fil_gen_induction he (p := fun a => E a - ((n+1 : ℕ) : P.A) * a ∈ fil H C (n+1+1))
      ?_ ?_ ?_ ha
    · intro x hx
      exact le_fil (H.sub_mem (hl hx) (H.mul_mem_left _ hx))
    · intro i x hx
      have : E (v i * x) - ((n+1 : ℕ) : P.A) * (v i * x) = (E x - n*x) * v i := by
        rw [E.mul, hv]
        push_cast <;> ring
      rw [this]
      refine mul_mem_fil (ih hx) ?_
      rw [fil_one le, ← he]
      exact Submodule.mem_sup_right (mem_gen v i)
    · intro x y hx hy
      rw [map_add, mul_add, add_sub_add_comm]
      exact Ideal.add_mem _ hx hy

/-! ## Products

Very roughly, a symbol killed in a product can be squared so as to
kill a derivative of the other factor, whose degree is lower.
Iterating, some power kills a nonzero scalar, so must vanish
(we check multiplication by scalars separately). This reduces to
excluding nilpotents, which we also do by induction.
-/

def reduced_sym (H C : Ideal P.A) (n : ℕ) (a : P.A) : Prop :=
  ∀ r, Sharp H C (r*n) (a^r)

/-! ## Separation and primality -/

/-! ## Order of an ideal -/

/-- Exact order `n`. -/
structure Grade (H C : Ideal P.A) (n : ℕ) (I : Ideal P.A) : Prop where
  le : I ≤ fil H C n
  not_le : ¬ I ≤ fil H C (n+1)

lemma Grade.exists_sharp (g : Grade H C n I) :
    ∃ a ∈ I, Sharp H C n a := by
  by_contra! hn
  apply g.not_le
  intro x hx
  by_contra hx'
  exact hn x hx ⟨g.le hx, hx'⟩

lemma Sharp.grade (ha : Sharp H C n a) (hi : I ≤ fil H C n) (hm : a ∈ I) :
    Grade H C n I :=
  ⟨hi, fun h => ha.notMem (h hm)⟩

lemma Grade.le_fil_iff (g : Grade H C n I) :
    I ≤ fil H C m ↔ m ≤ n :=
  ⟨fun h => not_lt.mp fun hn => g.not_le (h.trans (fil_anti hn)),
    fun h => g.le.trans (fil_anti h)⟩

lemma Grade.unique (g : Grade H C n I) (g' : Grade H C m I) : n = m :=
  (g'.le_fil_iff.mp g.le).antisymm (g.le_fil_iff.mp g'.le)

lemma Grade.not_le_left (g : Grade H C n I) : ¬ I ≤ H :=
  fun h => g.not_le (h.trans le_fil)

lemma Grade.sup_left (g : Grade H C n I) : Grade H C n (H ⊔ I) :=
  ⟨sup_le le_fil g.le, fun h => g.not_le (le_sup_right.trans h)⟩

lemma grade_van : Grade H C n (van a) ↔ Sharp H C n a :=
  ⟨fun g => ⟨van_le.mp g.le, mt van_le.mpr g.not_le⟩, fun h =>
    h.grade (van_le.mpr h.mem) (mem_van _)⟩

lemma grade_zero_iff (le : H ≤ C) : Grade H C 0 I ↔ ¬ I ≤ C := by
  conv_rhs => rw [← fil_one le]
  exact ⟨Grade.not_le, fun h => ⟨by rw [fil_zero]; exact le_top, h⟩⟩

lemma grade_top (le : H ≤ C) (ne : C ≠ ⊤) : Grade H C 0 ⊤ :=
  (grade_zero_iff le).mpr (mt top_unique ne)

/-! ## Order one -/

lemma sharp_one_of_diff (le : H ≤ C) (ha : a ∈ C)
    {δ : P.Diff} (hl : Logs δ H) (hd : δ a ∉ C) :
    Sharp H C 1 a := by
  refine ⟨by rw [fil_one le]; exact ha, fun hn => hd ?_⟩
  have := hl.fil hn
  rwa [fil_one le] at this

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Modulo
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace Same

section

variable {P : Place k} {H I J C : Ideal P.A} {n : ℕ}

lemma fil_iff (e : Same H I J) : I ≤ fil H C n ↔ J ≤ fil H C n :=
  e.le_iff le_fil

end

end Same

variable {E : Ideal R} {a t : R}

/-- An ambient principal ideal that cuts out a divisor modulo H. -/
def Cuts (H E : Ideal R) : Prop :=
  (∃ e, van e = E) ∧ H.quotBy E ≤ H

lemma mem_quotBy_van : a ∈ I.quotBy (van t) ↔ t * a ∈ I := by
  rw [van, Ideal.mem_quotBy_span_singleton, mul_comm]

namespace Cuts

lemma of_van (h : ∀ x, t * x ∈ H → x ∈ H) : Cuts H (van t) :=
  ⟨⟨_, rfl⟩, fun x hx => h x (mem_quotBy_van.mp hx)⟩

lemma of_prime (he : ∃ t, van t = E)
    (hp : H ≠ ⊤ → H.IsPrime) (hn : H ≠ ⊤ → ¬ E ≤ H) : Cuts H E := by
  obtain ⟨t, rfl⟩ := he
  apply of_van
  by_cases ne : H = ⊤
  · subst H; exact fun _ _ => trivial
  exact fun _ hx => ((hp ne).mem_or_mem hx).resolve_left (mt van_le.mpr (hn ne))

lemma exists_generator (h : Cuts H E) : ∃ t, van t = E := h.1

lemma cancel_mem (h : Cuts H E) (e : van t = E) (ha : t * a ∈ H) : a ∈ H := by
  subst E; exact h.2 (mem_quotBy_van.mpr ha)

lemma mul_mem_iff (h : Cuts H E) (e : van t = E) :
    t*a ∈ H ⊔ E*I ↔ a ∈ H ⊔ I := by
  subst E
  constructor
  · intro ha
    obtain ⟨x, hx, y, hy, eq⟩ := Submodule.mem_sup.mp ha
    obtain ⟨z, hz, rfl⟩ := mem_van_mul.mp hy
    refine Submodule.mem_sup.mpr
      ⟨a-z, h.cancel_mem rfl ?_, z, hz, sub_add_cancel _ _⟩
    rwa [mul_sub, ← eq, add_sub_cancel_right]
  · intro ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    exact Submodule.mem_sup.mpr ⟨t*x, H.mul_mem_left _ hx, t*y,
      mem_van_mul.mpr ⟨y, hy, rfl⟩, (mul_add ..).symm⟩

lemma quot_mul (h : Cuts H E) (I : Ideal R) : (H ⊔ E*I).quotBy E = H ⊔ I := by
  obtain ⟨t, rfl⟩ := h.1
  exact Ideal.ext fun _ => mem_quotBy_van.trans (h.mul_mem_iff rfl)

lemma cancel_le (h : Cuts H E) (hi : E * I ≤ H ⊔ E * J) : I ≤ H ⊔ J := by
  rw [← h.quot_mul, Ideal.le_quotBy_iff, mul_comm I]
  exact hi

lemma cancel (h : Cuts H E) (e : Same H (E*I) (E*J)) : Same H I J :=
  Same.of_le (h.cancel_le e.le) (h.cancel_le e.symm.le)

lemma cancel_eq (h : Cuts ⊥ E) (e : E*I = E*J) : I = J :=
  (h.cancel (Same.of_eq e)).bot

lemma mul (h : Cuts H I) (h' : Cuts H J) : Cuts H (I*J) := by
  obtain ⟨x, rfl⟩ := h.1
  obtain ⟨y, rfl⟩ := h'.1
  rw [← van_mul]
  apply of_van
  intro a ha
  rw [mul_assoc] at ha
  exact h'.cancel_mem rfl (h.cancel_mem rfl ha)

lemma top : Cuts H ⊤ := by
  rw [← van_one]; apply of_van; simp

lemma one : Cuts H 1 := by rw [Ideal.one_eq_top]; exact top

lemma pow (h : Cuts H E) (n : ℕ) : Cuts H (E^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma prod {ι : Type} (s : Finset ι) (I : ι → Ideal R) (h : ∀ i ∈ s, Cuts H (I i)) :
    Cuts H (∏ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Cuts

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Move
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local moves

A single permissible modification of the ambient space,
as seen between two places. For testing purposes this can
also be passive (`C = ⊤`), increasing dimension or localizing.

Here we study the strict transform (`strict`) of a subspace
containing the center and the way clean flags transform.
Compatibility with a given resolution problem will be
additional conditions on the center, not baked into `Move`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

structure Move (P Q : Place k) where
  C : Ideal P.A
  φ : P.A →+* Q.A
  neat : Neat C
  scalar : φ.comp P.scalar = Q.scalar
  passive : C = ⊤ → ∀ {ι : Type} [Finite ι] {z}, P.Coord z → Q.Coord (φ ∘ z : ι → Q.A)
  isLocal : C ≠ ⊤ → IsLocalHom φ
  changeCoord : C ≠ ⊤ → ∀ {ι κ : Type} [Finite ι] [Finite κ]
    {z : ι → P.A} {w : κ → P.A}, P.Coord (Sum.elim z w) → gen z = C →
    ∃ (i : ι) (v : ι → Q.A),
      Q.Coord (Sum.elim v (φ ∘ w)) ∧ van (v i) = C.map φ ∧ φ (z i) = v i ∧
      ∀ j, j ≠ i → φ (z j) = v i * v j

namespace Move

variable {P Q : Place k} (s : Move P Q)
  {H I J K : Ideal P.A} {c d : ℕ}

def E : Ideal Q.A := s.C.map s.φ

def strict (H : Ideal P.A) : Ideal Q.A :=
  (H.map s.φ).quotBy s.E


lemma E_passive (h : s.C = ⊤) : s.E = ⊤ := by rw [E, h, Ideal.map_top]

lemma map_proper [IsLocalHom s.φ] (ne : I ≠ ⊤) : I.map s.φ ≠ ⊤ :=
  le_m_iff.mp ((Ideal.map_mono (le_m ne)).trans (IsLocalRing.map_maximalIdeal_le _))

lemma E_proper (h : s.C ≠ ⊤) : s.E ≠ ⊤ :=
  letI := s.isLocal h
  s.map_proper h

lemma exists_ratio {t : P.A} (ht : t ∈ s.C) {e : Q.A} (he : van e = s.E) :
    ∃ t', s.φ t = e*t' :=
  mem_van_iff.mp (by rw [he]; exact Ideal.mem_map_of_mem _ ht)

lemma passive_clean (hs : s.C = ⊤) (h : Clean H c) : Clean (H.map s.φ) c := by
  by_cases he : H = ⊤
  · rw [he, Ideal.map_top]; exact clean_top
  obtain ⟨z, hz, rfl⟩ := h he
  rw [map_gen]; exact (s.passive hs hz).clean_fin

lemma coord_pick {ι κ τ : Type} {v : ι ⊕ κ → Q.A} {w : τ → Q.A}
    (h : Q.Coord (Sum.elim v w)) (i : κ) :
    Q.Coord (Sum.elim (Sum.elim (v ∘ Sum.inl) w) (fun _ : Unit => v (.inr i))) := by
  let f : (ι ⊕ τ) ⊕ Unit → (ι ⊕ κ) ⊕ τ :=
    Sum.elim (Sum.elim (fun x => .inl (.inl x)) Sum.inr)
      (fun _ => .inl (.inr i))
  have inj : Function.Injective f := by
    rintro ((_|_)|⟨⟩) ((_|_)|⟨⟩) <;> simp [f]
  convert h.restrict inj using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  rcases x with ((_|_)|⟨⟩) <;> rfl

/-! ## Controlled transform -/

def ctrl (H : Ideal P.A) (n : ℕ) (I : Ideal P.A) : Ideal Q.A :=
  (s.strict H ⊔ I.map s.φ).quotBy (s.E ^ n)

/-- Transformation law (doesn't require adding the subspace ideal). -/
def Carries (H : Ideal P.A) (n : ℕ) (I : Ideal P.A) (I' : Ideal Q.A) : Prop :=
  Same (s.strict H) (I.map s.φ) (s.E ^ n * I')

variable {n m : ℕ} {I' J' : Ideal Q.A}

lemma carries_map : s.Carries H 0 I (I.map s.φ) := by
  unfold Carries; rw [pow_zero, one_mul]

namespace Carries

variable {s}

lemma same (hc : s.Carries H n I I') : Same (s.strict H) (I.map s.φ) (s.E ^ n * I') := hc

lemma mul (hc : s.Carries H n I I') (hc' : s.Carries H m J J') :
    s.Carries H (n+m) (I*J) (I'*J') := by
  unfold Carries
  rw [Ideal.map_mul, pow_add, mul_mul_mul_comm]
  exact hc.same.mul hc'.same

lemma pow (hc : s.Carries H n I I') (r : ℕ) :
    s.Carries H (r*n) (I^r) (I'^r) := by
  unfold Carries
  rw [Ideal.map_pow, mul_comm r, pow_mul, ← mul_pow]
  exact hc.same.pow _

lemma sup (hc : s.Carries H n I I') (hc' : s.Carries H n J J') :
    s.Carries H n (I ⊔ J) (I' ⊔ J') := by
  unfold Carries
  rw [Ideal.map_sup, Ideal.mul_sup]
  exact hc.same.sup hc'.same

lemma finset_sup {ι : Type} (t : Finset ι)
    (I : ι → Ideal P.A) (I' : ι → Ideal Q.A)
    (hc : ∀ i ∈ t, s.Carries H n (I i) (I' i)) :
    s.Carries H n (t.sup I) (t.sup I') := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Carries, Same]
  | insert i t hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (hc i (by simp)).sup (ih fun j hj => hc j (Finset.mem_insert_of_mem hj))

lemma drop (hc : s.Carries H n I I') (hm : m ≤ n) :
    s.Carries H m I (s.E ^ (n-m) * I') := by
  unfold Carries
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
  exact hc

end Carries

/-! ## Compatibility with clean orders -/

end Move

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Border
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normal crossings border

We use a label for each hypersurface of the border. An elementary
step retains all labels (as strict transforms) and appends a new
label for the exceptional divisor, even when empty. In particular
we have an unambiguous notion of the old border.

When studying a resolution problem carried by a smooth subspace,
some labels are frozen: the subspace is contained in those walls
and transverse to the rest. Centers can be thought of as the
same sort of subspace.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

@[ext]
structure Border (P : Place k) where
  n : ℕ
  wall : ℕ → Ideal P.A
  past : ∀ i, n ≤ i → wall i = ⊤
  clean : ∀ T : Finset ℕ, Clean (T.sup wall) T.card

variable {P Q : Place k} {H C I J : Ideal P.A} {c d : ℕ}
  {F S T : Finset ℕ} {i : ℕ}

namespace Border

variable (B : Border P)

def labels : Finset ℕ := Finset.range B.n

def zone (T : Finset ℕ) : Ideal P.A := T.sup B.wall

lemma mem_labels : i ∈ B.labels ↔ i < B.n := Finset.mem_range

lemma old (hi : B.wall i ≠ ⊤) : i ∈ B.labels :=
  B.mem_labels.mpr (not_le.mp fun hn => hi (B.past i hn))

lemma zone_empty : B.zone ∅ = ⊥ := rfl

lemma zone_singleton (i : ℕ) : B.zone {i} = B.wall i := by simp [zone]

lemma zone_union (S T : Finset ℕ) : B.zone (S ∪ T) = B.zone S ⊔ B.zone T :=
  Finset.sup_union


lemma zone_mono (h : S ⊆ T) : B.zone S ≤ B.zone T := Finset.sup_mono h

lemma le_zone (hi : i ∈ T) : B.wall i ≤ B.zone T := Finset.le_sup hi

lemma zone_le : B.zone T ≤ I ↔ ∀ i ∈ T, B.wall i ≤ I := Finset.sup_le_iff

lemma clean_zone (T : Finset ℕ) : Clean (B.zone T) T.card := B.clean T

lemma clean_wall (i : ℕ) : Clean (B.wall i) 1 := by
  simpa only [zone_singleton, Finset.card_singleton] using B.clean_zone {i}

open Classical in
def active : Finset ℕ := B.labels.filter fun i => B.wall i ≠ ⊤

lemma mem_active : i ∈ B.active ↔ B.wall i ≠ ⊤ := by
  rw [active, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨B.old h, h⟩⟩

lemma active_subset : B.active ⊆ B.labels := Finset.filter_subset ..

lemma zone_proper : B.zone T ≠ ⊤ ↔ T ⊆ B.active := by
  rw [← le_m_iff, zone_le]
  simp only [le_m_iff, ← mem_active]
  exact ⟨fun h _ => h _, fun h _ hi => h hi⟩

/-- Open stratum (no border). -/
def Bare : Prop := ∀ i, B.wall i = ⊤

end Border

variable {B : Border P}

/-- Transverse to all strata away from an excluded set F of labels. -/
def Meets (B : Border P) (F : Finset ℕ) (H : Ideal P.A) (c : ℕ) : Prop :=
  ∀ T, Disjoint F T → Clean (H ⊔ B.zone T) (c + T.card)

/-- The subspace fits into the border with frozen labels F. -/
structure Fits (B : Border P) (F : Finset ℕ) (H : Ideal P.A) (c : ℕ) : Prop where
  labels : F ⊆ B.labels
  le : B.zone F ≤ H
  meets : Meets B F H c

lemma meets_iff : Meets B F H c ↔
    ∀ T ⊆ B.active, Disjoint F T → Clean (H ⊔ B.zone T) (c + T.card) := by
  refine ⟨fun h T _ hd => h T hd, fun h T hd => ?_⟩
  by_cases hn : B.zone T = ⊤
  · rw [hn, sup_top_eq]; exact clean_top
  exact h T (B.zone_proper.mp hn) hd

lemma meets_of_subset (hs : B.active ⊆ F) (h : Clean H c) : Meets B F H c := by
  rw [meets_iff]
  intro T ht hd
  have he : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun i hi => Finset.disjoint_left.mp hd (hs (ht hi)) hi
  rw [he, B.zone_empty, sup_bot_eq, Finset.card_empty, add_zero]
  exact h

lemma meets_top : Meets B F ⊤ c := by
  intro T _
  rw [top_sup_eq]
  exact clean_top

lemma fits_top (h : F ⊆ B.labels) : Fits B F ⊤ c :=
  ⟨h, le_top, meets_top⟩

lemma fits_bot : Fits B ∅ ⊥ 0 where
  labels := Finset.empty_subset _
  le := le_rfl
  meets T _ := by rw [bot_sup_eq, zero_add]; exact B.clean_zone T

lemma fits_max (h : Clean P.m c) : Fits B B.active P.m c :=
  ⟨B.active_subset, le_m (B.zone_proper.mpr le_rfl), meets_of_subset le_rfl h⟩

namespace Meets

lemma mono_active (h : Meets B F H c) (le : F ∩ B.active ⊆ S) : Meets B S H c := by
  refine meets_iff.mpr fun T ht hd => h T (Finset.disjoint_left.mpr fun i hi hit => ?_)
  exact Finset.disjoint_left.mp hd (le (Finset.mem_inter.mpr ⟨hi, ht hit⟩)) hit

lemma mono (h : Meets B F H c) (le : F ⊆ S) : Meets B S H c :=
  h.mono_active ((Finset.inter_subset_left).trans le)

lemma clean (h : Meets B F H c) : Clean H c := by
  simpa only [B.zone_empty, sup_bot_eq, Finset.card_empty, add_zero] using h ∅ (by simp)

lemma clean_wall (h : Meets B F H c) (hi : i ∉ F) :
    Clean (H ⊔ B.wall i) (c+1) := by
  simpa only [B.zone_singleton, Finset.card_singleton] using
    h {i} (Finset.disjoint_singleton_right.mpr hi)

lemma zone (h : Meets B F H c) (hd : Disjoint F S) :
    Meets B (F ∪ S) (H ⊔ B.zone S) (c + S.card) := by
  intro T ht
  rw [Finset.disjoint_union_left] at ht
  rw [sup_assoc, ← B.zone_union, Nat.add_assoc, ← Finset.card_union_of_disjoint ht.2]
  exact h _ (Finset.disjoint_union_right.mpr ⟨hd, ht.1⟩)

end Meets

namespace Fits

lemma clean (h : Fits B F H c) : Clean H c := h.meets.clean

lemma neat (h : Fits B F H c) : Neat H := h.clean.neat

lemma wall_le (h : Fits B F H c) (hi : i ∈ F) : B.wall i ≤ H :=
  (B.le_zone hi).trans h.le

lemma active (h : Fits B F H c) (ne : H ≠ ⊤) : F ⊆ B.active :=
  B.zone_proper.mp (proper_of_le h.le ne)

lemma zone (h : Fits B F H c) (hs : S ⊆ B.labels) (hd : Disjoint F S) :
    Fits B (F ∪ S) (H ⊔ B.zone S) (c + S.card) where
  labels := Finset.union_subset h.labels hs
  le := by rw [B.zone_union]; exact sup_le_sup h.le le_rfl
  meets := h.meets.zone hd

lemma wall (h : Fits B F H c) (old : i ∈ B.labels) (hi : i ∉ F) :
    Fits B (insert i F) (H ⊔ B.wall i) (c+1) := by
  simpa [B.zone_singleton] using h.zone (Finset.singleton_subset_iff.mpr old)
    (Finset.disjoint_singleton_right.mpr hi)

end Fits

/-! ## Crossing a border with a move -/

namespace Border

def after (B : Border P) (s : Move P Q) (S : Finset ℕ) (i : ℕ) : Ideal Q.A :=
  if i = B.n then s.E
  else if i ∈ S then s.strict (B.wall i)
  else (B.wall i).map s.φ

def Center (B : Border P) (S : Finset ℕ) (C : Ideal P.A) : Prop :=
  ∃ c, Fits B S C c


namespace Center

lemma labels (h : B.Center S C) : S ⊆ B.labels := h.choose_spec.labels
lemma neat (h : B.Center S C) : Neat C := h.choose_spec.neat
lemma wall_le (h : B.Center S C) (hi : i ∈ S) : B.wall i ≤ C := h.choose_spec.wall_le hi

end Center

lemma center_top (h : S ⊆ B.labels) : B.Center S ⊤ :=
  ⟨0, fits_top h⟩

variable {s : Move P Q}

lemma Center.after_strict (hc : B.Center S s.C) (hi : i ∈ S) :
    B.after s S i = s.strict (B.wall i) := by
  rw [after, ite_eq_right (B.mem_labels.mp (hc.labels hi)).ne, ite_eq_left hi]

lemma after_zone_map (s : Move P Q) (hd : Disjoint S T) (hn : B.n ∉ T) :
    T.sup (B.after s S) = (B.zone T).map s.φ := by
  simp only [zone, Finset.sup_eq_iSup, Ideal.map_iSup]
  refine iSup_congr fun i => iSup_congr fun hi => ?_
  rw [after, ite_eq_right (show i ≠ B.n from fun e => hn (e ▸ hi)),
    ite_eq_right (Finset.disjoint_right.mp hd hi)]

end Border

structure Cross (B : Border P) (B' : Border Q) (s : Move P Q) (S : Finset ℕ) : Prop where
  center : B.Center S s.C
  next : B'.n = B.n + 1
  wall : B'.wall = B.after s S

variable {B' : Border Q} {s : Move P Q}

namespace Cross

lemma labels (x : Cross B B' s S) : B.labels ⊆ B'.labels := by
  rw [Border.labels, Border.labels, x.next]
  exact Finset.range_mono (Nat.le_succ _)

lemma new (x : Cross B B' s S) : B'.wall B.n = s.E := by
  rw [x.wall, Border.after, ite_eq_left rfl]

lemma strict (x : Cross B B' s S) (hi : i ∈ S) : B'.wall i = s.strict (B.wall i) := by
  rw [x.wall, x.center.after_strict hi]

lemma map (x : Cross B B' s S) (hn : i ≠ B.n) (hi : i ∉ S) :
    B'.wall i = (B.wall i).map s.φ := by
  rw [x.wall, Border.after, ite_eq_right hn, ite_eq_right hi]

end Cross

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Derivative
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivative ideals

Build derivative ideals relative to a clean space, for the coefficient
step of resolution. They detect order; also a division lemma along
a hypersurface of contact.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C I J : Ideal P.A} {a b : P.A}
  {n m : ℕ} {δ : P.Diff}

def D (H I : Ideal P.A) : Ideal P.A :=
  I ⊔ Ideal.span {b | ∃ δ : P.Diff, Logs δ H ∧ ∃ a ∈ I, δ a = b}

def jets (H : Ideal P.A) (n : ℕ) : Ideal P.A → Ideal P.A :=
  (D H)^[n]

lemma le_D : I ≤ D H I := le_sup_left

lemma Logs.mem_D (hl : Logs δ H) (ha : a ∈ I) : δ a ∈ D H I :=
  Submodule.mem_sup_right (Ideal.subset_span ⟨δ, hl, a, ha, rfl⟩)

lemma D_le (h : I ≤ J)
    (hd : ∀ δ : P.Diff, Logs δ H → ∀ a ∈ I, δ a ∈ J) :
    D H I ≤ J :=
  sup_le h (Ideal.span_le.mpr (by rintro _ ⟨δ, hl, a, ha, rfl⟩; exact hd δ hl a ha))

lemma D_mono (h : I ≤ J) : D H I ≤ D H J :=
  D_le (h.trans le_D) fun _ hl _ ha => hl.mem_D (h ha)

lemma D_le_fil (hi : I ≤ fil H C (n+1)) : D H I ≤ fil H C n :=
  D_le (hi.trans (fil_anti (Nat.le_succ _))) fun _ hl _ ha => hl.fil (hi ha)


lemma jets_succ : jets H (n+1) I = D H (jets H n I) :=
  Function.iterate_succ_apply' ..

lemma jets_add : jets H (n+m) I = jets H n (jets H m I) :=
  Function.iterate_add_apply ..

lemma le_jets : I ≤ jets H n I := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [jets_succ]; exact ih.trans le_D

lemma jets_step (hn : n ≤ m) : jets H n I ≤ jets H m I := by
  rw [← Nat.sub_add_cancel hn, jets_add]
  exact le_jets

lemma jets_le_fil (hi : I ≤ fil H C m) (n : ℕ) :
    jets H n I ≤ fil H C (m-n) := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    rcases lt_or_ge n m with hn|hn
    · rw [jets_succ]
      apply D_le_fil
      rwa [show m-(n+1)+1 = m-n by omega]
    · rw [Nat.sub_eq_zero_of_le (hn.trans (Nat.le_succ _)), fil_zero]
      exact le_top

lemma Logs.mem_D_of_pow (hl : Logs δ H) (u : IsUnit (δ a))
    (ha : a ^ (n+1) ∈ I) : a ^ n ∈ D H I := by
  have := hl.mem_D ha
  rwa [δ.pow_step, mul_comm _ (δ a), Ideal.unit_mul_mem_iff_mem _ u,
    Ideal.unit_mul_mem_iff_mem _ (P.isUnit_cast (Nat.succ_ne_zero _))] at this

lemma Logs.mem_jets_of_pow (hl : Logs δ H) (u : IsUnit (δ a))
    (ha : a ^ n ∈ I) : a ∈ jets H (n-1) I := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero] at ha
    exact le_jets (by rw [I.eq_top_iff_one.mpr ha]; trivial)
  | succ n ih =>
    cases n with
    | zero => rw [pow_one] at ha; exact ha
    | succ n =>
      change a ∈ jets H n (D H I)
      exact ih (hl.mem_D_of_pow u ha)

/-! ## Division lemma -/

/-- Testing an order threshold, using restriction and one derivative
in a direction normal to the section. -/
lemma mem_fil_of_section (hl : Logs δ H) {t : P.A} (u : IsUnit (δ t)) (ht : t ∈ C)
    (sec : a ∈ fil (H ⊔ van t) C (n+1))
    (hd : δ a ∈ fil H C n) :
    a ∈ fil H C (n+1) := by
  have ht1 : t ∈ fil H C 1 := pow_le_fil (by simpa)
  let K := fil H C (n+1)
  suffices hh : ∀ r : ℕ, a ∈ K ⊔ van (t ^ (r+1)) by
    have hle : K ⊔ van (t ^ (n+1)) ≤ K :=
      sup_le le_rfl (van_le.mpr (pow_le_fil (Ideal.pow_mem_pow ht _)))
    exact hle (hh n)
  intro r
  induction r with
  | zero =>
    simpa only [zero_add, pow_one, K, fil, sup_right_comm H (van t)] using sec
  | succ r ih =>
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp ih
    obtain ⟨z,rfl⟩ := mem_van_iff.mp hy
    rw [← e, map_add, Ideal.add_mem_iff_right _ (hl.fil hx)] at hd
    rw [← e]
    apply Ideal.add_mem _ (Submodule.mem_sup_left hx)
    -- Euler identity modulo a higher power of t.
    apply (Ideal.unit_mul_mem_iff_mem _ ((P.isUnit_cast (Nat.succ_ne_zero r)).mul u)).mp
    have eq : (((r+1 : ℕ) : P.A) * δ t) * (t^(r+1) * z) =
        δ (t^(r+1) * z) * t - t^(r+1+1) * δ z := by
      rw [δ.mul, δ.pow_step]
      ring
    rw [eq]
    exact Ideal.sub_mem _
      (Submodule.mem_sup_left (mul_mem_fil hd ht1))
      (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (mem_van _)))

lemma test_sequence_of_section (hl : Logs δ H) {t : P.A} (u : IsUnit (δ t)) (ht : t ∈ C)
    (K : ℕ → Ideal P.A)
    (hd : ∀ i : ℕ, i+1 < m → ∀ a ∈ K i, δ a ∈ K i ⊔ K (i+1))
    (sec : ∀ i, i < m → K i ≤ fil (H ⊔ van t) C (m-i)) :
    K 0 ≤ fil H C m := by
  suffices ∀ n i, i+n ≤ m → K i ≤ fil H C n by
    exact this _ _ (by omega)
  intro n
  induction n with
  | zero => intro i _; rw [fil_zero]; exact le_top
  | succ n ih =>
    intro i hi a ha
    apply mem_fil_of_section hl u ht (fil_mem_weaken (by omega) (sec i (by omega) ha))
    by_cases hn : n = 0
    · rw [hn, fil_zero]; trivial
    exact sup_le (ih i (by omega)) (ih (i+1) (by omega)) (hd i (by omega) a ha)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Disjoint
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

attribute [local instance] sigma_open

attribute [local instance] sigma_closed

lemma sigma_raw (s : ∀ i, (X i).Raw) :
    ∃ t : (∐ X).Raw, ∀ i, (Sigma.ι X i).rawMap t = s i := by
  have h (y : (∐ X :)) : ∃ a, ∀ i x e, (Sigma.ι X i).mapOs' x y e a = s i x := by
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    obtain ⟨a,ha⟩ := ((Sigma.ι X i).bijective_mapOs x).surjective (s i x)
    refine ⟨a,fun j z e => ?_⟩
    cases (sigmaι_eq_iff ..).mp e
    exact ha
  choose t ht using h
  exact ⟨t, fun i => funext fun x => ht _ _ _ rfl⟩

lemma sigma_raw_unit (s : ∀ i, (X i).Rawˣ) :
    ∃ t : (∐ X).Rawˣ, ∀ i, (Sigma.ι X i).rawMap t = (s i).val := by
  obtain ⟨t,ht⟩ := sigma_raw fun i => (s i).val
  have u : IsUnit t := by
    refine Pi.isUnit_iff.mpr fun y => ?_
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    apply (isUnit_map_iff ((Sigma.ι X i).mapOs x) _).mp
    change IsUnit ((Sigma.ι X i).rawMap t x)
    rw [ht]
    exact Pi.isUnit_iff.mp (s i).isUnit x
  exact ⟨u.unit,ht⟩

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Geom
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

def site {x : X} (h : π.SmoothAt x) : Place k := ⟨X, x, π, h⟩

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Lift
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifting derivations through moves

If `e` is exceptional, the multiple `e δ` of each derivation lifts.
This gives the two inclusions needed for the coefficient-ideal step:

* transforming derivatives gives part of the derivative ideal
  for the transformed problem;
* differential containments between adjacent coefficient levels
  persist in lifted directions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {H C I J K : Ideal P.A}
  {δ : P.Diff} {δ' : Q.Diff}

structure DiffIn (δ : P.Diff) (I J : Ideal P.A) : Prop where
  le : I ≤ J
  send : ∀ ⦃a⦄, a ∈ I → δ a ∈ J

lemma Logs.diffIn (h : Logs δ I) : DiffIn δ I I := ⟨le_rfl, h⟩

namespace DiffIn

lemma mono (h : DiffIn δ I J) (hj : J ≤ K) : DiffIn δ I K :=
  ⟨h.le.trans hj, fun _ hx => hj (h.send hx)⟩

lemma sup (h : DiffIn δ I K) (h' : DiffIn δ J K) : DiffIn δ (I ⊔ J) K := by
  refine ⟨sup_le h.le h'.le, fun x hx => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact K.add_mem (h.send ha) (h'.send hb)

lemma add (h : DiffIn δ I J) (hl : Logs δ H) : DiffIn δ (H ⊔ I) (H ⊔ J) :=
  (hl.diffIn.mono le_sup_left).sup (h.mono le_sup_right)


lemma mul (h : DiffIn δ I J) (hl : Logs δ H) : DiffIn δ (H*I) (H*J) := by
  refine ⟨Ideal.mul_mono le_rfl h.le, fun x hx => ?_⟩
  refine Submodule.smul_induction_on (p := fun x => δ x ∈ H*J) hx ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul, δ.mul, mul_comm b]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul ha (h.send hb))
      (Ideal.mul_mem_mul (hl ha) (h.le hb))
  · intro x y hx hy
    rw [map_add]; exact Ideal.add_mem _ hx hy

lemma of_map {J' : Ideal Q.A} (φ : P.A →+* Q.A)
    (le : I.map φ ≤ J') (h : ∀ x ∈ I, δ' (φ x) ∈ J') :
    DiffIn δ' (I.map φ) J' := by
  let v := fun x : I => φ x.val
  have eq : I.map φ = gen v := by
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr fun x hx => mem_gen v ⟨x,hx⟩
    · exact gen_le.mpr fun x => Ideal.mem_map_of_mem _ x.2
  rw [eq] at le ⊢
  exact ⟨le, fun _ => diff_gen le (fun x => h _ x.2)⟩

end DiffIn

lemma Logs.pow (hl : Logs δ H) (n : ℕ) : Logs δ (H^n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact fun _ _ => trivial
  | succ n ih => rw [pow_succ]; exact (hl.diffIn.mul ih).send

namespace Move

variable (s : Move P Q)

structure Lifts (e : Q.A) (δ : P.Diff) (δ' : Q.Diff) : Prop where
  exceptional : van e = s.E
  eq : ∀ a, δ' (s.φ a) = e * s.φ (δ a)

variable {e : Q.A}

variable {s}

lemma Lifts.mem (hd : s.Lifts e δ δ') : e ∈ s.E :=
  van_le.mp hd.exceptional.le

lemma Lifts.logs (hd : s.Lifts e δ δ') : Logs δ' s.E :=
  (DiffIn.of_map (I := s.C) s.φ le_rfl fun x _ => by
    rw [hd.eq]; exact Ideal.mul_mem_right _ _ hd.mem).send

end Move

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Problem
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The resolution game at a place

A problem records two ideals: ambient equations for a smooth subspace,
and a marked ideal on it (represented upstairs). Two problems are
equivalent if they have the same permissible centers and this remains
true after any sequence of permissible moves.

This local formulation means we need only elementary places and moves,
even though the equivalence ultimately serves a global glueing role.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

@[ext]
structure Problem (P : Place k) (m : ℕ+) where
  H : Ideal P.A
  I : Ideal P.A
  le : H ≤ I

variable {P Q : Place k} {m n : ℕ+}
  {B : Border P} {B' : Border Q} {c : ℕ} {F S : Finset ℕ}
  {p : Problem P m} {q : Problem P n} {s : Move P Q}
  {C : Ideal P.A}

namespace Problem

variable (p)

/-- The order condition along a center. -/
structure Accept (C : Ideal P.A) : Prop where
  le : p.H ≤ C
  order : p.I ≤ fil p.H C m

/-- We are on the cosupport. -/
abbrev Hit := p.Accept P.m

lemma accepts_top : p.Accept ⊤ := ⟨le_top, by rw [fil_top_right]; exact le_top⟩


lemma accept_one_iff (p : Problem P 1) : p.Accept C ↔ p.I ≤ C := by
  constructor
  · intro a; exact a.order.trans (fil_one a.le).le
  · intro h
    have e := p.le.trans h
    exact ⟨e, h.trans (fil_one e).ge⟩

variable {p}

lemma Accept.mono (a : p.Accept C) {K : Ideal P.A} (le : C ≤ K) : p.Accept K :=
  ⟨a.le.trans le, a.order.trans (fil_mono le_rfl le)⟩

lemma Accept.sub (a : p.Accept C) : p.I ≤ C := a.order.trans (fil_le a.le m.pos)

lemma Accept.flag (a : p.Accept C) (h : Neat p.H) (hc : Neat C) : Flag p.H C :=
  ⟨h, hc, a.le⟩

lemma Accept.hit (a : p.Accept C) (ne : C ≠ ⊤) : p.Hit :=
  a.mono (le_m ne)

lemma Hit.proper (a : p.Hit) : p.H ≠ ⊤ := le_m_iff.mp a.le
lemma Hit.proper_I (a : p.Hit) : p.I ≠ ⊤ := le_m_iff.mp a.sub

def Simple (p : Problem P m) : Prop := p.H ≠ ⊤ → ¬ p.I ≤ fil p.H P.m (m+1)

lemma simple_iff : p.Simple ↔ (p.Hit → Grade p.H P.m m p.I) := by
  refine ⟨fun h a => ⟨a.order, h a.proper⟩, fun h ne le => ?_⟩
  exact (h ⟨le_m ne, le.trans (fil_anti (Nat.le_succ _))⟩).not_le le

/-- Exact test case: an actual smooth ideal raised to the marking power. -/
structure Pure (p : Problem P m) (W : Ideal P.A) : Prop where
  neat : Neat W
  le : p.H ≤ W
  eq : p.I = fil p.H W m

/-- Auxiliary constraint on centers used by the algorithm. -/
def Shield (p : Problem P m) (B : Border P) (C : Ideal P.A) : Prop :=
  B.Bare → C ≠ ⊤ → ∀ W, p.Pure W → C = W

variable {W : Ideal P.A}

lemma Pure.accept (hp : p.Pure W) : p.Accept W := ⟨hp.le, hp.eq.le⟩

end Problem

abbrev Simulation (k : Type) [Field k] [CharZero k] (m n : ℕ+) :=
  ∀ {P : Place k}, Border P → Problem P m → Problem P n → Prop

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Order
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Order detected by similarity

Complete the Hironaka trick by providing the probes for
places of schemes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scheme.{0}} {π : X ⟶ Sp k} {f : Y ⟶ X}
  {x : X} {y : Y} {P : Place k}

lemma principal {R : Type} [CommRing R] {H T : Ideal R} (h : Cuts H T) :
    PrincipalCartier ((H ⊔ T).map (Ideal.Quotient.mk H)) := by
  obtain ⟨a, rfl⟩ := h.exists_generator
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, map_van]
  refine ⟨_, mem_nonZeroDivisors_iff_left.mpr ?_, rfl⟩
  intro b
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  exact h.cancel_mem rfl

lemma cuts_bot {R : Type} [CommRing R] {I : Ideal R}
    (h : PrincipalCartier I) : Cuts ⊥ I := by
  obtain ⟨a,ha,rfl⟩ := h
  exact Cuts.of_van (mem_nonZeroDivisors_iff_left.mp ha)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Spec
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resolution of singularities: interface

For smooth `U` immersed (e.g., open) in quasi-projective `X` over a field
of characteristic zero, we can construct a projective morphism `Y → X`
restricting to an isomorphism over `U`, with `Y` smooth and the complement
of `U` a **strict** normal crossings boundary. We can also accommodate an
existing SNC divisor on `U`.

Variants include SNC projective compactification of smooth affine `U`
with boundary supporting an ample divisor (here stated by requiring the
boundary be the set-theoretic intersection with a hyperplane).
-/

section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Resolution

variable {U X : Scheme.{0}} {k : Type} [Field k]

/-- A smooth quasi-projective model with strict normal crossings boundary. -/
structure Model (u : U ⟶ Sp k) where
  Y : Scheme.{0}
  π : Y ⟶ Sp k
  [quasiProjective : IsQuasiProjective π]
  j : U ⟶ Y
  [openImm : IsOpenImmersion j]
  «over» : j ≫ π = u
  dense : DenseRange j
  n : ℕ
  V : Fin n → Y.IdealSheafData
  snc : π.SNC V
  irreducible (i : Fin n) : IsIrreducible ((V i).support : Set Y)
  range (y : Y) : y ∈ Set.range j ↔ ∀ i, y ∉ (V i).support

attribute [instance] Model.quasiProjective Model.openImm

namespace Model

variable {u : U ⟶ Sp k} (M : Model u)

instance instSmoothπ : Smooth M.π := M.snc.smooth

/-- Existing boundary components can be extended so that horizontal
and vertical divisors together have strict normal crossings. -/
def Extends {ι : Type} (D : ι → U.IdealSheafData) : Prop :=
  ∃ H : ι → M.Y.IdealSheafData,
    (∀ i, (H i).comap M.j = D i) ∧ M.π.SNC (Sum.elim H M.V)

/-- The boundary is set-theoretically a hyperplane section for some embedding. -/
def Hyperplane : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : M.Y ⟶ PSpace ι) (i : ι),
    IsClosedImmersion (Limits.prod.lift M.π g) ∧
    ∀ y : M.Y, g y ∈ PSpace.chart i ↔ y ∈ Set.range M.j

end Model

end Resolution

open Resolution

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Scheme_Normalize
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalizing in an extension field

Over a field of characteristic zero we show normalization of a scheme
locally of finite type in a finitely generated field is finite. It's
normal; hence, in dimension at most one, smooth.

Main results here:
* `Scheme.Hom.finite_fromNormalization`, `normal_normalization`,
  `smooth_fromNormalization_comp` and `essFiniteType_of_residue`.

Along the way:
* `IntermediateField.fg_of_essFiniteType` via effective descent
  (field recovered as a tensor equalizer) and Noetherianity.
* `RingHom.IsIntegral.finite_of_into_field` by Noether normalization.
* `strictMono_of_locallyQuasiFinite`, `dim_le_of_locallyQuasiFinite` and
  `smooth_of_dim_le_one` for normal schemes.
-/

section

open scoped TensorProduct

open Function

namespace RingHom.IsIntegral
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

theorem finite_aux
    [IsDomain A] [CharZero A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [Algebra A B] [Algebra A K] [Algebra.IsIntegral A B] [Algebra.EssFiniteType A K]
    (hi : Injective (algebraMap A K)) (g : B →ₐ[A] K) (hg : Injective g) :
    Module.Finite A B := by
  let F := FractionRing A
  let := (IsFractionRing.lift (K := F) hi).toAlgebra
  have : IsScalarTower A F K := .of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hi x).symm
  have := Algebra.EssFiniteType.of_comp A F K
  have := IntermediateField.finite_algebraicClosure F K
  let E := algebraicClosure F K
  have := IsIntegralClosure.finite A F E (integralClosure A E)
  let g' : B →ₐ[A] E := g.codRestrict (E.toSubalgebra.restrictScalars A) fun b =>
    mem_algebraicClosure_iff.mpr
      (((Algebra.IsIntegral.isIntegral (R := A) b).map g).tower_top.isAlgebraic)
  let g'' := g'.codRestrict (integralClosure A E) fun b =>
    (Algebra.IsIntegral.isIntegral (R := A) b).map g'
  exact .of_injective g''.toLinearMap fun _ _ h => hg (congrArg (fun b => b.val.val) h)

theorem finite_normal
    [IsDomain A] [CharZero A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    {f : A →+* B} {g : B →+* K} (hf : f.IsIntegral) (hg : Injective g) (hi : Injective f)
    (he : (g.comp f).EssFiniteType) :
    f.Finite := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf⟩
  have : Algebra.EssFiniteType A K := he
  exact finite_aux (hg.comp hi) ⟨g, fun _ => rfl⟩ hg

variable {k : Type*} [Field k] [CharZero k]

theorem finite_of_into_field {f : A →+* B} (hf : f.IsIntegral) {g : B →+* K}
    {u : k →+* A} (hu : u.FiniteType) (hg : Injective g)
    (he : (g.comp (f.comp u)).EssFiniteType) :
    f.Finite := by
  let Y := f.range
  let i := Y.subtype
  have hi : i.IsIntegral := tower_top (f := f.rangeRestrict) i hf
  let := (f.rangeRestrict.comp u).toAlgebra
  have := (g.comp i).domain_nontrivial
  have hf' : f.rangeRestrict.Finite := .of_surjective _ f.rangeRestrict_surjective
  have : Algebra.FiniteType k Y := hf'.to_finiteType.comp hu
  obtain ⟨s, a, ha, ha'⟩ := exists_integral_inj_algHom_of_fg k Y
  suffices i.Finite from this.comp hf'
  apply Finite.of_comp_finite (f := a.toRingHom)
  apply finite_normal (RingHom.IsIntegral.trans _ _ ha' hi) hg (Subtype.val_injective.comp ha)
  apply EssFiniteType.of_comp (algebraMap k _)
  rw [RingHom.comp_assoc, RingHom.comp_assoc,
    show a.toRingHom.comp (algebraMap k _) = algebraMap k Y from RingHom.ext a.commutes]
  exact he

end RingHom.IsIntegral
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_Positivity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Big line bundles

We work with actual mathlib schemes in universe zero (fields/rings in `Type`),
using `Transcendence.Geo`'s stalkwise-framed line bundles.
-/

section

open AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

/-- Big line bundle on a proper integral variety. Affine principal open criterion:
a positive power has a section with nonempty affine nonvanishing locus.
This definition works too on not necessarily projective varieties. -/
def Big (L : X.Line) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L ^ n).Reg s ∧ (∃ x, IsUnit (s x)) ∧ IsAffineOpen (X.unitOpen s)

/-- Line bundle with a section nonzero somewhere (intended for integral X). -/
def Eff (L : X.Line) : Prop :=
  ∃ s : X.Raw, L.Reg s ∧ ∃ x, IsUnit (s x)

/-- Line bundle with some positive power effective. -/
def QEff (L : X.Line) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Eff (L ^ n)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_BoundaryLine
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

/-- For an effective Cartier divisor: choose a line with a regular section cutting
out that divisor. (Otherwise arbitrary.) -/
def cartierPair (I : X.IdealSheafData) : X.Line × X.Raw :=
  Classical.epsilon fun p => p.1.Reg p.2 ∧ ∀ x, I.stalk x = Ideal.span {p.2 x}

/-- `O(D)` for an effective Cartier divisor given by its ideal. -/
def cartierLine (I : X.IdealSheafData) : X.Line := (cartierPair I).1

/-- Section cutting out the divisor. -/
def cartierSection (I : X.IdealSheafData) : X.Raw := (cartierPair I).2

/-- `O(D)` where the closed set is given its reduced structure;
to be used when that structure is an effective Cartier divisor. -/
def boundaryLine (D : Set X) : X.Line :=
  cartierLine (boundaryIdeal D)

def boundarySection (D : Set X) : X.Raw :=
  cartierSection (boundaryIdeal D)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Boundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom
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

structure Cuts (I : X.IdealSheafData) (L : X.Line) (s : X.Raw) : Prop where
  reg : L.Reg s
  stalk : ∀ x, I.stalk x = Ideal.span {s x}

variable {I J : X.IdealSheafData} {L M : X.Line} {s t : X.Raw}

namespace Cuts

lemma regular (hs : Cuts I L s) (h : I.IsCartier) (x : X) :
    s x ∈ (X.Os x)⁰ :=
  (h.principal x).of_le_span (hs.stalk x).le

lemma top : Cuts (X := X) ⊤ 1 1 where
  reg := by intro x; exact LineBundle.regAt_one _ x
  stalk := by simp

lemma comap (hs : Cuts I L s) (f : Y ⟶ X) :
    Cuts (I.comap f) (f.lineMap L) (f.rawMap s) where
  reg := hs.reg.pull f
  stalk y := by rw [stalk_comap, hs.stalk, Ideal.map_span, Set.image_singleton, f.rawMap_apply]

lemma dvd_iff (hs : Cuts I L s) (ht : Cuts J M t) (x : X) :
    s x ∣ t x ↔ J.stalk x ≤ I.stalk x := by
  rw [hs.stalk, ht.stalk, Ideal.span_singleton_le_span_singleton]

end Cuts

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_LineBundle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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
variable {L L' : X.Line} {M N : X.Modules}

/-! ### Stalk coordinates -/

open scoped Classical

def rawCoord (b : StalkCoordinates M) {U : X.Opens} (s : Γ(M, U)) : X.Raw :=
  fun x => if hx : x ∈ U then b x (germ M s x hx) else (0 : O x)

/-! ### Line of a divisor -/

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_Big
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Big line bundles: basic API

High powers twisted by any fixed bundle have a section with nonempty affine unit locus
contained in any prescribed nonempty open (on an irreducible qcqs scheme).
-/

section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {L M : X.Line}

lemma Eff.qEff (h : Eff L) : QEff L := ⟨1, Nat.one_pos, by simpa⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_NormalCrossings
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normal crossings

We encode reduced boundaries by closed subsets, and use "NC" for normal crossings
(including the possible self-crossings), "SNC" for *simple* normal crossings.
Over a field these are the hypotheses on the divisor in Theorem A and on
the resolutions used to define E and τ, respectively.

`AlgebraicGeometry.Scheme.Hom.SNC` specifies a strictly normal crossing family
of closed subschemes in terms of relative coordinate systems. The labels meeting
any point are each locally cut out by one coordinate (different coordinates in
one partial coordinate system), where partial coordinate systems have the smooth
lifting property; equivalently one may use subsets of full étale coordinate systems.

Thus our `SNC` means the closed set is the union of a finite such family of
coordinate divisors. `NC` means this holds étale locally.
Over a field we will prove in particular that the reduced structure of an NC
closed set is an effective Cartier divisor; we use this divisor to form
the log canonical bundle.

Both notions allow the empty boundary.
-/

section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- Simple normal crossings for a closed set (`f` smooth is part of this). -/
def SNC (f : X ⟶ S) (D : Set X) : Prop :=
  ∃ (ι : Type) (I : ι → X.IdealSheafData), f.SNC I ∧ ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support

/-- (Geometric) normal crossings, i.e. SNC étale locally. -/
def NC (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X),
    Etale p ∧ x ∈ Set.range p ∧ SNC (p ≫ f) (p ⁻¹' D)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_ParameterProduct
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

def ParameterSNC {X : Scheme.{0}} (I : X.IdealSheafData) : Prop :=
  ∀ x, ParameterEquation (I.stalk x)

def ParameterNC {X : Scheme.{0}} (I : X.IdealSheafData) : Prop :=
  ∀ x, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ ParameterEquation ((I.comap p).stalk y)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_SimpleCrossings
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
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

lemma SNC.smooth (h : SNC f D) : Smooth f :=
  have ⟨_, _, hs, _⟩ := h
  hs.smooth

lemma SNC.nc (h : SNC f D) : NC f D := by
  intro x
  refine ⟨_, 𝟙 X, inferInstance, ⟨x, rfl⟩, ?_⟩
  rw [Category.id_comp]
  exact h

lemma SNC.isClosed (h : SNC f D) : IsClosed D := by
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  rw [eq_iUnion hD]
  exact isClosed_iUnion_of_finite fun _ => (I _).support.isClosed

lemma NC.isClosed (h : NC f D) : IsClosed D := by
  refine isOpen_compl_iff.mp ?_
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  obtain ⟨Y, p, _, ⟨y, rfl⟩, hs⟩ := h x
  refine ⟨p '' (p ⁻¹' D)ᶜ, ?_, p.isOpenMap _ hs.isClosed.isOpen_compl, ⟨y, hx, rfl⟩⟩
  exact Set.image_subset_iff.mpr Set.Subset.rfl

open CategoryTheory.Limits

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Reduced
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduced structure on SNC boundaries

Over a reduced base, the reduced structure on a relative SNC boundary
has ideal the product of the label ideals. In particular it's Cartier,
and the formula persists on pullback as long as the pullback is SNC with
the same labels, again over a reduced base.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Vojta.Geometry

open Scheme.IdealSheafData

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {ι : Type} {I : ι → X.IdealSheafData}

variable {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}

lemma reduced_boundaryIdeal (D : Set X) : IsReduced (boundaryIdeal D).subscheme := by
  unfold boundaryIdeal
  infer_instance

open CategoryTheory.Limits TopologicalSpace

lemma boundaryIdeal_comap (D : Set X) (p : Y ⟶ X) [Smooth p] :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  have := reduced_boundaryIdeal D
  have := Smooth.isReduced (((boundaryIdeal D).comapIso p).hom ≫ pullback.snd _ _)
  have e : ((boundaryIdeal D).comap p).support = ⟨closure (p ⁻¹' D), isClosed_closure⟩ := by
    ext y
    rw [support_comap]
    change y ∈ p ⁻¹' closure D ↔ y ∈ closure (p ⁻¹' D)
    rw [p.isOpenMap.preimage_closure_eq_closure_preimage p.continuous]
  rw [boundaryIdeal, ← e, vanishingIdeal_support_of_reduced]

lemma isCartier_boundaryIdeal_comap (p : Y ⟶ X) [Smooth p]
    (h : (boundaryIdeal D).IsCartier) : (boundaryIdeal (p ⁻¹' D)).IsCartier := by
  rw [boundaryIdeal_comap]
  exact h.comap p

open IsLocalRing

lemma principalCartier_of_faithfullyFlat {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R']
    {J : Ideal R} (φ : R →+* R') (hf : φ.FaithfullyFlat) (hp : PrincipalCartier (J.map φ)) :
    PrincipalCartier J := by
  obtain ⟨b, hb, e⟩ := hp
  have : ¬ J.map φ ≤ Ideal.span {b} * maximalIdeal R' := by
    rw [e, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_mul]
    rintro ⟨u, hu, he⟩
    exact (show ¬ IsUnit u from hu) (by
      rw [(mul_cancel_left_mem_nonZeroDivisors hb).mp (he.trans (mul_one b).symm)]
      exact isUnit_one)
  rw [Ideal.map_le_iff_le_comap] at this
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (e.le (Ideal.mem_map_of_mem φ ha))
  have hv : IsUnit u := by
    by_contra h
    exact ha' (Ideal.mem_span_singleton_mul.mpr ⟨u, h, hu.symm⟩)
  refine ⟨a, mem_nonZeroDivisors_of_injective hf.injective
    (hu.symm ▸ mul_mem hb hv.mem_nonZeroDivisors), ?_⟩
  let := φ.toAlgebra
  have : Module.FaithfullyFlat R R' := hf
  apply Ideal.map_injective_of_faithfullyFlat (B := R')
  rw [Ideal.map_span, Set.image_singleton]
  change J.map φ = Ideal.span {φ a}
  rw [e, hu, Ideal.span_singleton_mul_right_unit hv]

open Filter Topology

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_RegularParameters
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# NC and SNC by products of parameters
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

section Ring

open Module IsLocalRing

variable {R : Type} [CommRing R] [IsRegularLocalRing R]

lemma maximalImage :
    (maximalIdeal R).cotangentImage = ⊤ := by
  refine top_unique ?_
  intro v _
  obtain ⟨a, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
  exact Ideal.mem_cotangentImage.mpr ⟨a, a.property, rfl⟩

end Ring

open Scheme.IdealSheafData

open AffineSpace

open OAI.NumberTheory.Transcendence.Geo.SmoothID

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Scheme_IntegralSaturation
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Volume

variable {K F : Type} [Field K] [Field F] [Algebra K F]

open scoped Pointwise
open Module

lemma growth {V : Submodule K F} (h : V.FG)
    {d : ℕ} (hd : Algebra.trdeg K F ≤ d) :
    ∃ C : ℕ, ∀ n : ℕ, finrank K ↥(V^n) ≤ C * (n+1)^d := by
  obtain ⟨s, rfl⟩ := h
  let A := Algebra.adjoin K (s : Set F)
  have : Algebra.FiniteType K A := A.fg_iff_finiteType.mp ⟨s, rfl⟩
  have hdim : ringKrullDim A ≤ d := by
    rw [← trdeg_add_eq K A] at hd
    rw [Algebra.FiniteType.ringKrullDim_eq_trdeg K]
    have := OrderHomClass.mono Cardinal.toENat (le_self_add.trans hd)
    rw [map_natCast] at this
    exact_mod_cast this
  let x (i : s) : A := ⟨i, Algebra.subset_adjoin i.property⟩
  obtain ⟨C, h⟩ := OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form.growth (k := K) x hdim
  refine ⟨C, fun n => ?_⟩
  obtain ⟨U, _, hr, hm⟩ := h n
  refine (Submodule.finrank_mono ?_).trans
    ((Submodule.finrank_map_le A.val.toLinearMap U).trans hr)
  rw [Submodule.span_pow, Submodule.span_le]
  intro y hy
  obtain ⟨w, rfl⟩ := Set.mem_pow.mp hy
  refine ⟨_, hm n le_rfl w, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_prod, List.prod_ofFn]
  rfl

open Polynomial

lemma finite_normalization [CharZero K] [Algebra.EssFiniteType K F]
    (R : Subalgebra K F[X]) (h : R.FG) :
    Module.Finite R (integralClosure R F[X]) := by
  let E := FractionRing F[X]
  have : Algebra.EssFiniteType K F[X] := .comp _ F _
  have : Algebra.EssFiniteType F[X] E :=
    .of_isLocalization _ (nonZeroDivisors F[X])
  let S := integralClosure R F[X]
  refine (RingHom.finite_algebraMap (A := R) (B := S)).mp ?_
  let g := (algebraMap F[X] E).comp S.val.toRingHom
  exact RingHom.IsIntegral.finite_of_into_field (g := g) (u := algebraMap K R)
    (fun _ => Algebra.IsIntegral.isIntegral (R := R) _)
    (RingHom.finiteType_algebraMap.mpr (R.fg_iff_finiteType.mp h))
    ((IsFractionRing.injective F[X] E).comp Subtype.val_injective)
    ((RingHom.essFiniteType_algebraMap.mpr ‹Algebra.EssFiniteType K F[X]›).comp
      (RingHom.essFiniteType_algebraMap.mpr ‹Algebra.EssFiniteType F[X] E›))

theorem saturation [CharZero K] [Algebra.EssFiniteType K F] {s : Set F}
    (hs : s.Finite) :
    ∃ W : Submodule K F, W.FG ∧ ∀ (n : ℕ) (x : F),
      (∀ V : ValuationSubring F, (∀ a, algebraMap K F a ∈ V) →
        ∃ y ∈ s, ∃ z ∈ V, x = y^n*z) →
      x ∈ W^(n+1) := by
  let R := Algebra.adjoin K ((fun y => C y * X) '' s)
  let S := integralClosure R F[X]
  have : Module.Finite R S := finite_normalization R
    (Subalgebra.fg_def.mpr ⟨_, hs.image _, rfl⟩)
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin (R := R) (M := S)
  let W := Submodule.span K (insert 1 (s ∪ ⋃ i, Set.range (p i).val.coeff))
  have one : 1 ≤ W := Submodule.one_le.mpr (Submodule.subset_span (Or.inl rfl))
  refine ⟨W, Submodule.fg_span ((hs.union (Set.finite_iUnion fun i =>
    finite_range_coeff _)).insert 1), ?_⟩
  intro n x h
  let q : S := ⟨_, cone_mem s n x h⟩
  obtain ⟨a, he⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (show q ∈ Submodule.span R (Set.range p) by rw [hp]; trivial)
  have eq : C x * X^n = ∑ i, (a i).val * (p i).val :=
    (congrArg S.val he.symm).trans (map_sum ..)
  have sub : s ⊆ W := fun _ hy => Submodule.subset_span (Or.inr (Or.inl hy))
  rw [show x = (C x * X^n).coeff n by simp, eq, finsetSum_coeff]
  refine sum_mem fun i _ => ?_
  rw [coeff_mul, pow_succ]
  refine sum_mem fun j hj => Submodule.mul_mem_mul ?_ ?_
  · have le : j.1 ≤ n := Nat.le.intro (Finset.HasAntidiagonal.mem_antidiagonal.mp hj)
    exact (pow_le_pow_right₀ one le) (coeff_mem sub _ (a i).property _)
  · exact Submodule.subset_span (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, _, rfl⟩)))

end OAI.NumberTheory.Vojta.Geometry.Volume
end
end


