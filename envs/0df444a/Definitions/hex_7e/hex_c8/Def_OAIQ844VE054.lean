-- Prove2me | Definitions.hex_7e.hex_c8.Def_OAIQ844VE054
-- name    : OAIQ844VE054
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:05:09.00652+00:00
-- url     : https://prove2.me/theorems/7ec8b790-6a7d-50e8-8b06-6c013c97d02b
-- title:
--   Definitions bundle OAIQ844VE054 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 622 declarations of OpenAI's Lean: 245 definitions, 25 inductive types or structures, 4 instances and 348 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Algorithm.Allowed`, `OAI.NumberTheory.EffectiveVojta.Algorithm.Promise`, `OAI.NumberTheory.EffectiveVojta.Contact`, `OAI.NumberTheory.EffectiveVojta.Contact.Presented`, `OAI.NumberTheory.EffectiveVojta.Contact.hit`, `OAI.NumberTheory.EffectiveVojta.HomogContact`, `OAI.NumberTheory.EffectiveVojta.HomogContact.Presented`, `OAI.NumberTheory.EffectiveVojta.HomogContact.hit`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Configure.clock`, `OAI.NumberTheory.EffectiveVojta.Problem`, `OAI.NumberTheory.EffectiveVojta.Problem.Encoded`, `OAI.NumberTheory.EffectiveVojta.Problem.Row`, `OAI.NumberTheory.EffectiveVojta.ProjectiveEmbedding.Cuts`, `OAI.NumberTheory.EffectiveVojta.ProjectiveEmbedding.Presented`, `OAI.NumberTheory.EffectiveVojta.ProjectiveEmbedding.Rep`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_0`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_11`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_12`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_13`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_15`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_18`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_19`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_2`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_3`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_4`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_6`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_7`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_8`, `OAI.NumberTheory.Transcendence.Effective.ec10460_18304_1_9`, `OAI.NumberTheory.Transcendence.Effective.ec78738_22561_1_117`, `OAI.NumberTheory.Transcendence.Effective.ec78738_22561_1_118`, `OAI.NumberTheory.Transcendence.Effective.ec78738_22561_1_119`, `OAI.NumberTheory.Transcendence.Effective.ec78738_22561_1_128`, `OAI.NumberTheory.Transcendence.Effective.ec78738_22561_1_133`, `OAI.NumberTheory.Transcendence.Effective.ec78738_22561_1_134`, `OAI.NumberTheory.Transcendence.Effective.ec78738_22561_1_135`, `OAI.NumberTheory.Transcendence.Effective.ec78738_22561_1_137`, `OAI.NumberTheory.Transcendence.Effective.ec78738_22561_1_138`, `OAI.NumberTheory.Transcendence.Effective.ec78738_22561_1_139`, `OAI.NumberTheory.Transcendence.Effective.ec78738_22561_1_140` and 230 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ABC_HeightBounds`, `ABC_Transport_Good`, `ABC_Witt_Basic`, `ABC_Witt_Determinant`, `ABC_Witt_Energy`, `ABC_Witt_Expand`, `ABC_Zero_Wronskian`, `EffectiveVojta_HomogeneousCoordinates`, `EffectiveVojta_HomogeneousPresentation`, `EffectiveVojta_ManySortedModel_Arithmetic`, `EffectiveVojta_ManySortedModel_Language`, `EffectiveVojta_ManySortedModel_SearchConfiguration`, `EffectiveVojta_Problem`, `EffectiveVojta_Problem_PatchEncoding`, `EffectiveVojta_ProjectiveEmbedding`, `EffectiveVojta_ProjectiveSetup`, `EffectiveVojta_ProofSearchAlgorithms`, `EffectiveVojta_TruncatedCount`, `Transcendence_Deep_Frob_LiftChart`, `Transcendence_Deep_Frob_LiftSquare`, `Transcendence_Deep_Lisse_Near`, `Transcendence_Eff_Basic`, `Transcendence_Eff_DataOps`, `Transcendence_Eff_ListOps`, `Transcendence_Eff_Search`, `Transcendence_Eff_Steps`, `Transcendence_Geo_Limit_Approximation`, `Transcendence_Geo_Limit_Local`, `Transcendence_Geo_Limit_Spectral`, `Transcendence_Geo_Log_AssocSh`, `Transcendence_Geo_Log_Divisors`, `Transcendence_Geo_Log_LogSch`, `Transcendence_Geo_Log_StrictBasis`, `Transcendence_Geo_ModSh_Push`, `Transcendence_Geo_ModSh_Restrict`, `Transcendence_Geo_Proj_Ample`, `Transcendence_Geo_Proj_AmpleClopen`, `Transcendence_Geo_Proj_AmpleRel`, `Transcendence_Geo_Proj_Line`, `Transcendence_Geo_Proj_Twist`, `Transcendence_Geo_Proj_TwistQC`, `Transcendence_Geo_QC_Defs`, `Transcendence_Geo_QC_Finite`, `Transcendence_Geo_QC_Free`, `Transcendence_Geo_QC_Scalar`, `Transcendence_Geo_Resolution_Axis`, `Transcendence_Geo_Resolution_Border`, `Transcendence_Geo_Resolution_Bound`, `Transcendence_Geo_Resolution_Bounded`, `Transcendence_Geo_Resolution_Coefficient`, `Transcendence_Geo_Resolution_Companion`, `Transcendence_Geo_Resolution_Contact`, `Transcendence_Geo_Resolution_Disjoint`, `Transcendence_Geo_Resolution_Extraction`, `Transcendence_Geo_Resolution_Family`, `Transcendence_Geo_Resolution_Filtration`, `Transcendence_Geo_Resolution_Geom`, `Transcendence_Geo_Resolution_Horizontal`, `Transcendence_Geo_Resolution_Journey`, `Transcendence_Geo_Resolution_Lift`, `Transcendence_Geo_Resolution_Main`, `Transcendence_Geo_Resolution_Modulo`, `Transcendence_Geo_Resolution_Move`, `Transcendence_Geo_Resolution_Order`, `Transcendence_Geo_Resolution_Output`, `Transcendence_Geo_Resolution_Place`, `Transcendence_Geo_Resolution_Probe`, `Transcendence_Geo_Resolution_Problem`, `Transcendence_Geo_Resolution_Run`, `Transcendence_Geo_Resolution_Scene`, `Transcendence_Geo_Resolution_SceneBorder`, `Transcendence_Geo_Resolution_Simple`, `Transcendence_Geo_Resolution_Spec`, `Transcendence_Geo_Resolution_Spread`, `Transcendence_Geo_Resolution_Start`, `Transcendence_Geo_Resolution_Strip`, `Transcendence_Geo_Resolution_Vertical`, `Transcendence_Geo_Resolution_Wall`, `Transcendence_Geo_SmoothCharts`, `Transcendence_Geo_Smooth_Difference`, `Transcendence_Geo_Smooth_RingCriterion`, `Transcendence_Geo_Spectral_Tower`, `Transcendence_Geo_TopSite_Reg`, `Transcendence_QC_Presentations`, `Vojta_Comparison_GeneralType`, `Vojta_Comparison_LineBundle`, `Vojta_Geometry_Birational_Existence`, `Vojta_Geometry_Birational_Resolution`, `Vojta_Geometry_Exceptional_ResolutionIndependence`, `Vojta_Geometry_LineBundle_Big`, `Vojta_Geometry_Logarithmic_AffineChart`, `Vojta_Geometry_Logarithmic_Boundary`, `Vojta_Geometry_Logarithmic_CanonicalComparison`, `Vojta_Geometry_Logarithmic_Chart`, `Vojta_Geometry_Logarithmic_CrossingsDescent`, `Vojta_Geometry_Logarithmic_LocalGenerator`, `Vojta_Geometry_Logarithmic_PerfectField`, `Vojta_Geometry_Logarithmic_Reduced`, `Vojta_Geometry_Logarithmic_RegularParameters`, `Vojta_Geometry_Logarithmic_SimpleCrossings`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE018`, `OAIQ844VE019`, `OAIQ844VE020`, `OAIQ844VE021`, `OAIQ844VE022`, `OAIQ844VE023`, `OAIQ844VE026`, `OAIQ844VE027`, `OAIQ844VE028` and `OAIQ844VE041` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE080`, `OAIQ844VE081`, `OAIQ844VE082`, `OAIQ844VE083`, `OAIQ844VE084`, `OAIQ844VE087`, `OAIQ844VE088`, `OAIQ844VE099` and `OAIQ844VE100`; the statements `OAI.NumberTheory.Transcendence.Effective.can_choose_spec_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enum_cover_s844` and `OAI.NumberTheory.Transcendence.Effective.can_enum_sigma_index_s844`; the proofs of `OAI.NumberTheory.Transcendence.Effective.Tactic.viaSemi_s844`, `OAI.NumberTheory.Transcendence.Effective.can_choose_spec_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enum_prod_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enum_sigma_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enum_subtype_s844`, `OAI.NumberTheory.Transcendence.Effective.can_semi_exists_s844` and `OAI.NumberTheory.Transcendence.Effective.can_semi_of_decide_s844`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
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
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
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
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Polynomial.Laurent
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
import Mathlib.AlgebraicGeometry.SpreadingOut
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.AlgebraicClosure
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
import Mathlib.LinearAlgebra.Basis.VectorSpace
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.Germ.Basic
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
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Colon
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
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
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
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructible
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_31.hex_b1.Def_OAIQ844VE018
import Definitions.hex_d9.hex_1f.Def_OAIQ844VE019
import Definitions.hex_dd.hex_59.Def_OAIQ844VE020
import Definitions.hex_e3.hex_d3.Def_OAIQ844VE021
import Definitions.hex_f1.hex_2b.Def_OAIQ844VE022
import Definitions.hex_6f.hex_3b.Def_OAIQ844VE023
import Definitions.hex_9a.hex_03.Def_OAIQ844VE026
import Definitions.hex_a4.hex_37.Def_OAIQ844VE027
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
import Definitions.hex_ce.hex_6f.Def_OAIQ844VE041

section
-- module Solutions.OAIQ844VE.ABC_HeightBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm.instSystemSpot
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local absolute values and the absolute logarithmic height -/

section

namespace OAI.NumberTheory.ABC

open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K ι : Type*} [Field K] [NumberField K]

lemma abvMax_pair (v : Place K) (x : Fin 2 → K) :
    v.abvMax x = max (v.abv (x 0)) (v.abv (x 1)) := by
  -- as in Mathlib.NumberTheory.Height.Basic (max_eq_iSup, M. Stoll)
  apply eq_of_forall_ge_iff
  simp [Place.abvMax, ciSup_le_iff, Fin.forall_fin_two]

lemma hasMean_projectiveHeight {x : ι → K} (hx : (Set.range x).Finite) :
    HasMean (fun v : Place K => log (v.abvMax x)) (projectiveHeight x) := by
  rw [projectiveHeight_eq hx, Place.logHeight_eq _ hx]
  exact ⟨Place.hasFiniteSupport_log_abvMax hx, rfl⟩

lemma projectiveHeight_pair (a b : K) :
    projectiveHeight ![a, b] = height (a / b) := by
  rw [projectiveHeight_eq (Set.finite_range _), height_eq, Height.logHeight₁_div_eq_logHeight]

lemma hasMean_height_div (a b : K) :
    HasMean (fun v : Place K => log (max (v.abv a) (v.abv b))) (height (a / b)) := by
  have h := hasMean_projectiveHeight (Set.finite_range ![a, b])
  simp only [abvMax_pair, projectiveHeight_pair] at h
  exact h

end OAI.NumberTheory.ABC
end
end

section
-- module Solutions.OAIQ844VE.ABC_Transport_Good
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closure properties of transports (Section 7.1)

`Good` keeps track of estimates for a specific integer transport matrix. We show
compatibility with matrix multiplication, reindexing and forming block diagonal
matrices. The identity matrix works for masks agreeing on a large fraction of indices.
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Decoder Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter

variable {G ι κ : Type} [Fintype ι] [Fintype κ]

namespace Good

/-- Leakage estimate on the original lists. -/
theorem eventually_leaks [Monoid G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Leaks (P p) x y R ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _
  simpa only [one_mul] using ht 1

end Good

end OAI.NumberTheory.ABC.Transport
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

/-- Pure-slot multiplication; equation (pure) of §2. -/
theorem single_mul_single [CharP R p] (i j : ℕ) (r t : R) :
    single (p := p) (s := s) i r * single j t =
      single (i+j) (r^(p^j) * t^(p^i)) := by
  rw [single_eq_full, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul, iterate_frob_teich, iterate_frob_teich, ← map_mul]

/-! ## Vanishing initial slots -/

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Determinant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem Deg.le_of_mem_vars (hw : ∀ i, 0 ≤ w i) (hf : Deg w d f)
    {i : σ} (hi : i ∈ f.vars) : w i ≤ d := by
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support _).mp hi
  rw [← one_smul ℕ (w i)]
  exact le_trans (nsmul_le_nsmul_left (hw i)
    (show 1 ≤ m i from Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)))
    ((Witt.nsmul_le_weight hw m i).trans (hf m hm))

/-- Degree below `p` implies dependence only on base slots. -/
theorem Deg.exists_base [NeZero s] [Fact p.Prime] {f : WP σ s R}
    (hf : Deg (wt p) d f) (hd : d < p) :
    ∃ g : MvPolynomial σ R, MvPolynomial.rename (fun i => (i, 0)) g = f ∧ Deg 1 d g := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have he (i : σ × Fin s) : 1 ≤ wt p i := one_le_pow₀ hp
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i, 0))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i, k⟩ hik
      by_cases hk : k = 0
      · exact ⟨i, by rw [hk]⟩
      · have h : 1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have le := hf.le_of_mem_vars (fun j => zero_le_one.trans (he j)) hik
        exact ((le.trans_lt hd).not_ge
          ((pow_one _).symm.le.trans (pow_le_pow_right₀ hp h))).elim)
  refine ⟨g, rfl, ?_⟩
  have h := hf.rename (v := 1) (j := Prod.fst) he
  rw [rename_rename, show Prod.fst ∘ (fun i => (i, (0 : Fin s))) = id from rfl, rename_id] at h
  exact h

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Energy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem add (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x + y) := by
  refine of_trunc fun j => ?_
  rw [map_add]; exact (hx.trunc j).add (hy.trunc j)

variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}

theorem sum (h : ∀ i ∈ t, WEnergy w (z i)) : WEnergy w (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

variable [CharP R p]

/-- Energy is preserved under Witt multiplication. The cross term
from slots `i,j` contributes as a single slot `i+j` where the desired
bound splits as `i p^i p^j + j p^j p^i`. -/

theorem mul (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x * y) := by
  rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
  refine sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum fun j _ => ?_
  rw [W.single_mul_single]
  apply single
  rw [Nat.cast_add, pow_add, add_mul]
  refine Deg.mul ?_ ?_
  · convert (hx i).pow (p^j.val) using 1
    all_goals try with_reducible_and_instances rfl
    rw [Nat.cast_pow]
    ring
  · convert (hy j).pow (p^i.val) using 1
    all_goals try with_reducible_and_instances rfl
    rw [Nat.cast_pow]
    ring

end WEnergy
end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ844VE.ABC_Witt_Expand
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_invDeriv _root_.OAI.NumberTheory.ABC.Witt.invDeriv_zero _root_.OAI.NumberTheory.ABC.Witt.mem_invSupport_iff _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

protected theorem WEnergy.expandW [CharP R p] (f : MvPolynomial σ (W p s R)) :
    WEnergy (energy p) (expandW f) := by
  induction f using MvPolynomial.induction_on with
  | C => rw [expandW_C]; exact WEnergy.map_C
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf => rw [map_mul, expandW_X]; exact hf.mul WEnergy.wx

/-! ## Increments and pullback -/

/-- The increment of a ring polynomial. This estimates slots of the
Witt difference, not differences of slots. -/
theorem WLow.expandW_shift_sub (f : MvPolynomial σ (W p s R))
    (z : σ → W p s R) :
    WLow (wt p) 1 (W.map (shift z) (expandW f) - W.map C (eval z f)) := by
  induction f using MvPolynomial.induction_on with
  | C =>
    rw [expandW_C, W.algHom_map_C, algebraMap_eq, eval_C, sub_self]
    exact WLow.zero
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul, expandW_X, map_mul, map_shift_wx, map_mul, eval_X, map_mul,
      mul_add, add_sub_right_comm, ← sub_mul]
    apply WLow.add
    · rw [← add_zero (1 : ℝ)]
      exact hf.mul WLow.map_C
    · rw [← zero_add (1 : ℝ)]
      exact (WLow.any (wt_nonneg p)).mul WLow.wx

theorem WLow.expandW_shift {f : MvPolynomial σ (W p s R)}
    {z : σ → W p s R} (h : eval z f = 0) :
    WLow (wt p) 1 (W.map (shift z) (expandW f)) := by
  simpa [h] using WLow.expandW_shift_sub f z

variable {z : σ → W p s R} {F : τ → MvPolynomial σ (W p s R)}
  {f g : WP τ s R}

/-- Pullback of congruences through a tuple of ring polynomials. -/
protected theorem Jet.expandW
    (h : Jet (fun i => eval z (F i)) d f g) :
    Jet z d (_root_.OAI.NumberTheory.ABC.Witt.waeval (fun i => expandW (F i)) f)
      (_root_.OAI.NumberTheory.ABC.Witt.waeval (fun i => expandW (F i)) g) := by
  unfold Jet at *
  rw [← map_sub, shift_waeval_centered (fun i => eval z (F i))]
  exact h.waeval_wt fun i => WLow.expandW_shift_sub (F i) z

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ844VE.ABC_Zero_Wronskian
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

/-- A derivation killing all entries kills the determinant. -/
theorem killed_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Derivation R S S) (M : Matrix ι ι S) (h : ∀ i j, D (M i j) = 0) :
    D M.det = 0 := by
  have : M.map D = 0 := by ext i j; exact h i j
  rw [OAI.LinearAlgebra.Determinant.jacobi, this, mul_zero, trace_zero]

/-- Using low iterates of the derivation `D` to eliminate a high (derivation)
iterate `Q` on an input `f` of bounded nilpotence order for `Q`.
This determinant instead of a determinant of polynomial coefficients lets
everything stay in the original ring. -/
theorem wronskian_kill [IsDomain S] (D Q : Derivation R S S) (p : ℕ)
    (hD : D^[p] = (Q : S → S)) (f : S) (d : ℕ)
    (hd : Q^[d] f ≠ 0) (hkill : ∀ j : ℕ, d < j → Q^[j] f = 0) :
    let w := (Matrix.of (fun i j : Fin (d + 1) => D^[i.val] (Q^[j.val] f))).det
    w ≠ 0 ∧ Q w = 0 := by
  let v (i : ℕ) (j : Fin (d + 1)) := D^[i] (Q^[j.val] f)
  let M := Matrix.of (fun i : Fin (d + 1) => v i.val)
  change M.det ≠ 0 ∧ Q M.det = 0
  constructor
  · intro h
    obtain ⟨x, hx, hann⟩ := wronskian_kernel D v
      (fun i j => (Function.iterate_succ_apply' _ i _).symm) h
    -- Rows in orders divisible by p are triangular.
    apply hx
    ext i
    change x i = 0
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      specialize hann (p * (d - i.val))
      simp only [dotProduct, v, Function.iterate_mul, hD, ← Function.iterate_add_apply] at hann
      rw [Finset.sum_eq_single i] at hann
      · rw [show d - i.val + i.val = d by omega] at hann
        exact (mul_eq_zero.mp hann).resolve_left hd
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with lt | lt
        · rw [ih j lt, mul_zero]
        · rw [hkill _ (by omega), zero_mul]
      · simp
  · rw [OAI.LinearAlgebra.Determinant.jacobi]
    change ∑ j, (M.adjugate *ᵥ fun i => Q (M i j)) j = 0
    have step (i j) : Q (M i j) = D^[i.val] (Q^[j.val + 1] f) := by
      rw [Function.iterate_succ_apply']
      have : Function.Commute Q (D^[i.val]) := by
        rw [← hD]
        exact (Function.Commute.refl _).iterate_iterate _ _
      exact this _
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← cramer_eq_adjugate_mulVec, cramer_apply]
    by_cases h : j.val < d
    · let k : Fin (d + 1) := ⟨j.val + 1, by omega⟩
      have ne : j ≠ k := by simp [k, Fin.ext_iff]
      refine Matrix.det_zero_of_column_eq ne (fun i => ?_)
      rw [updateCol_self, step, updateCol_apply, ite_eq_right ne.symm]
      rfl
    · refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
      rw [updateCol_self, step, hkill _ (by omega)]
      exact Function.iterate_fixed (map_zero D) _

end OAI.NumberTheory.ABC.Zero
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ProjectiveEmbedding
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homogeneous contact data

This option specifies a projective embedding, homogeneous equations for
the support of the divisor and a finite set of excluded places.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}}

namespace ProjectiveEmbedding

variable {π : X ⟶ Sp K} (e : ProjectiveEmbedding π)

/-- Homogeneous coordinates of a point of `X` in this embedding.
Uses the standard basic opens and ratios of coordinates;
see `PSpace.Rep`. -/
def Rep {R : Type} [CommRing R] (x : X.pt R) (u : Fin e.n → R) : Prop :=
  PSpace.Rep (e.j.pt x) (u ∘ e.index.symm)

/-- The equations are homogeneous and cut out `D` as a **set**
in `X`. Tested on field-valued points (equivalently on residue
fields), using the structure hom to evaluate coefficients. -/
def Cuts (D : Set X) (B : List (MvPolynomial (Fin e.n) K)) : Prop :=
  (∀ p ∈ B, ∃ d, p.IsHomogeneous d) ∧
    ∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F), e.Rep x u →
      (x.support ∈ D ↔ ∀ p ∈ B, p.eval₂ (π.pt x).toRingHom u = 0)

end ProjectiveEmbedding

/-- The geometric inputs for the homogeneous test. -/
structure HomogContact [NumberField K] (π : X ⟶ Sp K) (D : Set X) where
  S : Finset (FinPlace K)
  embedding : ProjectiveEmbedding π
  equations : List (MvPolynomial (Fin embedding.n) K)
  cuts : embedding.Cuts D equations

namespace HomogContact

variable {F : Type} [Field F] {ι : Type}

variable [NumberField K] [NumberField F] {π : X ⟶ Sp K} {D : Set X}

/-- Hit at a finite place: above a nonexcluded place and every nonzero
equation vanishes on reduction. In multiplicative valuation notation
the latter says: at locally primitive point coordinates, the evaluation
of each locally primitive equation has value strictly below one.

We write this existentially for the choices of primitive vectors;
the choices always exist and do not affect vanishing. -/
def hit (c : HomogContact π D) (x : X.pt F) (w : FinPlace F) : Prop :=
  let r := (π.pt x).toRingHom
  let v := w.valuation F
  w.comap r ∉ c.S ∧ ∃ u, c.embedding.Rep x u ∧ Primitive v u ∧
    ∀ p ∈ c.equations, p ≠ 0 → ∃ a, PrimitiveScale v r p a ∧ v (a * p.eval₂ r u) < 1

end HomogContact

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HomogeneousCoordinates
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.segre_preimage_chart _root_.AlgebraicGeometry.PSpace.unitOpen_X _root_.AlgebraicGeometry.PSpace.unitOpen_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homogeneous coordinates in a projective embedding

`ProjectiveEmbedding.Rep` expresses `PSpace.Rep` in numbered coordinates.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace ProjectiveEmbedding

variable {e : ProjectiveEmbedding π}
variable {R R' : Type} [CommRing R] [CommRing R'] {x : X.pt R} {u u' : Fin e.n → R}

lemma Rep.map (h : e.Rep x u) (r : R →+* R') :
    e.Rep (x.map r) (r ∘ u) := by
  rw [Rep, Scheme.pt.pt_map]
  exact PSpace.Rep.map h r

lemma Rep.unit_smul (h : e.Rep x u) (a : Rˣ) : e.Rep x (a • u) :=
  PSpace.Rep.unit_smul h a

lemma Rep.exists_unit_smul (h : e.Rep x u) (h' : e.Rep x u') :
    ∃ a : Rˣ, a • u = u' := by
  obtain ⟨a, ha⟩ := PSpace.Rep.exists_unit_smul h h'
  refine ⟨a, funext fun i => ?_⟩
  simpa using congrFun ha (e.index i)

lemma rep_comp {v : e.ι → R} (h : PSpace.Rep (e.j.pt x) v) :
    e.Rep x (v ∘ e.index) := by simpa [Rep, Function.comp_assoc] using h

lemma exists_rep_eq_one (e : ProjectiveEmbedding π) [IsLocalRing R] (x : X.pt R) :
    ∃ u, e.Rep x u ∧ ∃ i, u i = 1 := by
  obtain ⟨i, hi⟩ := PSpace.exists_inChart (e.j.pt x)
  exact ⟨_, rep_comp hi.rep, e.index.symm i, by simpa using hi.normVec_self⟩

end ProjectiveEmbedding

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HomogeneousPresentation
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coding the homogeneous contact input

The contact embedding need *not* have been used to present the
variety itself or either height. The codes use ordinary projective
coordinate laws for the contact embedding (in the same affine
patches on which the algorithm takes other data). For instance, when
using the standard coordinate patches for a presentation in the very
same embedding by homogeneous equations, take the **identity**
coordinate laws. Also give the homogeneous contact equations themselves
and guards as for the model format.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

/-- The contact embedding is given on a patch by coordinate laws,
i.e., a recipe returning representatives. This permits any ordinary
local laws: e.g. tuples of polynomials each for use on a principal
open, covering the patch. Tested on field-valued points. -/
def ProjectiveEmbedding.Presented (e : ProjectiveEmbedding π)
    (α : K) (P : Patch π) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ P.U →
    let outputs := r.eval ((π.pt x).toRingHom α) (P.coord x)
    outputs.Nonempty ∧ ∀ ys ∈ outputs, ∃ u, e.Rep x u ∧ List.ofFn u = ys

variable [NumberField K] {D : Set X}

/-- The code records guards for the excluded places, the coordinate
laws and the equations. -/
def HomogContact.Presented (c : HomogContact π D)
    (α : K) (P : Patch π) (C : ContactCode) : Prop :=
  C.Omits α c.S ∧ C.projective = true ∧
  ∃ (r : Recipe) (B : List Poly),
    C.charts = [(r, B)] ∧
    c.embedding.Presented α P r ∧
    B.map (fun p => p.val α c.embedding.n) = c.equations

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Language
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instInvTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMaxTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMinTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instModTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNegTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instPowTyNatOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Many-sorted structures for first-order transfer

`ManySortedModel C` interprets each type family `A : Fam C` as a sort and each
tagged section over the contexts in `C` as a function symbol. The sort
`A ⟶ₛ B` represents functions.

Numeric codes identify sorts by tag and symbols by the pair of sort and symbol
tags. `tag%` hashes a string, and `Tag.join` combines tags. A dictionary proof
checks consistent interpretation on the finite support of the theory and query,
so no global injectivity property of the hash function is required.
-/

section
namespace OAI.NumberTheory.EffectiveVojta

universe u v

namespace ManySortedModel

variable {C : Type u} {A B : Fam C}

theorem saturate (M : ManySortedModel C) [M.Saturated] {ι : Type v} [Countable ι]
    (p : ι → M.ty A → Prop) (hp : ∀ i, M.Internal (p i))
    (h : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, p i x) :
    ∃ x, ∀ i, p i x := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h0 =>
    obtain ⟨x, _⟩ := h ∅
    exact ⟨x, fun i => isEmptyElim i⟩
  | inr h1 =>
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    let q := fun i => (hp (f i)).choose
    have eqn (i x) : (q i x) ↔ p (f i) x := (hp (f i)).choose_spec x
    have hfin (n : ℕ) : ∃ x, ∀ i < n, q i x := by
      obtain ⟨x, hx⟩ := h ((Finset.range n).image f)
      exact ⟨x, fun i hi => (eqn i x).2
        (hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))⟩
    obtain ⟨x, hx⟩ := Saturated.prefixes q hfin
    refine ⟨x, fun i => ?_⟩
    obtain ⟨j, rfl⟩ := hf i
    exact (eqn j x).1 (hx j)

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Arithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

theorem ofNat_lt {x y} : (M.ofNat x : M.ty A) < M.ofNat y ↔ x < y := by
  rw [← not_le, M.ofNat_le, not_le]

end

/-! ## Standard naturals -/

theorem exists_natCast_of_le {x : M.N} {n : ℕ} (h : x ≤ (n : M.N)) :
    ∃ k : ℕ, x = k := by
  induction n with
  | zero =>
    refine ⟨0, h.antisymm ?_⟩
    rw [Nat.cast_zero]
    exact Basic.n_nonneg x
  | succ n ih =>
    rcases h.eq_or_lt with he | he
    · exact ⟨_, he⟩
    · rw [Nat.cast_succ, Basic.n_discrete] at he
      exact ih he

variable {M} in
lemma _root_.OAI.NumberTheory.EffectiveVojta.Unlimited.ofNat {x : M.N} (h : Unlimited x) :
    Unlimited (M.ofNat x : M.R) := fun n => by
  rw [← M.ofNat_natCast, M.ofNat_lt]
  exact h n

/-! ## Logarithms -/

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_SearchConfiguration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First-order theory and query for a search request

`Request.cfg` combines the theory recorded in the event with a query excluding
failure of the proposed output. Its parameters represent the input and output
codes as numerals.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Shallow Encodable

universe u

variable {C : Type u} {I O : Type} [Primcodable I] [Primcodable O]
  [Nonempty I] [Nonempty O] [Named I] [Named O]

namespace Configure

section Clock
variable (C)

def clock : Clock := ⟨(z C).raw, (tick C).raw⟩

end Clock

end Configure

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_TruncatedCount
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contact data

Definition packages the two options in Theorem A; see imported files
for their respective input promises.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

/-- Contact specification. -/
def Contact (π : X ⟶ Sp k) (D : Set X) :=
  ModelContact π D ⊕ HomogContact π D

namespace Contact

/-- Contact presentation, using the given primitive element α and patch p. -/
def Presented (t : Contact π D) (α : k) (p : Patch π) (C : ContactCode) : Prop :=
  Sum.elim (fun m => m.Presented α p C) (fun m => m.Presented α p C) t

variable {F : Type} [Field F] [NumberField F]

/-- Predicate including non-exclusion; the structure map for x
determines the embedding k → F used throughout. -/
def hit (t : Contact π D) (x : X.pt F) (w : FinPlace F) : Prop :=
  Sum.elim (fun m => m.hit x w) (fun m => m.hit x w) t

end Contact

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Problem
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The finite input, its geometric semantics, and behavior required of the output

See `OAI.NumberTheory.EffectiveVojta.Statements` for the two uniform solver specifications.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace OAI.NumberTheory.EffectiveVojta

/-- The mathematical problem represented by the input. `X` is the variety,
`f : Y ⟶ X` the projective modification, `D` the divisor. Use one or more
affine patches of `X` in the isomorphism locus, of which at least one is nonempty.
(In the purely projective case take `f` the identity and for example any finite
affine open cover of `X`.) -/
structure Problem where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  X : Scheme.{0}
  π : X ⟶ sp K
  proper : IsProper π
  smooth : Smooth π
  integral : IsIntegral X

  D : X.IdealSheafData
  nc : HasNormalCrossings D
  err : X.Modules
  line : IsLine err
  big : Big π err

  Y : Scheme.{0}
  f : Y ⟶ X
  integralY : IsIntegral Y
  projective : OAI.NumberTheory.Vojta.Projective (f ≫ π)

  patches : List (Patch π)
  iso_over : ∀ p ∈ patches, IsIso (f ∣_ p.U)
  nonempty : ∃ p ∈ patches, (p.U : Set X).Nonempty

  hKD : Presentation (pb f (FixedRank.logCanonicalBundle π D))
  hA : Presentation (pb f err)
  contact : Contact π D.support

  b : ℕ
  ε : ℚ
  degree_pos : 1 ≤ b
  eps_pos : 0 < ε

attribute [instance] Problem.field Problem.nf

/-- That `u` codes `P` using primitive element `α`. The `Forall₂` is listwise:
equal lengths, and the relation at every index. -/
def Problem.Encoded (P : Problem) (α : P.K) (u : Input) : Prop :=
  u.1.1.Represents α ∧
  u.2.1 = P.b ∧
  u.2.2.val = P.ε ∧
  List.Forall₂ (fun patch (item : EqPatch × Packet) =>
    item.1.Encodes α patch ∧
    P.hKD.Realizes P.f patch α item.2.1 ∧
    P.hA.Realizes P.f patch α item.2.2.1 ∧
    P.contact.Presented α patch item.2.2.2) P.patches u.1.2

attribute [local instance] FieldOfDefinition.num

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Problem_PatchEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The patches and their associated data in an encoding
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Problem

/-- One row of `Encoded`. -/
def Row (P : Problem) (α : P.K) (p : Patch P.π) (r : EqPatch × Packet) : Prop :=
  r.1.Encodes α p ∧
  P.hKD.Realizes P.f p α r.2.1 ∧
  P.hA.Realizes P.f p α r.2.2.1 ∧
  P.contact.Presented α p r.2.2.2

end OAI.NumberTheory.EffectiveVojta.Problem
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_TopSite_Reg
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom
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

section Additive

variable [∀ x, AddCommGroup (A x)] [a.Additive]

theorem RegAt.zsmul (hs : a.RegAt x s) (n : ℤ) : a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).zsmul_mem hs n

theorem regAt_sum {ι : Type*} {I : Finset ι} {f : ι → ∀ x, A x}
    (h : ∀ i ∈ I, a.RegAt x (f i)) : a.RegAt x (∑ i ∈ I, f i) :=
  (a.regAtAddSubgroup x).sum_mem h

end Additive

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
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

theorem regAt_sum {ι : Type*} {I : Finset ι} {f : ι → R.Raw}
    (h : ∀ i ∈ I, L.RegAt x (f i)) : L.RegAt x (∑ i ∈ I, f i) :=
  Sheets.regAt_sum h

end LineBundle

end
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Ample
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ample line bundles

Ample and globally generated are absolute notions; very ample is relative
to a base, and uses an immersion into a **finite trivial** projective space.

Basic properties, such as the characterization of ample: some power is the
pullback of O(1) by an **affine** morphism to projective space (in particular
X is separated). We also include the characterization of quasi-affineness by
ampleness of the trivial bundle.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence TopologicalSpace

variable {X Y Z S : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L M : X.Line} {ι : Type}

theorem Reg.isCompact [CompactSpace X] {s : X.Raw} (h : L.Reg s) :
    IsCompact (X.unitOpen s : Set X) := by
  have := h.isAffineHom
  exact isCompact_iff_compactSpace.mpr (QuasiCompact.compactSpace_of_compactSpace (X.unitOpen s).ι)

theorem globallyGenerated_one : (1 : X.Line).GloballyGenerated :=
  fun _ => ⟨1, reg_one _, isUnit_one⟩

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Twist
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twisting sheaves of modules

Regularity in twists, iterated twists, twist functor on morphisms,
and maps out of a line bundle.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {x : X} {U : Set X} {L K : LineBundle R} {M : ModSh R} {N : ModSh R}

namespace LineBundle

def equivOfPrincipal (u : R.Rawˣ) (e : principal R u * L = K) :
    L.toMod.Equiv K.toMod :=
  e ▸ L.toMod.smulEquiv u (reg_principal R u)

theorem equivOfPrincipal_apply (u : R.Rawˣ) (e : principal R u * L = K)
    (x : X) (a : R x) :
    equivOfPrincipal u e x a = u.val x * a := by
  subst K; rfl

theorem exists_unit_of_equiv (e : L.toMod.Equiv K.toMod) :
    ∃ u, principal R u * L = K ∧ ∀ x (a : R x), e x a = u.val x * a := by
  let s : R.Raw := ModSh.lineCoeff e.toHom
  have h : (L⁻¹ * K).Reg s :=
    fun x => ModSh.twRegOn_lineCoeff e.toHom (Set.mem_univ x)
  have he (x : X) (a : R x) : e x a = s x * a := by
    rw [mul_comm]
    exact (ModSh.lineCoeff_apply e.toHom x a).symm
  have hu : IsUnit s := Pi.isUnit_iff.mpr fun x => by
    obtain ⟨a, ha⟩ := (e x).surjective (1 : R x)
    exact isUnit_iff_exists_inv.mpr ⟨a, (he x a).symm.trans ha⟩
  refine ⟨hu.unit, principal_mul_eq_iff.mpr ?_, he⟩
  rw [div_eq_mul_inv, mul_comm]
  exact h

theorem isomorphic_iff_equiv :
    L.Isomorphic K ↔ Nonempty (L.toMod.Equiv K.toMod) :=
  ⟨fun ⟨u, h⟩ => ⟨equivOfPrincipal u h⟩,
    fun ⟨e⟩ => let ⟨u, h, _⟩ := exists_unit_of_equiv e; ⟨u, h⟩⟩

end LineBundle

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quasi-coherence on ringed spaces

Definitions for the coherent cohomology library. A module is quasi-coherent
if it can locally be presented by generators and relations (arbitrary index
sets). We also define local finite type, finite presentation and the vector
bundle condition (finite locally free, not necessarily constant rank).

`GenOn`, `PresOn` and `FreeOn` describe generators, presentations and frames
on a set. They record index types, not cardinalities. Use them primarily on
**open** sets, where the meaning is standard.
`GenAt`, etc., mean the condition holds on some neighborhood; `FreeAt`
must not be confused with freeness at a single stalk.

We implement generators/relations by morphisms from free sheaves. The free
sheaf morphism API and more results about these notions are in subsequent files.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]

namespace ModSh

variable {R : RingSh.{0,u} (TopSite X)} (M : ModSh.{0,u,v} R)

/-! ## Local morphism API -/

variable {M} {x : X} {U V : Set X}

section

variable {N P : ModSh R} {f g : ∀ y, M y →ₗ[R y] N y} {s : M.Raw} {a : R.Raw}

lemma Hom.homRegAt (f : M.Hom N) (x : X) : M.HomRegAt N x f :=
  Eventually.of_forall fun _ _ hs ↦ f.regAt hs

lemma HomRegOn.homRegAt (h : M.HomRegOn N U f) (hx : U ∈ 𝓝 x) :
    M.HomRegAt N x f :=
  mem_of_superset hx fun _ hy _ hs ↦ h hy hs

namespace HomRegAt

variable (hf : M.HomRegAt N x f)
include hf

lemma regAt (hs : M.RegAt x s) : N.RegAt x (fun y ↦ f y (s y)) :=
  hf.self_of_nhds hs

lemma comp {g : ∀ y, P y →ₗ[R y] M y} (hg : P.HomRegAt M x g) :
    P.HomRegAt N x (fun y ↦ (f y).comp (g y)) := by
  filter_upwards [hf, hg] with y h k s hs using h (k hs)

end HomRegAt

end

/-! ## Basic locality lemmas -/

variable {ι κ : Type*}

lemma freeAt_iff :
    M.FreeAt x ι ↔
      ∃ g : ∀ y, (ι →₀ R y) →ₗ[R y] M y,
        (R.free ι).HomRegAt M x g ∧ ∀ᶠ y in 𝓝 x, Bijective (g y) := by
  constructor
  · rintro ⟨U, hU, g, hg, hb⟩
    exact ⟨g, hg.homRegAt hU, mem_of_superset hU fun _ hy ↦ hb _ hy⟩
  · rintro ⟨g, hg, hb⟩
    obtain ⟨U, hU, hg'⟩ := hg.homRegOn
    exact ⟨_, inter_mem hU hb, g, hg'.mono Set.inter_subset_left, fun _ hy ↦ hy.2⟩

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Free
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.extract_gMap _root_.OAI.NumberTheory.Transcendence.Geom.extract_gOver _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.gMap_global _root_.OAI.NumberTheory.Transcendence.Geom.gMap_smul _root_.OAI.NumberTheory.Transcendence.Geom.gOver_global _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.coact_chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Free sheaf API

Maps from a free sheaf are regular iff their columns are regular.
We include a criterion for testing properties of germs on generators.
Then basic generator/presentation methods including changing universes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh.{0,u} (TopSite X)} {M : ModSh.{0,u,v} R} {N : ModSh R}
variable {x : X} {U : Set X} {ι κ ι' κ' : Type*}

open QC

namespace ModSh

section

variable {f : ∀ y, (ι →₀ R y) →ₗ[R y] M y}

lemma HomRegAt.column (hf : (R.free ι).HomRegAt M x f) (i : ι) :
    M.RegAt x (fun y ↦ f y (Finsupp.single i 1)) :=
  hf.regAt (R.free_regAt_single_one x i)

lemma homRegAt_from_free_iff [Finite ι] :
    (R.free ι).HomRegAt M x f ↔
      ∀ i, M.RegAt x (fun y ↦ f y (Finsupp.single i 1)) := by
  refine ⟨HomRegAt.column, fun h ↦ ?_⟩
  refine HomRegOn.homRegAt ?_ (eventually_all.mpr fun i ↦ (h i).eventually)
  exact homRegOn_from_free_iff.mpr fun i _ hx ↦ hx i

lemma homRegAt_linearCombination [Finite ι] {s : ∀ y, ι → M y}
    (hs : ∀ i, M.RegAt x (fun y ↦ s y i)) :
    (R.free ι).HomRegAt M x (fun y ↦ Finsupp.linearCombination (R y) (s y)) :=
  homRegAt_from_free_iff.mpr fun i ↦ by simpa using hs i

end

end ModSh

/-! ## Changing generator and relation sets -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_TwistQC
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twists are locally trivial

`LineBundle` captures exactly the sheaves of modules locally free of rank one.
Twisting preserves important local properties of modules.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter Topology Function

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {x : X} {M : ModSh R} {ι κ : Type*}

namespace ModSh

theorem FreeAt.unit (h : M.FreeAt x Unit) :
    ∃ f, R.self.HomRegAt M x f ∧ ∀ᶠ y in 𝓝 x, Bijective (f y) := by
  obtain ⟨g, hg, hb⟩ := freeAt_iff.mp h
  obtain ⟨k, hk, hkb⟩ := R.freeOn_self Set.univ
  obtain ⟨i, hi, hinv⟩ := hk.exists_inverse isOpen_univ hkb
  exact ⟨_, hg.comp (hi.homRegAt univ_mem), hb.mono fun y hy =>
    let ⟨l, r⟩ := hinv y (Set.mem_univ _)
    hy.comp ⟨r.injective, l.surjective⟩⟩

section

open LineBundle

variable (e : ∀ y, R y ≃ₗ[R y] M y)

theorem exists_unit_of_freeAt (h : M.FreeAt x Unit) :
    ∃ u : R.Rawˣ, M.RegAt x (fun y => e y (u.val y)) := by
  obtain ⟨g, hg, hb⟩ := h.unit
  let s : R.Raw := fun y => (e y).symm (g y (1 : R y))
  refine ⟨unitize s, (hg.regAt (R.regAt_one x)).congr ?_⟩
  filter_upwards [hb] with y hy
  obtain ⟨a, ha⟩ := hy.2 (e y 1)
  change R y at a
  have : IsUnit (s y) := by
    apply isUnit_iff_exists_inv'.mpr
    refine ⟨a, (e y).injective ?_⟩
    show e y (a • (e y).symm _) = _
    rw [map_smul, LinearEquiv.apply_symm_apply, ← map_smul]
    rw [show a • (1 : R y) = a from mul_one _]
    exact ha
  rw [unitize_apply this]
  exact ((e y).apply_symm_apply _).symm

theorem regAt_ofStalk_iff {u : R.Rawˣ} (hu : M.RegAt x (fun y => e y (u.val y)))
    (s : R.Raw) :
    M.RegAt x (fun y => e y (s y)) ↔ R.RegAt x (↑(u⁻¹) * s) := by
  suffices ∀ t : R.Raw, M.RegAt x (fun y => e y (t y * u.val y)) ↔ R.RegAt x t by
    rw [← this]
    change _ ↔ M.RegAt x (fun y => e y ((↑(u⁻¹) * s * u.val) y))
    rw [mul_comm _ u.val, Units.mul_inv_cancel_left]
  intro t
  have hm (t : R.Raw) (ht : R.RegAt x t) :
      M.RegAt x (fun y => e y (t y * u.val y)) :=
    (ht.smul hu).congr (Eventually.of_forall fun y => (map_smul (e y) (t y) _).symm)
  refine ⟨Sheets.regAt_reflect (f := fun y a => e y (a * u.val y)) hm ?_, hm t⟩
  exact Eventually.of_forall fun y => (e y).injective.comp (isUnit_apply u y).isRegular.right

/-- Realize any locally rank-one free module with a given basis at each stalk
as a line bundle. -/
theorem exists_lineBundle_regAt (h : ∀ x, M.FreeAt x Unit) :
    ∃ L : LineBundle R, ∀ x s, L.RegAt x s ↔ M.RegAt x (fun y => e y (s y)) := by
  let A : Atlas R :=
    { Frame x u := M.RegAt x (fun y => e y (u.val y))
      cover x := exists_unit_of_freeAt e (h x)
      eventually := fun {_ _} => Sheets.RegAt.eventually
      compat hu hv := (regAt_ofStalk_iff e hu _).mp hv }
  refine ⟨A.line, fun x s => ?_⟩
  obtain ⟨u, hu⟩ := A.cover x
  rw [(A.regAt_line hu).frame_iff, regAt_ofStalk_iff e hu]

end

theorem exists_lineBundle_iff :
    (∃ L : LineBundle R, Nonempty (L.toMod.Equiv M)) ↔ ∀ x, M.FreeAt x Unit := by
  constructor
  · rintro ⟨L, ⟨e⟩⟩ x
    exact (L.freeAt x).of_bijective (e.toHom.homRegAt x)
      (Eventually.of_forall fun y => (e y).bijective)
  · intro h
    have he (x) : Nonempty (R x ≃ₗ[R x] M x) := by
      obtain ⟨g, _, hb⟩ := (h x).unit
      exact ⟨LinearEquiv.ofBijective (g x) hb.self_of_nhds⟩
    let e := fun x => (he x).some
    obtain ⟨L, hL⟩ := exists_lineBundle_regAt e h
    exact ⟨L, ⟨{ stalk := e, good := Sheets.map_of_regAt fun x s => (hL x s).mp }⟩⟩

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Finite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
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

namespace ModSh

open OAI.NumberTheory.Transcendence.QC

/-! ## Stalks -/

lemma FreeAt.exists_basis (h : M.FreeAt x ι) : Nonempty (Module.Basis ι (R x) (M x)) := by
  obtain ⟨g, _, hb⟩ := freeAt_iff.mp h
  exact ⟨.ofRepr (LinearEquiv.ofBijective (g x) hb.self_of_nhds).symm⟩

/-! ## Propagation under finite type -/

/-! ## Finite generators -/

end ModSh

/-! ## Descending and lifting maps -/

namespace ModSh

open OAI.NumberTheory.Transcendence.QC

lemma freeOn_iff_basis :
    M.FreeOn U ι ↔ ∃ s : ι → M.Raw, (∀ i, M.RegOn U (s i)) ∧
      ∀ x ∈ U, ∃ b : Module.Basis ι (R x) (M x), ∀ i, b i = s i x := by
  constructor
  · rintro ⟨g, hg, hb⟩
    exact ⟨_, hg.column, fun x hx ↦ (free_bijective_iff _).mp (hb x hx)⟩
  · rintro ⟨s, hs, hb⟩
    exact ⟨fun x ↦ Finsupp.linearCombination (R x) (fun i ↦ s i x),
      homRegOn_linearCombination hs, fun x hx ↦
        (linearCombination_bijective_iff _).mpr (hb x hx)⟩

lemma freeAt_iff_basis [Finite ι] :
    M.FreeAt x ι ↔ ∃ s : ι → M.Raw, (∀ i, M.RegAt x (s i)) ∧
      ∀ᶠ y in 𝓝 x, ∃ b : Module.Basis ι (R y) (M y), ∀ i, b i = s i y := by
  rw [freeAt_iff]
  constructor
  · rintro ⟨g, hg, hb⟩
    exact ⟨_, hg.column, hb.mono fun _ ↦ (free_bijective_iff _).mp⟩
  · rintro ⟨s, hs, hb⟩
    exact ⟨fun y ↦ Finsupp.linearCombination (R y) (fun i ↦ s i y),
      homRegAt_linearCombination hs, hb.mono fun _ ↦ (linearCombination_bijective_iff _).mpr⟩

end ModSh

/-! ## Sections of a free sheaf -/

/-! ## Pullback -/

namespace ModSh

variable {Y : Type} [TopologicalSpace Y] {S : RingSh (TopSite Y)}

namespace IsPullOn

open OAI.NumberTheory.Transcendence.QC

variable {L : ModSh S} {W : Set Y} {f : Y → X}
  {σ : ∀ y, R (f y) → S y} {i : ∀ y, M (f y) → L y}
  (h : IsPullOn M L W f σ i)

include h

variable {y : Y}

lemma freeOn (hf : Set.MapsTo f W U) (hm : M.FreeOn U ι) :
    L.FreeOn W ι := by
  obtain ⟨s, hs, hb⟩ := freeOn_iff_basis.mp hm
  refine freeOn_iff_basis.mpr ⟨_, fun j ↦ h.regOn hf (hs j), fun y hy ↦ ?_⟩
  obtain ⟨_, _, hbc⟩ := h.bc y hy
  obtain ⟨b, e⟩ := hb _ (hf hy)
  exact ⟨hbc.basis b, fun j ↦ by rw [IsBC.basis_apply, e]⟩

lemma freeAt (hy : W ∈ 𝓝 y) (hm : M.FreeAt (f y) ι) :
    L.FreeAt y ι := by
  obtain ⟨U, hU, hm'⟩ := hm
  exact ⟨W ∩ f ⁻¹' U, inter_mem hy (h.continuousAt y (mem_of_mem_nhds hy) hU),
    (h.mono Set.inter_subset_left).freeOn (fun _ h ↦ h.2) hm'⟩

end IsPullOn

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_AssocSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Associated log structure and strictness on sites

For a sheaf of pre-log rings we construct its associated log structure.
Apply logification stalkwise; construct sheets via the induced coaction
of the Godement comonad on the family of monoids.
For morphisms over a geometric map we define strictness, prove its
universal mapping property, and construct log pullback.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site

variable {X : Site} {Y : Site} {Z : Site}
variable {f : Geom Y X} {g : Geom Z Y}

variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}

namespace PrelogSh

variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}

namespace Map

variable {φ : P.Map Q a} {ψ : Q.Map R b}

namespace IsStrict

lemma of_trivial (φ : P.Map Q a) (hq : ∀ p m, IsUnit (Q.α p m)) : φ.IsStrict :=
  fun p => .of_trivial _ (fun m => (φ.comm p m) ▸ hq p _) (hq p)

lemma ext (h : φ.IsStrict) (hr : R.IsLog) {ψ τ : Q.Map R b}
    (he : ∀ m, ψ.rawMap (φ.rawMap m) = τ.rawMap (φ.rawMap m)) :
    ψ = τ := by
  have e : ψ.comp φ = τ.comp φ := Map.ext_raw he
  exact Map.ext (funext fun p => (h (g p)).ext (hr p) fun m =>
    congrArg (fun u => Map.map u p m) e)

lemma raw_ext (h : φ.IsStrict) (hr : R.IsLog) {g' : Geom Z Y} {b' : RingSh.Map g' B C}
    (ψ : Q.Map R b) (τ : Q.Map R b')
    (e : g = g') (eb : ∀ s, b.rawMap s = b'.rawMap s)
    (he : ∀ m, ψ.rawMap (φ.rawMap m) = τ.rawMap (φ.rawMap m))
    (n : Q.Raw) : ψ.rawMap n = τ.rawMap n := by
  subst g'
  cases RingSh.Map.ext_raw eb
  rw [h.ext hr he]

end IsStrict

end Map

lemma unitsMap_strict (a : RingSh.Map f A B) : (unitsMap a).IsStrict :=
  .of_trivial _ (fun _ _ => Units.isUnit _)

end PrelogSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Restrict
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction of scalars for modules on a site

`σ.restrictMod M` is the restriction of scalars of `M` along
a ring map `σ`. We deliberately use ordinary (`semireducible`)
transparency: different module structures might be placed on the
same underlying sheaf. There is an explicit (identity on stalks)
semilinear map `σ.restrictMap M` to the original module.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {f : Geom X Y}
  {R R' : RingSh X} {S S' : RingSh Y}

namespace RingSh.Map

/-- A ring map as module map. -/
def toMod (φ : Map f S R) : ModSh.Map φ S.self R.self where
  stalk p := {
    __ := φ p
    map_smul' := map_mul (φ p) }
  good := φ.good

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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
-- module Solutions.OAIQ844VE.Transcendence_Deep_Lisse_Near
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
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

theorem Good.pair {s : S.Fam A U} {t : S.Fam B U} (hs : a.Good s) (ht : b.Good t) :
    (a.prod b).Good (fun p x => (s p x, t p x)) := ⟨hs, ht⟩

theorem map_fst (a : Sheets A) (b : Sheets B) : (a.prod b).Map a (fun _ => Prod.fst) :=
  fun _ _ h => h.1

theorem map_snd (a : Sheets A) (b : Sheets B) : (a.prod b).Map b (fun _ => Prod.snd) :=
  fun _ _ h => h.2

theorem Map₂.uncurry {f : ∀ p, A p → B p → C p} (hf : a.Map₂ b c f) :
    (a.prod b).Map c (fun p x => f p x.1 x.2) := fun _ _ h => hf h.1 h.2

theorem Map.curry {f : ∀ p, A p × B p → C p} (hf : (a.prod b).Map c f) :
    a.Map₂ b c (fun p x y => f p (x, y)) := fun _ _ _ hs ht => hf (hs.pair ht)

end Sheets

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_QC_Presentations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generators and presentations are categorical

For comparison with Mathlib. We show that the concrete notions on an
open set (generators, presentations) admit categorical interpretations
on the subspace. Category instances are scoped.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.Bridge

open CategoryTheory Limits

open ModSh

universe u
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0,u} (TopSite X)}

scoped instance instCategoryModSh : Category (ModSh.{0,u,u} R) where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp := Hom.comp_id
  comp_id := Hom.id_comp
  assoc _ _ _ := (Hom.comp_assoc ..).symm

/-! ## The restricted free module represents a coproduct -/

end QC.Bridge
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Boundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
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

lemma cuts_cartier (h : I.IsCartier) :
    Cuts I (cartierLine I) (cartierSection I) := by
  obtain ⟨L, s, hL⟩ := h.exists_line
  obtain ⟨a, b⟩ : (cartierLine I).Reg (cartierSection I) ∧
      ∀ x, I.stalk x = Ideal.span {cartierSection I x} :=
    Classical.epsilon_spec (p := fun p : X.Line × X.Raw =>
      p.1.Reg p.2 ∧ ∀ x, I.stalk x = Ideal.span {p.2 x}) ⟨(L, s), hL⟩
  exact ⟨a, b⟩

namespace Cuts

lemma exists_quotient (hs : Cuts I L s) (ht : Cuts J M t) (h : I.IsCartier)
    (hle : J ≤ I) :
    ∃ u : X.Raw, (M / L).Reg u ∧ s * u = t ∧
      ∀ x, IsUnit (u x) ↔ J.stalk x = I.stalk x := by
  choose u hu using fun x => (hs.dvd_iff ht x).mpr (stalk_mono hle x)
  have he : s * u = t := funext fun x => (hu x).symm
  refine ⟨u, hs.reg.div (hs.regular h) ?_, he, ?_⟩
  · rw [he, mul_div_cancel]
    exact ht.reg
  · intro x
    rw [← (stalk_mono hle x).ge_iff_eq, hs.stalk, ht.stalk, hu x,
      span_le_mul_iff (hs.regular h x)]

lemma exists_iso (hs : Cuts I L s) (ht : Cuts I M t) (h : I.IsCartier) :
    ∃ u : X.Rawˣ, (M / L).Reg u.val ∧ s * u.val = t := by
  obtain ⟨u, hr, he, hu⟩ := hs.exists_quotient ht h le_rfl
  exact ⟨(Pi.isUnit_iff.mpr (fun x => (hu x).mpr rfl)).unit, hr, he⟩

lemma isomorphic (hs : Cuts I L s) (ht : Cuts I M t) (h : I.IsCartier) :
    L.Isomorphic M :=
  have ⟨u, hr, _⟩ := hs.exists_iso ht h
  ⟨u, by rw [← hr.eq_principal, div_mul_cancel]⟩

end Cuts

lemma cartierLine_top : (cartierLine (X := X) ⊤).Isomorphic 1 :=
  (cuts_cartier isCartier_top).isomorphic Cuts.top isCartier_top

variable {D : Set X} {E : Set Y}

lemma cuts_boundary (h : (boundaryIdeal D).IsCartier) :
    Cuts (boundaryIdeal D) (boundaryLine D) (boundarySection D) :=
  cuts_cartier h

lemma boundaryLine_empty : (boundaryLine (X := X) ∅).Isomorphic 1 := by
  rw [boundaryLine, boundaryIdeal_empty]
  exact cartierLine_top

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_LineBundle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

/-! ### Line of a divisor -/

lemma effectiveCartier_iff (D : X.IdealSheafData) : IsEffectiveCartier D ↔ D.IsCartier :=
  Scheme.IdealSheafData.isCartier_iff.symm

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_Big
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

lemma Big.qEff (h : Big L) : QEff L :=
  let ⟨d, hd, s, hs, hx, _⟩ := h
  ⟨d, hd, s, hs, hx⟩

lemma big_of_section {s : X.Raw} (hs : L.Reg s) (hx : ∃ x, IsUnit (s x))
    (ha : IsAffineOpen (X.unitOpen s)) : Big L :=
  ⟨1, Nat.one_pos, s, by rw [pow_one]; exact hs, hx, ha⟩

section

variable [Nonempty X]

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.GloballyGenerated.eff (h : L.GloballyGenerated) :
    Eff L := let x := Classical.ofNonempty; let ⟨s, hs, hx⟩ := h x; ⟨s, hs, x, hx⟩

lemma eff_one : Eff (1 : X.Line) := globallyGenerated_one.eff

lemma qEff_one : QEff (1 : X.Line) := eff_one.qEff

end

variable [IrreducibleSpace X]

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Reg.isUnit_gen {s : X.Raw}
    (hs : L.Reg s) (hx : ∃ x, IsUnit (s x)) : IsUnit (s (genericPoint X)) := by
  obtain ⟨x, hx⟩ := hx
  exact hs.mem_unitOpen.mp (((genericPoint_spec X).mem_open_set_iff (X.unitOpen s).isOpen).mpr
    ⟨x, trivial, hs.mem_unitOpen.mpr hx⟩)

lemma Eff.exists_section (h : Eff L) : ∃ s : X.Raw, L.Reg s ∧ IsUnit (s (genericPoint X)) :=
  let ⟨s, hs, hx⟩ := h
  ⟨s, hs, hs.isUnit_gen hx⟩

variable [CompactSpace X] [QuasiSeparatedSpace X]

-- Next two proofs adapted from Transcendence.Geo.Proj.AmplePowers.
-- As for IsAmple.exists_unitOpen_le, at the generic point.
lemma Big.exists_unitOpen_le (h : Big L) {U : X.Opens} (hU : genericPoint X ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ genericPoint X ∈ X.unitOpen s ∧
      IsAffineOpen (X.unitOpen s) ∧ X.unitOpen s ≤ U := by
  obtain ⟨d, hd, t, ht, hu, ha⟩ := h
  obtain ⟨b, hi, hb⟩ := ha.exists_basicOpen_le (⟨_, hU⟩ : U)
    (ht.mem_unitOpen.mpr (ht.isUnit_gen hu))
  obtain ⟨n, hn, s, hs, -, e⟩ :=
    ((eventually_gt_atTop 0).and (ht.eventually_extend_func (X.regOn_rawOf _ b))).exists
  rw [Scheme.unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le b)] at e
  refine ⟨d*n, Nat.mul_pos hd hn, s, by rwa [pow_mul], ?_⟩
  rw [e]
  exact ⟨hb, ha.basicOpen b, hi⟩

lemma Big.exists_eventually_unitOpen (h : Big L) (M : X.Line)
    {U : X.Opens} (hx : genericPoint X ∈ U) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧ IsAffineOpen V ∧ V ≤ U ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.unitOpen s = V := by
  let x := genericPoint X
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨v, hv⟩ := M.exists_frame' x
  obtain ⟨W, hxW, hu⟩ := hu.exists_regOn
  obtain ⟨Z, hxZ, hv⟩ := hv.exists_regOn
  obtain ⟨d, hd, t, ht, hxt, ha, hi⟩ :=
    h.exists_unitOpen_le (show x ∈ U ⊓ W ⊓ Z from ⟨⟨hx, hxW⟩, hxZ⟩)
  refine ⟨_, hxt, ha, fun _ hy => (hi hy).1.1, eventually_of_progressions hd fun r => ?_⟩
  have hr : (L^r * M).RegOn (X.unitOpen t) (u ^ r * v).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact fun _ hy => ((hu (hi hy).1.2).pow r).mul (hv (hi hy).2)
  filter_upwards [ht.eventually_extend hr] with n hn
  obtain ⟨s, hs, -, e⟩ := hn
  exact ⟨s, by rwa [pow_add, pow_mul, mul_assoc], by rw [e, Scheme.unitOpen_coe_unit, inf_top_eq]⟩

lemma Big.eventually_eff_big (h : Big L) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, Eff (L^n * M) ∧ Big (L^n * M) := by
  obtain ⟨V, hx, ha, -, h⟩ := h.exists_eventually_unitOpen M (U := ⊤) trivial
  filter_upwards [h] with n hn
  obtain ⟨s, hs, rfl⟩ := hn
  exact ⟨⟨s, hs, _, hs.mem_unitOpen.mp hx⟩, big_of_section hs ⟨_, hs.mem_unitOpen.mp hx⟩ ha⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Differential criteria for formal coordinates

Partial coordinates (over a formally smooth map) iff the differentials are
split independent; full charts iff basis. In particular existence of
charts in the essentially finite type smooth local case.
-/

section
noncomputable section

open Function KaehlerDifferential
open scoped TensorProduct

universe u v w

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  {ι κ : Type*} {f : R →+* A} {z : ι → A}

namespace RingHom
open Module

section Algebra

variable [Algebra R A]

lemma FormalChart.basis_apply (h : (algebraMap R A).FormalChart z) (i : ι) :
    h.basis i = D R A (z i) := by
  simp [basis]

end Algebra

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_LogSch
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log schemes

`LogSch` bundles a small scheme with a Zariski log structure, no further
hypotheses. We give the category, log pullback (`LogSch.pull`) and its
cartesian property, as well as trivial and divisorial examples.

`LogFam S` is the category of log schemes over S. `A.Map B u` are morphisms
over varying base, `DMap` for diagrams thereof.

Morphisms `f` have fields `f.hom`, `f.log`. Use `f.rawMap` on discontinuous
monoid sections and `f.hom.rawMap` on discontinuous ring sections.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Filter Topology

namespace LogSch

variable {S T U : LogSch}

abbrev M (S : LogSch) := S.log.M

namespace Hom

namespace IsStrict

variable {f : S ⟶ T} {g : T ⟶ U}

lemma cartesian (hg : g.IsStrict) {f f' : S ⟶ T}
    (e : f.hom = f'.hom) (h : f ≫ g = f' ≫ g) : f = f' :=
  Hom.ext e <| PrelogSh.Map.IsStrict.raw_ext hg S.isLog f.log f'.log
    (by rw [e]) (by rw [e]; intros; rfl)
    (fun m => congrArg (fun k : S ⟶ U => k.rawMap m) h)

lemma mono (hg : g.IsStrict) [Mono g.hom] : Mono g :=
  ⟨fun _ _ h => hg.cartesian ((cancel_mono g.hom).mp (congrArg hom h)) h⟩

end IsStrict

end Hom

variable {X Y Z : Scheme.{0}}

lemma unitsMap_strict (f : X ⟶ Y) : (unitsMap f).IsStrict :=
  PrelogSh.unitsMap_strict f.map𝒪

lemma trivialAt_units (X : Scheme.{0}) (x : X) : (units X).TrivialAt x :=
  fun _ => Units.isUnit _

end LogSch

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Spectral_Tower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Spectral
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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


variable [Stages I] [X.Good]

open Topology

variable {X}

/-! ## Opens -/

variable (X)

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
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Local
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

/-! ## Restriction to opens -/

/-! ## Local criteria -/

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

end OAI.NumberTheory.Transcendence.Spread.Tower
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Limit_Approximation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instGoodSpecOfGood _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec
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

end OAI.NumberTheory.Transcendence.Spread
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_LocalGenerator
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local generators of the log canonical bundle
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

/-- Étale coordinates whose product cuts out precisely the reduced boundary.
The coordinates other than those required for the boundary will be units at `x`. -/
structure IsLogChart (f : X ⟶ S) (D : Set X) (x : X) {ι : Type} [Fintype ι]
    (z : ι → X.Os x) : Prop where
  chart : f.Chart x z
  eqn : (boundaryIdeal D).stalk x = Ideal.span {∏ i, z i}

open KaehlerDifferential

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_SimpleCrossings
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

lemma snc_empty (f : X ⟶ S) [Smooth f] : SNC f ∅ := by
  refine ⟨Empty, Empty.elim, Scheme.Hom.snc_empty.mpr inferInstance, ?_⟩
  simp

lemma SNC.dense_compl (h : SNC f D) : Dense Dᶜ := by
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  rw [eq_iUnion hD, Set.compl_iUnion]
  apply Set.Finite.dense_sInter (Set.finite_range _)
  · rintro _ ⟨i, rfl⟩
    exact (I i).support.isClosed.isOpen_compl
  · rintro _ ⟨i, rfl⟩
    exact (hs.isCartier i).dense_compl

lemma NC.dense_compl (h : NC f D) : Dense Dᶜ := by
  intro x
  obtain ⟨Y, p, _, ⟨y, rfl⟩, hs⟩ := h x
  exact closure_mono (Set.image_subset_iff.mpr Set.Subset.rfl)
    (mem_closure_image p.continuous.continuousAt (hs.dense_compl y))

lemma SNC.precomp (h : SNC f D) (p : Y ⟶ X) [Smooth p] :
    SNC (p ≫ f) (p ⁻¹' D) := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact ⟨_, _, hs.precomp p, supports_comap hD p⟩

open CategoryTheory.Limits

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Reduced
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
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

lemma mul_eq_inf {I J : X.IdealSheafData} (hI : I.IsCartier)
    (h : (I.comap J.subschemeι).IsCartier) :
    I * J = I ⊓ J := by
  apply ext_stalk
  intro x
  rw [stalk_mul, stalk_inf]
  by_cases hx : x ∈ J.support
  · obtain ⟨y, rfl⟩ := J.range_subschemeι.ge hx
    obtain ⟨a, _, ha⟩ := hI.exists_stalk (J.subschemeι y)
    let φ := J.subschemeι.mapOs y
    have hφ : φ a ∈ (J.subscheme.Os y)⁰ := by
      apply (h.principal y).of_le_span
      rw [stalk_comap, ha, Ideal.map_span, Set.image_singleton]
    rw [ha, ← ker_mapOs_subschemeι]
    refine le_antisymm Ideal.mul_le_inf ?_
    rintro b ⟨hb, hb'⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (show φ c = 0 from ?_)
    rw [← mul_cancel_left_mem_nonZeroDivisors hφ, mul_zero, ← map_mul]
    exact hb'
  · rw [mem_support_iff_stalk_ne_top, not_ne_iff] at hx
    rw [hx, Ideal.mul_top, inf_top_eq]

variable {f : X ⟶ S} {D : Set X} {ι : Type} {I : ι → X.IdealSheafData}

variable {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}

open CategoryTheory.Limits TopologicalSpace

open IsLocalRing

lemma ideal_map_injective (p : Y ⟶ X) [Flat p] (y : Y) :
    Function.Injective (Ideal.map (p.mapOs y)) :=
  letI := (p.mapOs y).toAlgebra
  have : Module.FaithfullyFlat (X.Os (p y)) (Y.Os y) := p.faithfullyFlat_mapOs y
  Ideal.map_injective_of_faithfullyFlat

open Filter Topology

lemma isCartier_of_etaleLocal {J : X.IdealSheafData}
    (h : ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
      x ∈ Set.range p ∧ (J.comap p).IsCartier) : J.IsCartier := by
  refine isCartier_of_exists_span fun x => ?_
  obtain ⟨Y, p, _, ⟨y, rfl⟩, hc⟩ := h x
  have hp (z : Y) : PrincipalCartier (J.stalk (p z)) :=
    principalCartier_of_faithfullyFlat _ (p.faithfullyFlat_mapOs z) (by
      rw [← stalk_comap]
      exact hc.principal z)
  obtain ⟨a, _, ha⟩ := hp y
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  refine ⟨s, hs, ?_⟩
  rw [← p.isOpenMap.map_nhds_eq p.continuous.continuousAt, eventually_map]
  refine ((hc.fg.fgAt y).eventually_eq ((fgAt_span_singleton hs).comap p y)
    (by rw [stalk_comap, ha])).mono fun z hz => ?_
  rw [stalk_comap] at hz
  have e := ideal_map_injective p z hz
  exact ⟨e, (hp z).of_le_span e.le⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Chart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local boundary coordinate systems

We find log charts on relative SNC pairs over reduced bases.
Differential independence in all characteristics is built into the definitions.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {x : X} {ι : Type} [Fintype ι]

open Scheme.IdealSheafData
open scoped nonZeroDivisors

namespace IsLogChart

variable {z : ι → X.Os x}

lemma reindex {κ : Type} [Fintype κ] (h : IsLogChart f D x z) (e : κ ≃ ι) :
    IsLogChart f D x (z ∘ e) :=
  ⟨h.chart.reindex e, (e.prod_comp z).symm ▸ h.eqn⟩

lemma regular (h : IsLogChart f D x z) (i : ι) : z i ∈ (X.Os x)⁰ :=
  h.chart.coord.mem_nonZeroDivisors i

lemma ne_zero (h : IsLogChart f D x z) (i : ι) : z i ≠ 0 :=
  nonZeroDivisors.ne_zero (h.regular i)

lemma isUnit_off (h : IsLogChart f D x z) (hD : IsClosed D) (hx : x ∉ D) (i : ι) :
    IsUnit (z i) := by
  rw [← mem_support_boundaryIdeal hD, mem_support_iff_stalk_ne_top, not_ne_iff,
    h.eqn, Ideal.span_singleton_eq_top] at hx
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem z (Finset.mem_univ i)) hx

lemma associated (h : IsLogChart f D x z) (hc : (boundaryIdeal D).IsCartier) :
    Associated (boundarySection D x) (∏ i, z i) := by
  obtain ⟨u, hu, e⟩ := exists_unit_of_span_eq ((cuts_boundary hc).regular hc x)
    (((cuts_boundary hc).stalk x).symm.trans h.eqn)
  exact ⟨hu.unit, (mul_comm _ _).trans e⟩

open Filter Topology

lemma eventually (w : ι → X.Raw) (h : IsLogChart f D x fun i => w i x)
    (hw : ∀ i, X.RegAt x (w i)) (hc : (boundaryIdeal D).IsCartier) :
    ∀ᶠ y in 𝓝 x, IsLogChart f D y fun i => w i y := by
  have hr : X.RegAt x (∏ i, w i) := (X.regAtSubring x).prod_mem fun i _ => hw i
  filter_upwards [h.chart.eventually w hw,
    (hc.fg.fgAt x).eventually_eq (fgAt_span_singleton hr)
      (by rw [Finset.prod_apply]; exact h.eqn)] with y hy he
  exact ⟨hy, by rw [he, Finset.prod_apply]⟩

end IsLogChart

open KaehlerDifferential

omit [Fintype ι] in
lemma exists_chart_unit {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
    {φ : R →+* A} {κ : Type} {z : ι → A} {t : κ → A}
    (h : φ.FormalChart (Sum.elim z t)) :
    ∃ t' : κ → A, φ.FormalChart (Sum.elim z t') ∧ ∀ j, IsUnit (t' j) := by
  classical
  let := φ.toAlgebra
  have h' : (algebraMap R A).FormalChart (Sum.elim z t) := h
  have : ∀ j, ∃ a, IsUnit a ∧ KaehlerDifferential.D R A (t j) = KaehlerDifferential.D R A a := by
    intro j
    by_cases hu : IsUnit (t j)
    · exact ⟨_, hu, rfl⟩
    · have hv := IsLocalRing.isUnit_or_isUnit_of_add_one
        (show (t j + 1) + -(t j) = 1 by simp)
      exact ⟨_, hv.resolve_right (fun h' => hu (by simpa using h'.neg)), by simp⟩
  choose t' ht' hd using this
  refine ⟨t', RingHom.FormalChart.of_basis h'.formallySmooth h'.basis ?_, ht'⟩
  intro i
  rw [h'.basis_apply]
  cases i
  · rfl
  · exact hd _

open Scheme.Hom

lemma stalk_prod_active (I : ι → X.IdealSheafData) [Fintype (active x I)]
    {z : active x I → X.Os x} (hz : ∀ i : active x I, (I i).stalk x = Ideal.span {z i}) :
    (∏ i, I i).stalk x = Ideal.span {∏ i, z i} := by
  classical
  rw [stalk_prod, ← Ideal.prod_span_singleton]
  let s := Finset.univ.filter fun i => x ∈ (I i).support
  rw [← Finset.prod_subset (Finset.subset_univ s), Finset.prod_subtype s
    (p := fun i => x ∈ (I i).support) (by simp [s])]
  · exact Finset.prod_congr rfl fun i _ => hz i
  · intro i _ hi
    have : x ∉ (I i).support := fun h => hi (by simp [s, h])
    rw [mem_support_iff_stalk_ne_top, not_ne_iff] at this
    rw [this, Ideal.one_eq_top]

open Filter Topology OAI.NumberTheory.Transcendence LineBundle

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_AffineChart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

lemma coord_open_iff (i : ι) (x : 𝔸(ι; S)) :
    x ∈ 𝔸(ι; S).basicOpen (coord S i) ↔ IsUnit (raw S i x) := by
  rw [raw_apply]
  exact Scheme.mem_basicOpen _ (coord S i) x trivial

lemma coord_closed_iff (i : ι) (x : 𝔸(ι; S)) :
    x ∉ 𝔸(ι; S).basicOpen (coord S i) ↔ x ∈ (coordIdeal S i).support := by
  rw [coord_open_iff, mem_support_iff_stalk_ne_top, stalk_coordIdeal, Ne,
    Ideal.span_singleton_eq_top]

namespace CrossingChart

variable {a : X ⟶ 𝔸(ι; S)} {J : Set ι}

lemma labels (h : CrossingChart f D a J) :
    f.SNC fun i : J => (coordIdeal S i.val).comap a := by
  have := h.finite
  have := h.etale
  rw [← h.over]
  exact ((snc_coordIdeal ι S).precomp a).restrict Subtype.val_injective

lemma supports (h : CrossingChart f D a J) (x : X) :
    x ∈ D ↔ ∃ i : J, x ∈ ((coordIdeal S i.val).comap a).support := by
  simp only [h.mem_iff, coord_closed_iff, mem_support_comap, Subtype.exists,
    exists_prop]

lemma snc (h : CrossingChart f D a J) : SNC f D :=
  ⟨_, _, h.labels, h.supports⟩

end CrossingChart

open Filter Topology

section Charts

variable [Fintype ι] {x : X} {z : ι → X.Os x}

lemma IsLogChart.mem_iff (h : IsLogChart f D x z) (hD : IsClosed D) :
    x ∈ D ↔ ∃ i, ¬ IsUnit (z i) := by
  rw [← not_iff_not]
  push Not
  refine ⟨fun hx => h.isUnit_off hD hx, fun hu => ?_⟩
  rw [← mem_support_boundaryIdeal hD, mem_support_iff_stalk_ne_top, not_ne_iff,
    h.eqn, Ideal.span_singleton_eq_top]
  exact Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one (fun _ _ => hu _)

lemma IsLogChart.exists_affine_open_raw (w : ι → X.Raw)
    (h : IsLogChart f D x (fun i => w i x)) (hw : ∀ i, X.RegAt x (w i))
    (hc : (boundaryIdeal D).IsCartier) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ (U : Set X) ⊆ s ∧
      (∀ i, X.RegOn U (w i)) ∧
      ∀ y ∈ U, IsLogChart f D y (fun i => w i y) := by
  obtain ⟨V, hV, hVo, hx⟩ := mem_nhds_iff.mp
    (((h.eventually w hw hc).and (eventually_all.mpr (fun i => (hw i).eventually))).and
     (eventually_mem_set.mpr hs))
  obtain ⟨U, hU, hxU, e⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V, hVo⟩) hx
  exact ⟨U, hU, hxU, fun _ hy => (hV (e hy)).2,
    fun i _ hy => (hV (e hy)).1.2 i,
    fun _ hy => (hV (e hy)).1.1⟩

end Charts

lemma EtaleLocallyCrossing.nc (h : EtaleLocallyCrossing f D) : NC f D := by
  intro x
  obtain ⟨_, _, hp, hx, _, _, _, ha⟩ := h x
  exact ⟨_, _, hp, hx, ha.snc⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_CrossingsDescent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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

lemma descent_tower {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (U : Tower I) [U.Good] (s : ∀ j, U.obj j ⟶ S)
    (sn : U.Natural (Tower.const I S) s)
    (se : ∀ j, j ≠ ⊤ → Etale (s j))
    (sf : ∀ j, j ≠ ⊤ → fpqc (U.map (le_top (a := j))))
    (b : B ⟶ S) [IsFP b] (y : Y ⟶ U.obj ⊤) [IsFP y]
    (g : Y ⟶ B) (e : g ≫ b = y ≫ s ⊤) :
    Nonempty (Data b (s ⊤) y g) := by
  have c := Tower.cartesian_const (I := I) b
  let P := Tower.pb c.natural sn
  let p : ∀ j, P.obj j ⟶ U.obj j := fun _ => pullback.snd _ _
  let q : ∀ j, P.obj j ⟶ B := fun _ => pullback.fst _ _
  have cp : P.Cartesian U p := c.pb_snd sn
  have fp (j) : IsFP (p j) := inferInstanceAs (IsFP (pullback.snd b (s j)))
  have := cp.good fp
  let l : Y ⟶ P.obj ⊤ := pullback.lift g y e
  have ls : l ≫ p ⊤ = y := pullback.lift_snd ..
  have : IsFP (l ≫ p ⊤) := ls.symm ▸ ‹IsFP y›
  have := IsFP.of_comp l (p ⊤)
  have := Approximation.assemblyStep.{0}
  obtain ⟨j, hj, Z, v, a, -, sq⟩ := (Approximation.descends P l).exists_stage
  have et := se j hj
  have pq : P.map le_top ≫ q j = q ⊤ :=
    (Tower.natural_pb_fst c.natural sn le_top).trans (Category.comp_id _)
  refine ⟨{
    S' := U.obj j
    i := s j
    r := U.map le_top
    flat := sf j hj
    eq := (sn le_top).trans (Category.comp_id _)
    Z := Z
    a := a
    z := v ≫ p j
    sq := ls ▸ sq.paste_vert (cp le_top)
    f := v ≫ q j
    comm := ?_
    model := ?_
  }⟩
  · rw [Category.assoc, Category.assoc]
    exact congrArg (v ≫ ·) pullback.condition
  · rw [sq.w_assoc, pq]
    exact pullback.lift_fst ..

end NCDescent

open NCDescent

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_SmoothCharts
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace

namespace OAI.NumberTheory.Transcendence.Geo.SmoothID

open Scheme Scheme.Hom IdealSheafData

universe u
variable {X S : Scheme.{u}} {ι : Type u} {k : Type u} [Field k]

/-- Local definition: at each point, ideal generated by product of
parameters independent in the cotangent space. -/
@[expose] def localParameters (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (n : ℕ) (z : Fin n → maximalIdeal (X.Os x)),
    LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) ∧
    I.stalk x = Ideal.span {∏ i, (z i).val}

section

variable {f : X ⟶ Sp k}

lemma stalk_aux {κ : Type*} [Fintype κ]
    {D : κ → X.IdealSheafData} {x : X} {n : ℕ} {z : Fin n → maximalIdeal (X.Os x)}
    (e : Fin n ≃ active x D)
    (h : ∀ i, (D (e i)).stalk x = Ideal.span {(z i).val}) :
    (∏ i, D i).stalk x = Ideal.span {∏ i, (z i).val} := by
  classical
  rw [stalk_prod, ← Ideal.prod_span_singleton, ← Fintype.prod_subtype_mul_prod_subtype
    (fun i => x ∈ (D i).support) (fun i => (D i).stalk x)]
  have hp : (∏ i : {i // x ∉ (D i).support}, (D i).stalk x) = 1 :=
    Finset.prod_eq_one fun i _ => Eq.trans (not_ne_iff.mp
      (fun g => i.property ((mem_support_iff_stalk_ne_top _).mpr g)))
      Ideal.one_eq_top.symm
  rw [hp,mul_one]
  exact (Fintype.prod_equiv e _ _ (fun i => (h i).symm)).symm

lemma mem_from (I : X.IdealSheafData) (x : X) (P : Sp (X.Os x)) :
    X.fromSpecStalk x P ∈ I.support ↔ I.stalk x ≤ P.asIdeal := by
  rw [← eval_ptOs, ← Sp.mem_support_ideal, ideal_eval, support_comap]
  rfl

lemma stalk_cl (x : X) (P : Sp (X.Os x)) :
    (cl (X.fromSpecStalk x P)).stalk x = P.asIdeal := by
  refine le_antisymm ((mem_from _ _ _).mp ((mem_cl _ _).mpr le_rfl)) ?_
  rw [← vanishingIdeal_support_of_reduced (cl _), vanishingIdeal_support, stalk_radical,
      Ideal.radical_eq_sInf]
  refine le_sInf (fun Q h => ?_)
  have le := (mem_cl _ _).mp ((mem_from _ x ⟨Q,h.2⟩).mpr h.1)
  exact (specOrderIsoPrimeSpectrum _).le_iff_le.mpr
    ((X.fromSpecStalk x).le_iff_of_isPreimmersion.mp le)

-- Components through a given point correspond exactly to the
-- parameters there. In the local ring parameters give incomparable
-- primes by regularity and independence; support calculated on
-- Spec of the stalk. This also identifies the ideals of components,
-- yielding the labelled formulation via snc_iff_jets.
lemma branches (I : X.IdealSheafData) (x : X)
    [IsRegularLocalRing (X.Os x)] {n : ℕ} {z : Fin n → maximalIdeal (X.Os x)}
    (h : LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)))
    (he : I.stalk x = Ideal.span {∏ i, (z i).val}) :
    ∃ e : Fin n ≃ active x (pieces I), ∀ i,
      (pieces I (e i)).stalk x = Ideal.span {(z i).val} := by
  have hp (i) : (Ideal.span {(z i).val}).IsPrime := by
    have := IsRegularLocalRing.quotient_singleton (z i).property
      (fun ht => h.ne_zero i ((Ideal.toCotangent_eq_zero _ (z i)).mpr ht))
    exact (Ideal.Quotient.isDomain_iff_prime _).mp (IsRegularLocalRing.isDomain _)
  let P (i) : Sp (X.Os x) := ⟨_,hp i⟩
  let b i := X.fromSpecStalk x (P i)
  have inj (i j) (le : b i ≤ b j) : i = j := by
    have le : Ideal.span {(z j).val} ≤ Ideal.span {(z i).val} :=
      (specOrderIsoPrimeSpectrum _).le_iff_le.mpr
        ((X.fromSpecStalk x).le_iff_of_isPreimmersion.mp le)
    by_contra ne
    have g := Ideal.cotangentImage_span {z i}
    rw [Set.image_singleton, Set.image_singleton] at g
    have sg : {jet _ (z i)} ⊆ (fun i => jet _ (z i)) '' {j}ᶜ :=
      Set.singleton_subset_iff.mpr ⟨i,ne,rfl⟩
    exact h.notMem_span j (Submodule.span_mono sg
      (g.le (Ideal.mem_cotangentImage.mpr ⟨z j,le (Ideal.subset_span rfl),rfl⟩)))
  have xb (i) : x ≤ b i := X.range_fromSpecStalk.le (Set.mem_range_self (P i))
  have covers (y) (le : x ≤ y) : y ∈ I.support ↔ ∃ i, y ≤ b i := by
    obtain ⟨Q, rfl⟩ := X.range_fromSpecStalk.ge le
    change PrimeSpectrum (X.Os x) at Q
    erw [mem_from, he, Ideal.span_singleton_le_iff_mem, Ideal.IsPrime.prod_mem_iff]
    refine exists_congr (fun i => ?_)
    rw [and_iff_right (Finset.mem_univ i), ← Ideal.span_singleton_le_iff_mem]
    change specOrderIsoPrimeSpectrum _ Q ≤ specOrderIsoPrimeSpectrum _ (P i) ↔ _
    exact (specOrderIsoPrimeSpectrum _).le_iff_le.trans
      (X.fromSpecStalk x).le_iff_of_isPreimmersion.symm
  have peak (i) : Maximal (· ∈ I.support) (b i) := by
    refine ⟨(covers _ (xb i)).mpr ⟨i,le_rfl⟩,fun y hy le => ?_⟩
    obtain ⟨j,g⟩ := (covers _ ((xb i).trans le)).mp hy
    rwa [inj _ _ (le.trans g)]
  let B (i) : active x (pieces I) := ⟨⟨_,peak i⟩,(mem_cl _ _).mpr (xb i)⟩
  refine ⟨Equiv.ofBijective B ?_,fun i => stalk_cl _ (P i)⟩
  constructor
  · exact fun i j e => inj _ _
      (congrArg (fun y : active x (pieces I) => y.val.val) e).le
  · rintro ⟨⟨y,hy⟩,g⟩
    obtain ⟨i,hi⟩ := (covers y ((mem_cl y x).mp g)).mp hy.1
    exact ⟨i,Subtype.ext (Subtype.ext (Specializes.antisymm hi (hy.2 (peak i).1 hi)).eq)⟩

end

end OAI.NumberTheory.Transcendence.Geo.SmoothID
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_PerfectField
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# SNC over a perfect field, in customary local terms

For smooth finite type we give two equivalences:
* reduced closed subset locally cut out by products of parameters;
* Zariski locally, preimage of coordinate hyperplanes in an étale chart.

We use `SmoothID.local_iff_labels` for the passage from local parameters
to global labels.
-/

section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Geo.SmoothID

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {D : Set X} {f : X ⟶ S}

open Scheme.IdealSheafData

section

variable {ι : Type} [Fintype ι]

lemma IsLogChart.of_open (p : Y ⟶ X) [IsOpenImmersion p] {y : Y}
    {z : ι → X.Os (p y)}
    (h : IsLogChart (p ≫ f) (p ⁻¹' D) y (p.mapOs y ∘ z)) :
    IsLogChart f D (p y) z := by
  constructor
  · exact (Scheme.Hom.chart_iff_open p y z).mpr h.chart
  · apply ideal_map_injective p y
    rw [← stalk_comap, ← boundaryIdeal_comap, h.eqn,
      Ideal.map_span, Set.image_singleton, map_prod]
    rfl

lemma exists_logChart_of_open (p : Y ⟶ X) [IsOpenImmersion p] {y : Y}
    {w : ι → Y.Os y}
    (h : IsLogChart (p ≫ f) (p ⁻¹' D) y w) :
    ∃ z : ι → X.Os (p y), IsLogChart f D (p y) z := by
  choose z e using fun i => (p.bijective_mapOs y).surjective (w i)
  exact ⟨_, IsLogChart.of_open p ((show p.mapOs y ∘ z = w from funext e).symm ▸ h)⟩

open IsLocalRing

end

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_RegularParameters
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

lemma full_parameters {ι : Type}
    (b : Basis ι (ResidueField R) (CotangentSpace R))
    (z : ι → maximalIdeal R) (h : ∀ j, b j = jet R (z j))
    (n : ℕ) (i : Fin n → ι) (hi : Function.Injective i) :
    ParameterEquation (Ideal.span {∏ j, (z (i j)).val}) := by
  have := b.linearIndependent.finite
  have hl : LinearIndependent (ResidueField R) (fun j => jet R (z j)) := by
    rw [← funext h]
    exact b.linearIndependent
  refine ⟨ι, inferInstance, fun j => (z j).val, fun _ _ e =>
    hl.injective (congrArg (jet R) (Subtype.ext e)), ?_, ?_, n, i, hi, rfl⟩
  · refine ker_residue.symm.trans (IsRegularLocalRing.ker_eq_span (residue R)
      residue_surjective z (fun i => ker_residue.ge (z i).property) hl ?_)
    rw [ker_residue, Ideal.cotangentRank, maximalImage, finrank_top, finrank_eq_nat_card_basis b]
  · rw [IsRegularLocalRing.dim_eq, embeddingDim, finrank_eq_nat_card_basis b]

lemma parameterEquation_iff (I : Ideal R) :
    ParameterEquation I ↔
      ∃ (n : ℕ) (t : Fin n → maximalIdeal R),
        LinearIndependent (ResidueField R) (fun j => jet R (t j)) ∧
          I = Ideal.span {∏ j, (t j).val} := by
  constructor
  · rintro ⟨ι, _, z, _, hz, hd, n, i, hi, e⟩
    let t : ι → maximalIdeal R := fun j => ⟨z j, hz.ge (Ideal.subset_span ⟨j, rfl⟩)⟩
    let := Fintype.ofFinite ι
    have hl : LinearIndependent (ResidueField R) (fun j => jet R (t j)) := by
      apply linearIndependent_of_top_le_span_of_card_eq_finrank
      · rw [← Ideal.cotangentImage_span_range t]
        change ⊤ ≤ (Ideal.span (Set.range z)).cotangentImage
        rw [← hz, maximalImage]
      · rw [IsRegularLocalRing.dim_eq, embeddingDim, Nat.card_eq_fintype_card] at hd
        exact_mod_cast hd.symm
    exact ⟨n, t ∘ i, hl.comp i hi, e⟩
  · rintro ⟨n, t, h, rfl⟩
    let b := Basis.sumExtend h
    choose z e using fun j => (maximalIdeal R).toCotangent_surjective (b (.inr j))
    refine full_parameters b (Sum.elim t z) ?_ n Sum.inl Sum.inl_injective
    rintro (j|j)
    · unfold b
      rw [Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
      rfl
    · exact (e j).symm

end Ring

open Scheme.IdealSheafData

variable {X : Scheme.{0}}

lemma shrink_eq {I J : X.IdealSheafData} [IsLocallyNoetherian X] {x : X}
    (e : I.stalk x = J.stalk x) :
    ∃ U : X.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι := by
  obtain ⟨s, h, ho, hx⟩ := mem_nhds_iff.mp
    ((I.fg.fgAt x).eventually_eq (J.fg.fgAt x) e)
  let U : X.Opens := ⟨s, ho⟩
  refine ⟨U, hx, ext_stalk (fun y => ?_)⟩
  have : I.stalk (U.ι y) = J.stalk (U.ι y) := h y.property
  rw [stalk_comap, stalk_comap, this]

open AffineSpace

variable {k : Type} [Field k] [PerfectField k] {I : X.IdealSheafData} {D : Set X}

open OAI.NumberTheory.Transcendence.Geo.SmoothID

variable {π : X ⟶ Sp k}

lemma ParameterSNC.parameterNC (h : ParameterSNC I) : ParameterNC I := by
  intro x
  refine ⟨_, 𝟙 X, inferInstance, x, rfl, ?_⟩
  rw [comap_id]
  exact h x

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_CanonicalComparison
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparisons of canonical bundles (statements)
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

/-- Under smoothness, this says smooth of constant relative dimension. -/
def ConstRdim (f : X ⟶ S) : Prop := ∃ n, ∀ x, f.rdim x = n

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_LiftSquare
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.Prelog.IsFreeChart.desc_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeChart_gen _root_.OAI.NumberTheory.Transcendence.Prelog.freeHom_gen _root_.OAI.NumberTheory.Transcendence.Prelog.free_α_gen _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app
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


open TrivSqZeroExt

lemma IsCoord.maps_bijective {Q : PLRing.{w, w}} {f : P.Hom Q} {z : ι → Q.Term}
    (hz : IsCoord.{w} f z) (hq : IsCancelMul Q.M)
    (M : Type w) [AddCommGroup M] [Module Q.A M] :
    Function.Bijective
      (fun D : (Diff.rel f.log).Omega →ₗ[Q.A] M => fun i => D (f.dTerm (z i))) := by
  obtain ⟨T, S, g, a, hg, sq, e⟩ := tangent hq M
  let := Module.compHom (RingHom.ker g.ring) a.ring
  obtain ⟨e⟩ := e
  constructor
  · intro D D' hD
    let d (L : _ →ₗ[Q.A] M) : (Diff.rel f.log).Omega →ₛₗ[a.ring] RingHom.ker g.ring :=
      let l := e.toLinearMap.comp L
      ⟨⟨l, l.map_add⟩, l.map_smul'⟩
    obtain ⟨b, hb, hb', hb''⟩ := hg.perturb sq a (d D)
    obtain ⟨c, hc, hc', hc''⟩ := hg.perturb sq a (d D')
    have h : b = c := (hz hg).uniq (hb.trans hc.symm) (hb'.trans hc'.symm) (fun i => by
      rw [hb'', hc'']
      exact congrArg _ (congrArg e (congrFun hD i)))
    have he (x) : D (f.dTerm x) = D' (f.dTerm x) :=
      e.injective (hg.shift_injective (a.term x)
        (show hg.shift (a.term x) (d D (f.dTerm x)) = hg.shift _ (d D' (f.dTerm x)) by
          rw [← hb'', ← hc'', h]))
    exact Diff.omega_ext (fun x => he (.inl x)) (fun m => he (.inr m))
  · intro v
    obtain ⟨b, hb, hb', hb''⟩ := (hz hg).lift
      (show g.comp (a.comp f) = (g.comp a).comp f by rfl)
      (fun i => hg.shift (a.term (z i)) (e (v i))) (by simp)
    obtain ⟨d, hd⟩ := hg.difference sq hb hb'
    let l : (Diff.rel f.log).Omega →ₗ[Q.A] RingHom.ker g.ring := ⟨⟨d, d.map_add⟩, d.map_smul'⟩
    refine ⟨e.symm.toLinearMap.comp l, ?_⟩
    funext i
    exact e.symm_apply_eq.mpr
      (hg.shift_injective (a.term (z i)) ((hd _).symm.trans (hb'' i)))

namespace IsCoord

variable {Q : PLRing.{w, w}} {f : P.Hom Q} {ι : Type} {z : ι → Q.Term}
variable (hz : IsCoord.{w} f z) (hq : IsCancelMul Q.M)

lemma independent : IsCoord.{w} f z → IsCancelMul Q.M →
    Function.Bijective (Finsupp.linearCombination Q.A (f.dTerm ∘ z)) := by
  intro h k
  let a := Finsupp.linearCombination Q.A (f.dTerm ∘ z)
  obtain ⟨b, hb⟩ := (h.maps_bijective k (ι →₀ Q.A)).2 (fun i => Finsupp.single i 1)
  have b_apply (i) : b (f.dTerm (z i)) = Finsupp.single i 1 := congrFun hb i
  have h₁ : a.comp b = LinearMap.id := (h.maps_bijective k _).1 (by ext i; simp [b_apply, a])
  have h₂ : b.comp a = LinearMap.id := Finsupp.lhom_ext fun i x => by
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, LinearMap.comp_apply, a, Finsupp.linearCombination_single, one_smul,
      Function.comp_apply, b_apply, LinearMap.id_apply]
  exact ⟨Function.LeftInverse.injective (g := b) (LinearMap.congr_fun h₂),
    Function.RightInverse.surjective (g := b) (LinearMap.congr_fun h₁)⟩

/-- A chart yields a basis of log differentials. -/
def basis (hz : IsCoord.{w} f z) (hq : IsCancelMul Q.M) :
    Basis ι Q.A (Diff.rel f.log).Omega :=
  Basis.ofRepr (LinearEquiv.ofBijective _ (hz.independent hq)).symm

@[simp]
lemma basis_apply (i : ι) : hz.basis hq i = f.dTerm (z i) := by
  change Finsupp.linearCombination Q.A (f.dTerm ∘ z) (Finsupp.single i 1) = _
  simp

end IsCoord

end OAI.NumberTheory.Transcendence.PLRing.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Frob_LiftChart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.ordEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_D _root_.OAI.NumberTheory.Transcendence.Diff.relEquiv_symm_dx _root_.OAI.NumberTheory.Transcendence.Diff.toRel_D _root_.OAI.NumberTheory.Transcendence.Diff.triv_dlog _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recognizing log lift coordinates

* Strict base change with the target a localization of the tensor product.
* Strict maps with no coordinates (étale).
* Passing from ring coordinates to log coordinates when the base log structure
  is trivial and a free chart is given on the target.
-/

section
noncomputable section

universe w

namespace OAI.NumberTheory.Transcendence

open PLRing

/-- Tuple of log elements and ring elements. -/
def PLRing.logTerms (P : PLRing) {ι κ : Type*} (x : ι → P.M) (y : κ → P.A) :
    ι ⊕ κ → P.Term :=
  Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ y)

namespace PLRing.Hom

variable {P Q P' Q' : PLRing} {f : P.Hom Q}
variable {ι κ : Type*} {z : ι → Q.Term}

lemma term_eq_inl {g : P.Hom Q} {t : P.Term} {a : Q.A}
    (e : g.term t = .inl a) : ∃ u, t = .inl u ∧ g.ring u = a := by
  cases t <;> simp at e
  exact ⟨_, rfl, e⟩

lemma term_eq_inr {g : P.Hom Q} {t : P.Term} {m : Q.M}
    (e : g.term t = .inr m) : ∃ u, t = .inr u ∧ g.map u = m := by
  cases t <;> simp at e
  exact ⟨_, rfl, e⟩

lemma trivial_ext (hp : ∀ m, IsUnit (P.α m)) (hq : Q.log.IsLog)
    {f g : P.Hom Q} (e : f.ring = g.ring) : f = g := by
  refine ext e (MonoidHom.ext fun m => hq.inj ?_ ?_)
  · rw [f.log.comm]
    exact (hp m).map _
  · rw [f.log.comm, g.log.comm, e]

lemma free_ext {x : ι → P.M} (hx : P.log.IsFreeChart x) (hq : Q.log.IsLog)
    {f g : P.Hom Q} (e : f.ring = g.ring) (h : ∀ i, f.map (x i) = g.map (x i)) :
    f = g :=
  ext e (congrArg Prelog.Hom.map (hx.ext hq (φ := f.log.ofEq e) (ψ := g.log) h))
/-- Convert an ordinary chart to a log chart over trivial base,
declaring a subset of the coordinates logarithmic. -/
lemma IsCoord.of_free {x : ι → Q.M} {y : κ → Q.A}
    (hp : ∀ m, IsUnit (P.α m))
    (hx : Q.log.IsFreeChart x)
    (h : RingHom.NilCoord.{w} f.ring (Sum.elim (Q.α ∘ x) y)) :
    IsCoord.{w} f (Q.logTerms x y) := by
  intro T S g hg
  constructor
  · intro a b he t ht
    choose u hu hu' using fun i => term_eq_inr (ht (.inl i))
    choose v hv hv' using fun k => term_eq_inl (ht (.inr k))
    obtain ⟨r, hr, rf, ry⟩ := h.lift hg.surj hg.nil (congrArg ring he)
      (Sum.elim (T.α ∘ u) v) (by
        rintro (i|k)
        · show g.ring (T.α (u i)) = b.ring (Q.α (x i))
          rw [← g.comm, hu', b.comm]
        · exact hv' k)
    let c : Q.Hom T := ⟨r, hx.desc hg.tlog u fun i => (ry (.inl i)).symm⟩
    have cx (i) : c.map (x i) = u i := hx.desc_gen ..
    refine ⟨c, free_ext hx hg.slog hr ?_, trivial_ext hp hg.tlog rf, ?_⟩
    · intro i
      change g.map (c.map (x i)) = _
      rw [cx, hu']
    · rintro (i|k)
      · rw [hu]
        exact congrArg Sum.inr (cx i)
      · rw [hv]
        exact congrArg Sum.inl (ry (.inr k))
  · intro a b he h' hy
    have hm (i) : a.map (x i) = b.map (x i) := Sum.inr.inj (hy (.inl i))
    refine free_ext hx hg.tlog
      (h.ext hg.surj hg.nil (congrArg ring he) (congrArg ring h') ?_) hm
    rintro (i|k)
    · show a.ring (Q.α (x i)) = b.ring (Q.α (x i))
      rw [← a.comm, hm, b.comm]
    · exact Sum.inl.inj (hy (.inr k))

end PLRing.Hom
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Divisors
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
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

/-- Generators of monomial ideals on some neighborhood. -/
def divisorsSub (x : X) : Submonoid (X.Os x) where
  carrier := {a | ∃ I ∈ monomials D, ∃ s, X.RegAt x s ∧ s x = a ∧
    ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {s y}}
  one_mem' := ⟨1, one_mem _, 1, X.regAt_one _, rfl, .of_forall fun _ => by simp⟩
  mul_mem' := by
    rintro _ _ ⟨I, hI, s, hs, rfl, he⟩ ⟨J, hJ, t, ht, rfl, he'⟩
    refine ⟨I * J, mul_mem hI hJ, s * t, hs.mul ht, rfl, ?_⟩
    filter_upwards [he, he'] with _ e e'
    rw [stalk_mul, e, e', Ideal.span_singleton_mul_span_singleton]
    rfl

lemma divisorsSub_open : PrelogSh.IsOpenSub (A := X.𝒪) (divisorsSub D) := by
  refine PrelogSh.isOpenSub_of_eventually fun x s hs h => ?_
  obtain ⟨I, hI, t, ht, e, h⟩ := h
  filter_upwards [ht.eventually, ht.eventuallyEq (X.regAt_𝒪.mp hs) e, h.eventually_nhds]
    with y hy e h
  exact ⟨I, hI, t, hy, e, h⟩

lemma mem_divisorsSub_of_fg {I : X.IdealSheafData} (hI : I ∈ monomials D)
    (h : I.FG) {a : X.Os x} (e : I.stalk x = Ideal.span {a}) :
    a ∈ divisorsSub D x := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact ⟨I, hI, s, hs, rfl, (h.fgAt x).eventually_eq (fgAt_span_singleton hs) e⟩

lemma mem_divisorsSub_of_isUnit {a : X.Os x} (ha : IsUnit a) : a ∈ divisorsSub D x :=
  mem_divisorsSub_of_fg D (one_mem _) fg_top (by simp [Ideal.span_singleton_eq_top.mpr ha])

end OAI.NumberTheory.Transcendence.LogSch
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_StrictBasis
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bases of relative differentials from coordinates -/

section
noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Diff Module

namespace RingHom.FormalChart

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
variable {f : A →+* B} {ι : Type*} {z : ι → B}

/-- Basis for strict relative differentials. -/
def relBasis (h : f.FormalChart z) {φ : P.Hom Q f} (s : φ.IsStrict) :
    Basis ι B (rel φ).Omega :=
  letI := f.toAlgebra
  ((show (algebraMap A B).FormalChart z from h).basis).map (relEquiv (A := A) s)

lemma relBasis_apply (h : f.FormalChart z) {φ : P.Hom Q f} (s : φ.IsStrict) (i) :
    h.relBasis s i = (rel φ).dx (z i) := by
  let := f.toAlgebra
  unfold relBasis
  rw [Basis.map_apply, basis_apply, relEquiv_D]

end RingHom.FormalChart
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_QC_Scalar
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow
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

namespace ModSh

/-- Underlying abelian sheaf (use this variant for better scalar synthesis). -/
@[implicit_reducible] def ab (M : ModSh R) : AbSh S := M.toAbSh

end ModSh

/-! ### Module structure on a given abelian sheaf -/

end OAI.NumberTheory.Transcendence

/-! ### Scalars on schemes -/

open OAI.NumberTheory.Transcendence CategoryTheory
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Birational_Resolution
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Log resolutions
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- A projective birational resolution with simple normal crossings
(reduced) inverse image of the boundary. Here X is intended proper integral
and D a proper closed subset. `SNC` includes smoothness. -/
structure Resolves (π : X ⟶ Sp k) (D : Set X) (f : Y ⟶ X) : Prop where
  integral : IsIntegral Y
  projective : IsProjective (f ≫ π)
  birat : Birat f
  snc : SNC (f ≫ π) (f ⁻¹' D)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_GeneralType
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resolution and general type -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

variable {X Y : Scheme.{0}}

attribute [local instance] IsProjective.isProper

lemma projective_iff (f : Y ⟶ X) :
    OAI.NumberTheory.Vojta.Projective f ↔ IsProjective f := by
  unfold OAI.NumberTheory.Vojta.Projective
  have hr : IsProjective f ↔ ∃ (ι : Type) (_ : Finite ι) (g : Y ⟶ PSpace ι),
      IsClosedImmersion (Limits.prod.lift f g) :=
    ⟨fun h => h.embedding, fun h => ⟨h⟩⟩
  rw [hr]
  exact exists_congr fun ι => by rw [PSpace.eq_proj]

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ProjectiveSetup
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective input data

On a projective variety the identity serves as the modification. Transporting
a height presentation along a bundle isomorphism preserves the generating sections.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ sp K}

theorem isProper_of_projective (h : OAI.NumberTheory.Vojta.Projective π) : IsProper π :=
  have := (Comparison.projective_iff _).mp h
  IsProjective.isProper π

theorem Problem.properY (P : Problem) : IsProper (P.f ≫ P.π) :=
  isProper_of_projective P.projective

theorem Problem.proper_f (P : Problem) : IsProper P.f :=
  have := P.properY
  have := P.proper
  IsProper.of_comp P.f P.π

attribute [local instance] FieldOfDefinition.num

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ProofSearchAlgorithms
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

attribute [local irreducible] Partrec Primrec

/-- Permission to use the mode. -/
def Allowed (P : Problem) (m : Mode) : Prop :=
  0 < topologicalKrullDim P.X ∨ m = (1, 1)

/-- Promise for the search query. -/
def Promise (q : Query) : Prop :=
  ∃ (P : Problem) (α : P.K) (u : Input) (m : Mode), P.Encoded α u ∧ Allowed P m ∧ q = issue u m

end Algorithm
end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Steps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

theorem falseEv (s : EEnv) (p : Prop) (h : ¬ p) :
    Solves (getE p) ((constNat 0).run s) := by
  rw [getE_false h]
  exact solveNum ..

/-! ### Expression builders -/

open Lean Meta


end OAI.NumberTheory.Transcendence.Effective.Tactic

/-! # Individual steps for eff manual proofs -/
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom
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
theorem can_ite :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y))) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) fun (α : Type u) [h : OAI.NumberTheory.Transcendence.Effective.ERep α] (p : Prop) [h_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) h fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) h fun (x : α) ↦ h) fun (x y : α) ↦ @ite α p h_1 x y) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (h_2 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p)) (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE α h x) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) h fun (x : α) ↦ h) fun (y : α) ↦ @ite α p h_1 x y) fun (token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h x)) (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE α h y) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@ite α p h_1 x y)) fun (token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm_1 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h y)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@ite α p h_1 x y)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.branch (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@ite α p h_1 x y)) (OAI.NumberTheory.Transcendence.Effective.solveCases (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here p (@OAI.NumberTheory.Transcendence.Effective.getE α h (@ite α p h_1 x y)) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) h_2))))) (fun (h_3 : p) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@ite α p h_1 x y)) (@Eq.mpr (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@ite α p h_1 x y))) (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE α h x)) (@id (@Eq Prop (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@ite α p h_1 x y))) (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE α h x))) (@congrArg α Prop (@ite α p h_1 x y) x (fun (_a : α) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE α h _a)) (@if_pos p h_1 h_3 α x y))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE α h x) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h x) algorithm))))) fun (h_3 : Not p) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h (@ite α p h_1 x y)) (@Eq.mpr (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h (@ite α p h_1 x y))) (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h y)) (@id (@Eq Prop (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h (@ite α p h_1 x y))) (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h y))) (@congrArg α Prop (@ite α p h_1 x y) y (fun (_a : α) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h _a)) (@if_neg p h_1 h_3 α x y))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h y) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h y) algorithm_1)))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem eff_falseProp : Eff False := by exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) (OAI.NumberTheory.Transcendence.Effective.Tactic.falseEv OAI.NumberTheory.Transcendence.Effective.envNil False (@of_eq_true (Not False) not_false_eq_true))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem eff_and : Eff And := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) OAI.NumberTheory.Transcendence.Effective.can_ite) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) OAI.NumberTheory.Transcendence.Effective.eff_falseProp)))) (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p)
    (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) OAI.NumberTheory.Transcendence.Effective.can_ite) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) OAI.NumberTheory.Transcendence.Effective.eff_falseProp)))) (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) And) fun (p : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) OAI.NumberTheory.Transcendence.Effective.can_ite) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) OAI.NumberTheory.Transcendence.Effective.eff_falseProp))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun
    (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) (And p)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p)) (q : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun
    (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) OAI.NumberTheory.Transcendence.Effective.can_ite) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) OAI.NumberTheory.Transcendence.Effective.eff_falseProp)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp q) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (And p q)) fun (token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm_1 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp q)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) OAI.NumberTheory.Transcendence.Effective.can_ite) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) OAI.NumberTheory.Transcendence.Effective.eff_falseProp)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp
    (And p q)) (@OAI.NumberTheory.Transcendence.Effective.Tactic.viaVal (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) OAI.NumberTheory.Transcendence.Effective.can_ite) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) OAI.NumberTheory.Transcendence.Effective.eff_falseProp)) Prop OAI.NumberTheory.Transcendence.Effective.repProp (And p q) (@ite Prop p (Classical.propDecidable p) q False) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) OAI.NumberTheory.Transcendence.Effective.can_ite)
    (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) OAI.NumberTheory.Transcendence.Effective.eff_falseProp)) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@ite Prop p (Classical.propDecidable p) q False)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α)
    (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) OAI.NumberTheory.Transcendence.Effective.can_ite) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) OAI.NumberTheory.Transcendence.Effective.eff_falseProp) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp (@ite Prop p (Classical.propDecidable p) q False)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun
    (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) OAI.NumberTheory.Transcendence.Effective.can_ite) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp q) (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (y : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (y : Prop) ↦ @ite Prop p (Classical.propDecidable p) q y) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun
    (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) OAI.NumberTheory.Transcendence.Effective.can_ite) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (x : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun Prop (fun (y : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Prop) ↦ @ite Prop p (Classical.propDecidable p) x y)
    (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.getE (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite α p inst_1 x y)) OAI.NumberTheory.Transcendence.Effective.can_ite (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) Prop OAI.NumberTheory.Transcendence.Effective.repProp p (Classical.propDecidable p)) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p)
    (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) algorithm)) q) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp q) algorithm_1) False) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp False) OAI.NumberTheory.Transcendence.Effective.eff_falseProp (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1)))) (@Decidable.casesOn p (fun (x : Decidable p) ↦ @Eq Prop (@ite Prop p (Classical.propDecidable p) q False) (And p q)) (Classical.propDecidable p) (fun (h : Not p) ↦ @Eq.mpr (@Eq Prop (@ite Prop p (Classical.propDecidable p) q False) (And p q)) (@Eq Prop False (And p q)) (@id (@Eq Prop (@Eq Prop (@ite Prop p (Classical.propDecidable p) q False) (And p q)) (@Eq Prop False (And p q))) (@congrFun' Prop Prop
    (@Eq Prop (@ite Prop p (Classical.propDecidable p) q False)) (@Eq Prop False) (@congrArg Prop (Prop → Prop) (@ite Prop p (Classical.propDecidable p) q False) False (@Eq Prop) (@if_neg p (Classical.propDecidable p) h Prop q False)) (And p q))) (@of_eq_true (@Eq Prop False (And p q)) (@Eq.trans Prop (@Eq Prop False (And p q)) (@Eq Prop False False) True (@congrArg Prop Prop (And p q) False (@Eq Prop False) (@Eq.trans Prop (And p q) (And False q) False (@congrFun' Prop Prop (And p) (And False) (@congrArg Prop (Prop → Prop) p False And (@eq_false p h)) q) (false_and q))) (@eq_self Prop False)))) fun (h : p) ↦ @Eq.mpr (@Eq Prop (@ite Prop p (Classical.propDecidable p) q False) (And p q)) (@Eq Prop q (And p q)) (@id (@Eq Prop (@Eq Prop (@ite Prop p (Classical.propDecidable p) q False) (And p q)) (@Eq Prop q (And p q))) (@congrFun' Prop Prop (@Eq Prop (@ite Prop p (Classical.propDecidable p) q False)) (@Eq Prop q) (@congrArg Prop (Prop → Prop) (@ite Prop p (Classical.propDecidable p) q False) q (@Eq Prop) (@if_pos p (Classical.propDecidable p) h Prop q False)) (And p q))) (@of_eq_true (@Eq Prop q (And p q)) (@Eq.trans Prop (@Eq Prop q (And p q)) (@Eq Prop q q) True (@congrArg Prop Prop (And p q) q (@Eq Prop q) (@Eq.trans Prop (And p q) (And True q) q (@congrFun' Prop Prop (And p) (And True) (@congrArg Prop (Prop → Prop) p True And (@eq_true p h)) q) (true_and q))) (@eq_self Prop q)))))))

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
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom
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

@[reducible] noncomputable def ec78738_22561_1_117 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_113 n j

@[reducible] noncomputable def ec78738_22561_1_118 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_114 n x

@[reducible] noncomputable def ec78738_22561_1_119 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (Fin.last n) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_111 n j

@[reducible] noncomputable def ec78738_22561_1_128 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_94 n x

@[reducible] noncomputable def ec78738_22561_1_133 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_22561_1_104 token token_1

@[reducible] noncomputable def ec78738_22561_1_134 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_96 n x

@[reducible] noncomputable def ec78738_22561_1_135 :
    (n : Nat) → (Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x x_1 → Type u :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_105.{u} n P x

@[reducible] noncomputable def ec78738_22561_1_137 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec78738_22561_1_133 token token_1)

@[reducible] noncomputable def ec78738_22561_1_138 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (z : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x z → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P z) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_106.{u} n P inst x

@[reducible] noncomputable def ec78738_22561_1_139 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P x → {a : Fin (ec78738_22561_1_52 n)} → (t : @Eq.{1} (Fin (ec78738_22561_1_52 n)) x a) → ec78738_22561_1_74.{u} n P x a t :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : P x) ↦ @ec78738_22561_1_107.{u} n P x x_1

@[reducible] noncomputable def ec78738_22561_1_140 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : P x) ↦ ec78738_22561_1_109.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_141 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ((j : Fin n) → P (ec78738_22561_1_96 n x j)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : (j : Fin n) → P (ec78738_22561_1_96 n x j)) ↦ ec78738_22561_1_108.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_143 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_134 n x

@[reducible] noncomputable def ec78738_22561_1_144 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (j : Fin (ec78738_22561_1_52 n)) → (c : Prop) → [h : Decidable c] → (c → P j) → (Not c → P j) → P j :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (j : Fin (ec78738_22561_1_52 n)) ↦ @dite.{u + 1} (P j)

@[reducible] noncomputable def ec78738_22561_1_145 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (Fin.last n) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ @Fin.castPred n j

@[reducible] noncomputable def ec78738_22561_1_146 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ @Fin.pred n j

@[reducible] noncomputable def ec78738_22561_1_149 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_146 n j

@[reducible] noncomputable def ec78738_22561_1_150 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_143 n x

@[reducible] noncomputable def ec78738_22561_1_151 :
    (n : Nat) → (j : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) j (Fin.last n) → Fin n :=
  fun (n : Nat) (j : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_145 n j

@[reducible] noncomputable def ec78738_22561_1_158 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_69 n x

@[reducible] noncomputable def ec78738_22561_1_159 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_52 n)) → (c : Prop) → [h : Decidable c] → (c → P x) → (Not c → P x) → P x :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_52 n)) ↦ @dite.{u + 1} (P x)

@[reducible] noncomputable def ec78738_22561_1_160 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_70 n x

@[reducible] noncomputable def ec78738_22561_1_161 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_128 n x

@[reducible] noncomputable def ec78738_22561_1_163 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_66 n x

@[reducible] noncomputable def ec78738_22561_1_164 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_134 n x

@[reducible] noncomputable def ec78738_22561_1_165 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) x (Fin.last n) → Fin n :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ @Fin.castPred n x

@[reducible] noncomputable def ec78738_22561_1_166 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) x (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ @Fin.pred n x

@[reducible] noncomputable def ec78738_22561_1_168 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_22561_1_137 token token_1 token_2

@[reducible] noncomputable def ec78738_22561_1_169 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → Decidable (@Eq.{1} (Fin (ec78738_22561_1_52 n)) x_1 x) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_60 n x_1 x

@[reducible] noncomputable def ec78738_22561_1_170 :
    (n : Nat) → (Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x x_1 → Type u :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_135.{u} n P x

@[reducible] noncomputable def ec78738_22561_1_171 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → Decidable (@LT.lt.{0} (Fin (ec78738_22561_1_52 n)) (@instLTFin (ec78738_22561_1_52 n)) x_1 x) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_62 n x_1 x

@[reducible] noncomputable def ec78738_22561_1_177 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_1 (ec78738_22561_1_163 n x_1 x)

@[reducible] noncomputable def ec78738_22561_1_178 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_52 n)) → P x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_52 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u + 1} (P x) (inst x)

@[reducible] noncomputable def ec78738_22561_1_179 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ @Ne.{1} (Fin (ec78738_22561_1_52 n)) x

@[reducible] noncomputable def ec78738_22561_1_180 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (ec78738_22561_1_160 n x_1 x) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ OAI.NumberTheory.Transcendence.Effective.repProof (ec78738_22561_1_160 n x_1 x)

@[reducible] noncomputable def ec78738_22561_1_182 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec78738_22561_1_168 token token_1 token_2)

@[reducible] noncomputable def ec78738_22561_1_183 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_1 (ec78738_22561_1_160 n x_1 x)

@[reducible] noncomputable def ec78738_22561_1_184 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (ec78738_22561_1_163 n x_1 x) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ OAI.NumberTheory.Transcendence.Effective.repProof (ec78738_22561_1_163 n x_1 x)

@[reducible] noncomputable def ec78738_22561_1_185 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (z : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x z → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P z) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_138.{u} n P inst x

@[reducible] noncomputable def ec78738_22561_1_186 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ((j : Fin n) → P (ec78738_22561_1_96 n x j)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : (j : Fin n) → P (ec78738_22561_1_96 n x j)) ↦ ec78738_22561_1_141.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_187 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P x → (x_2 : Fin (ec78738_22561_1_52 n)) → (t : @Eq.{1} (Fin (ec78738_22561_1_52 n)) x x_2) → ec78738_22561_1_74.{u} n P x x_2 t :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : P x) (x_2 : Fin (ec78738_22561_1_52 n)) ↦ @ec78738_22561_1_139.{u} n P x x_1 x_2

@[reducible] noncomputable def ec78738_22561_1_188 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (Not (ec78738_22561_1_163 n x_1 x)) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ OAI.NumberTheory.Transcendence.Effective.repProof (Not (ec78738_22561_1_163 n x_1 x))

@[reducible] noncomputable def ec78738_22561_1_189 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (Not (ec78738_22561_1_160 n x_1 x)) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ OAI.NumberTheory.Transcendence.Effective.repProof (Not (ec78738_22561_1_160 n x_1 x))

@[reducible] noncomputable def ec78738_22561_1_190 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : P x) ↦ ec78738_22561_1_140.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_191 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (ec78738_22561_1_179 n x (Fin.last n)) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ OAI.NumberTheory.Transcendence.Effective.repProof (ec78738_22561_1_179 n x (Fin.last n))

@[reducible] noncomputable def ec78738_22561_1_192 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_160 n x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{0} (ec78738_22561_1_160 n x_1 x) (ec78738_22561_1_180 n x x_1)

@[reducible] noncomputable def ec78738_22561_1_193 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_163 n x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{0} (ec78738_22561_1_163 n x_1 x) (ec78738_22561_1_184 n x x_1)

@[reducible] noncomputable def ec78738_22561_1_194 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → (ec78738_22561_1_160 n x_1 x → P x_1) → (Not (ec78738_22561_1_160 n x_1 x) → P x_1) → P x_1 :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @ec78738_22561_1_159.{u} n P x_1 (ec78738_22561_1_160 n x_1 x) (ec78738_22561_1_171 n x x_1)

@[reducible] noncomputable def ec78738_22561_1_195 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → (ec78738_22561_1_163 n x_1 x → P x_1) → (Not (ec78738_22561_1_163 n x_1 x) → P x_1) → P x_1 :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @ec78738_22561_1_159.{u} n P x_1 (ec78738_22561_1_163 n x_1 x) (ec78738_22561_1_169 n x x_1)

@[reducible] noncomputable def ec78738_22561_1_196 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → Not (ec78738_22561_1_160 n x_1 x) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{0} (Not (ec78738_22561_1_160 n x_1 x)) (ec78738_22561_1_189 n x x_1)

@[reducible] noncomputable def ec78738_22561_1_197 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → Not (ec78738_22561_1_163 n x_1 x) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{0} (Not (ec78738_22561_1_163 n x_1 x)) (ec78738_22561_1_188 n x x_1)

@[reducible] noncomputable def ec78738_22561_1_201 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (ec78738_22561_1_160 n x_1 x → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{0, u} (ec78738_22561_1_160 n x_1 x) (fun (a : ec78738_22561_1_160 n x_1 x) ↦ P x_1) (ec78738_22561_1_180 n x x_1) fun (x : ec78738_22561_1_160 n x_1 x) ↦ inst x_1

@[reducible] noncomputable def ec78738_22561_1_202 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (ec78738_22561_1_163 n x_1 x → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{0, u} (ec78738_22561_1_163 n x_1 x) (fun (a : ec78738_22561_1_163 n x_1 x) ↦ P x_1) (ec78738_22561_1_184 n x x_1) fun (x : ec78738_22561_1_163 n x_1 x) ↦ inst x_1

@[reducible] noncomputable def ec78738_22561_1_203 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (Not (ec78738_22561_1_163 n x_1 x) → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{0, u} (Not (ec78738_22561_1_163 n x_1 x)) (fun (a : Not (ec78738_22561_1_163 n x_1 x)) ↦ P x_1) (ec78738_22561_1_188 n x x_1) fun (x : Not (ec78738_22561_1_163 n x_1 x)) ↦ inst x_1

@[reducible] noncomputable def ec78738_22561_1_204 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (Not (ec78738_22561_1_160 n x_1 x) → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{0, u} (Not (ec78738_22561_1_160 n x_1 x)) (fun (a : Not (ec78738_22561_1_160 n x_1 x)) ↦ P x_1) (ec78738_22561_1_189 n x x_1) fun (x : Not (ec78738_22561_1_160 n x_1 x)) ↦ inst x_1

@[reducible] noncomputable def ec78738_22561_1_207 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} ((Not (ec78738_22561_1_160 n x_1 x) → P x_1) → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u + 1, u} (Not (ec78738_22561_1_160 n x_1 x) → P x_1) (fun (y : Not (ec78738_22561_1_160 n x_1 x) → P x_1) ↦ P x_1) (ec78738_22561_1_204.{u} n P inst x x_1) fun (x : Not (ec78738_22561_1_160 n x_1 x) → P x_1) ↦ inst x_1

@[reducible] noncomputable def ec78738_22561_1_208 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} ((Not (ec78738_22561_1_163 n x_1 x) → P x_1) → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u + 1, u} (Not (ec78738_22561_1_163 n x_1 x) → P x_1) (fun (y : Not (ec78738_22561_1_163 n x_1 x) → P x_1) ↦ P x_1) (ec78738_22561_1_203.{u} n P inst x x_1) fun (x : Not (ec78738_22561_1_163 n x_1 x) → P x_1) ↦ inst x_1

@[reducible] noncomputable def ec78738_22561_1_211 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_160 n x

@[reducible] noncomputable def ec78738_22561_1_212 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_158 n x

@[reducible] noncomputable def ec78738_22561_1_213 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_161 n x

@[reducible] noncomputable def ec78738_22561_1_214 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (ec78738_22561_1_179 n x (Fin.last n)) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_191 n x

@[reducible] noncomputable def ec78738_22561_1_215 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) x (Fin.last n) → Fin n :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_165 n x

@[reducible] noncomputable def ec78738_22561_1_216 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_164 n x

@[reducible] noncomputable def ec78738_22561_1_217 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_163 n x

@[reducible] noncomputable def ec78738_22561_1_219 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_179 n x

@[reducible] noncomputable def ec78738_22561_1_220 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) x (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_166 n x

@[reducible] noncomputable def ec78738_22561_1_223 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → Not (ec78738_22561_1_163 n x_1 x) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_197 n x x_1

@[reducible] noncomputable def ec78738_22561_1_224 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_177 n x x_1

@[reducible] noncomputable def ec78738_22561_1_225 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_160 n x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_192 n x x_1

@[reducible] noncomputable def ec78738_22561_1_226 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → Not (ec78738_22561_1_160 n x_1 x) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_196 n x x_1

@[reducible] noncomputable def ec78738_22561_1_228 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_163 n x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_193 n x x_1

@[reducible] noncomputable def ec78738_22561_1_232 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_183 n x x_1

@[reducible] noncomputable def ec78738_22561_1_233 :
    (n : Nat) → (Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x x_1 → Type u :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_170.{u} n P x

@[reducible] noncomputable def ec78738_22561_1_234 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_22561_1_182 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_22561_1_235 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → (ec78738_22561_1_160 n x_1 x → P x_1) → (Not (ec78738_22561_1_160 n x_1 x) → P x_1) → P x_1 :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_194.{u} n P x x_1

@[reducible] noncomputable def ec78738_22561_1_236 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (z : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x z → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P z) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_185.{u} n P inst x

@[reducible] noncomputable def ec78738_22561_1_237 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_52 n)) → P x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_178.{u} n P inst x

@[reducible] noncomputable def ec78738_22561_1_241 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ((j : Fin n) → P (ec78738_22561_1_96 n x j)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : (j : Fin n) → P (ec78738_22561_1_96 n x j)) ↦ ec78738_22561_1_186.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_243 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} ((Not (ec78738_22561_1_163 n x_1 x) → P x_1) → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_208.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_244 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (ec78738_22561_1_160 n x_1 x → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_201.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_246 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (ec78738_22561_1_163 n x_1 x → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_202.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_248 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec78738_22561_1_234 token token_1 token_2 token_3)

@[reducible] noncomputable def ec78738_22561_1_250 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} ((Not (ec78738_22561_1_160 n x_1 x) → P x_1) → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_207.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_251 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P x → (x_2 : Fin (ec78738_22561_1_52 n)) → (t : @Eq.{1} (Fin (ec78738_22561_1_52 n)) x x_2) → ec78738_22561_1_74.{u} n P x x_2 t :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : P x) (x_2 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_187.{u} n P x x_1 x_2

@[reducible] noncomputable def ec78738_22561_1_253 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : P x) ↦ ec78738_22561_1_190.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_258 :
    (n : Nat) → (Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x x_1 → Type u :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_233.{u} n P x

@[reducible] noncomputable def ec78738_22561_1_259 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_22561_1_248 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_22561_1_261 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_217 n x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) (x_2 : ec78738_22561_1_217 n x_1 x) ↦ ec78738_22561_1_228 n x x_1 x_2

@[reducible] noncomputable def ec78738_22561_1_262 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (z : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x z → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P z) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_236.{u} n P inst x

@[reducible] noncomputable def ec78738_22561_1_263 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : P x) ↦ ec78738_22561_1_253.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_266 :
    (n : Nat) → (Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x x_1 → Type u :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_258.{u} n P x

@[reducible] noncomputable def ec78738_22561_1_268 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (z : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_66 n x z → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P z) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_262.{u} n P inst x

@[reducible] noncomputable def ec78738_22561_1_269 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → P x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : P x) ↦ ec78738_22561_1_263.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_270 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_22561_1_259 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec78738_22561_1_271 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_216 n x

@[reducible] noncomputable def ec78738_22561_1_273 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (ec78738_22561_1_179 n x (Fin.last n)) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_214 n x

@[reducible] noncomputable def ec78738_22561_1_274 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_213 n x

@[reducible] noncomputable def ec78738_22561_1_275 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_211 n x

@[reducible] noncomputable def ec78738_22561_1_276 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) x (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_220 n x

@[reducible] noncomputable def ec78738_22561_1_277 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_219 n x

@[reducible] noncomputable def ec78738_22561_1_278 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) x (Fin.last n) → Fin n :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_215 n x

@[reducible] noncomputable def ec78738_22561_1_279 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_212 n x

@[reducible] noncomputable def ec78738_22561_1_281 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → Not (ec78738_22561_1_160 n x_1 x) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_226 n x x_1

@[reducible] noncomputable def ec78738_22561_1_283 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_160 n x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_225 n x x_1

@[reducible] noncomputable def ec78738_22561_1_284 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_232 n x x_1

@[reducible] noncomputable def ec78738_22561_1_285 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_22561_1_248 token token_1 token_2 token_3

@[reducible] noncomputable def ec78738_22561_1_286 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → Not (ec78738_22561_1_217 n x_1 x) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) (x_2 : Not (ec78738_22561_1_217 n x_1 x)) ↦ ec78738_22561_1_223 n x x_1 x_2

@[reducible] noncomputable def ec78738_22561_1_290 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → (ec78738_22561_1_160 n x_1 x → P x_1) → (Not (ec78738_22561_1_160 n x_1 x) → P x_1) → P x_1 :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_235.{u} n P x x_1

@[reducible] noncomputable def ec78738_22561_1_291 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_52 n)) → P x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_237.{u} n P inst x

@[reducible] noncomputable def ec78738_22561_1_293 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (ec78738_22561_1_160 n x_1 x → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_244.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_294 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ((j : Fin n) → P (ec78738_22561_1_96 n x j)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : (j : Fin n) → P (ec78738_22561_1_96 n x j)) ↦ ec78738_22561_1_241.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_296 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} ((Not (ec78738_22561_1_160 n x_1 x) → P x_1) → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_250.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_299 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_279 n x

@[reducible] noncomputable def ec78738_22561_1_300 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) x (Fin.last n) → Fin n :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_278 n x

@[reducible] noncomputable def ec78738_22561_1_301 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) x (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_276 n x

@[reducible] noncomputable def ec78738_22561_1_302 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_277 n x

@[reducible] noncomputable def ec78738_22561_1_303 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (ec78738_22561_1_179 n x (Fin.last n)) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_273 n x

@[reducible] noncomputable def ec78738_22561_1_304 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin n → Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_271 n x

@[reducible] noncomputable def ec78738_22561_1_306 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → Fin (ec78738_22561_1_52 n) → Prop :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_275 n x

@[reducible] noncomputable def ec78738_22561_1_307 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) ↦ ec78738_22561_1_274 n x

@[reducible] noncomputable def ec78738_22561_1_310 :
    (n : Nat) → Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_284 n x x_1

@[reducible] noncomputable def ec78738_22561_1_311 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_160 n x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_283 n x x_1

@[reducible] noncomputable def ec78738_22561_1_312 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → Not (ec78738_22561_1_160 n x_1 x) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_281 n x x_1

@[reducible] noncomputable def ec78738_22561_1_315 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_52 n)) → P x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_291.{u} n P inst x

@[reducible] noncomputable def ec78738_22561_1_316 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ((j : Fin n) → P (ec78738_22561_1_96 n x j)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : (j : Fin n) → P (ec78738_22561_1_96 n x j)) ↦ ec78738_22561_1_294.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_317 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} ((Not (ec78738_22561_1_160 n x_1 x) → P x_1) → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_296.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_318 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (ec78738_22561_1_160 n x_1 x → P x_1) :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_293.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_322 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_22561_1_285 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec78738_22561_1_325 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec78738_22561_1_322 token token_1 token_2 token_3 token_4)

@[reducible] noncomputable def ec78738_22561_1_328 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_299 n x

@[reducible] noncomputable def ec78738_22561_1_329 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) x (Fin.last n) → Fin n :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_300 n x

@[reducible] noncomputable def ec78738_22561_1_330 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (ec78738_22561_1_179 n x (Fin.last n)) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_303 n x

@[reducible] noncomputable def ec78738_22561_1_332 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → ec78738_22561_1_306 n x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) (x_2 : ec78738_22561_1_306 n x_1 x) ↦ ec78738_22561_1_311 n x x_1 x_2

@[reducible] noncomputable def ec78738_22561_1_334 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_22561_1_325 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec78738_22561_1_335 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ((j : Fin n) → P (ec78738_22561_1_96 n x j)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : (j : Fin n) → P (ec78738_22561_1_96 n x j)) ↦ ec78738_22561_1_316.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_344 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (ec78738_22561_1_179 n x (Fin.last n)) :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_330 n x

@[reducible] noncomputable def ec78738_22561_1_345 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_328 n x

@[reducible] noncomputable def ec78738_22561_1_351 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ((j : Fin n) → P (ec78738_22561_1_96 n x j)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : (j : Fin n) → P (ec78738_22561_1_96 n x j)) ↦ ec78738_22561_1_335.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_355 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_22561_1_334 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec78738_22561_1_358 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_299 n x

@[reducible] noncomputable def ec78738_22561_1_359 :
    (n : Nat) → (x : Fin (ec78738_22561_1_52 n)) → @Ne.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) x (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@instNeZeroNatHAdd_1 n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (nat_lit 0))) → Fin n :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_301 n x

@[reducible] noncomputable def ec78738_22561_1_361 :
    (n : Nat) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → (x_1 : Fin (ec78738_22561_1_52 n)) → Not (ec78738_22561_1_306 n x_1 x) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : Fin (ec78738_22561_1_52 n)) (x_2 : Not (ec78738_22561_1_306 n x_1 x)) ↦ ec78738_22561_1_312 n x x_1 x_2

@[reducible] noncomputable def ec78738_22561_1_362 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_22561_1_325 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec78738_22561_1_364 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ((j : Fin n) → P (ec78738_22561_1_96 n x j)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : (j : Fin n) → P (ec78738_22561_1_96 n x j)) ↦ ec78738_22561_1_316.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_375 :
    (n : Nat) → Fin (ec78738_22561_1_52 n) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (x : Fin (ec78738_22561_1_52 n)) ↦ ec78738_22561_1_358 n x

@[reducible] noncomputable def ec78738_22561_1_381 :
    (n : Nat) → (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) → ((i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) → (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → ((j : Fin n) → P (ec78738_22561_1_96 n x j)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) (P : Fin (ec78738_22561_1_7 n ec78738_22561_1_3) → Type u) (inst : (i : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u + 1} (P i)) (x : Fin (ec78738_22561_1_7 n ec78738_22561_1_3)) (x_1 : (j : Fin n) → P (ec78738_22561_1_96 n x j)) ↦ ec78738_22561_1_364.{u} n P inst x x_1

@[reducible] noncomputable def ec78738_22561_1_382 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec78738_22561_1_362 token token_1 token_2 token_3 token_4 token_5

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_ListOps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computation on lists

Effectiveness of a range of standard list operations, including membership-
bounded quantifiers. Also some list-choice lemmas.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Accessors -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_list_length :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α))) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.first OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.first OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (List α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (a : List α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length α)) fun (α : Type u) [h : OAI.NumberTheory.Transcendence.Effective.ERep α] (l : List α) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.first OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@List.length α l)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (h_1 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.first OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@List.length α l)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.first OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@List.length α l)) (OAI.NumberTheory.Transcendence.Effective.Tactic.firstEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) (@OAI.NumberTheory.Transcendence.Effective.getE (Fin (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l))) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Fin (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) (fun (a : Fin (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repFin (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) fun (x : Fin (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) ↦ h) (@Sigma.snd Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) h_1)))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_list_get :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((as : List α) → Fin (@List.length α as) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (as : List α) ↦ Fin (@List.length α as) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (Fin (@List.length α x)) (fun (a : Fin (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repFin (@List.length α x)) fun (x : Fin (@List.length α x)) ↦ inst) (@List.get α))) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((as : List α) → Fin (@List.length α as) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (as : List α) ↦ Fin (@List.length α as) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (Fin (@List.length α x)) (fun (a : Fin (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repFin (@List.length α x)) fun (x : Fin (@List.length α x)) ↦ inst) (@List.get α)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((as : List α) → Fin (@List.length α as) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (as : List α) ↦ Fin (@List.length α as) → α) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (Fin (@List.length α x)) (fun (a : Fin (@List.length α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repFin (@List.length α x)) fun (x : Fin (@List.length α x)) ↦ inst) (@List.get α)) fun (α : Type u) [h : OAI.NumberTheory.Transcendence.Effective.ERep α] (l : List α) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) (@OAI.NumberTheory.Transcendence.Effective.getE (Fin (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Fin (@List.length α l)) (fun (a : Fin (@List.length α l)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repFin (@List.length α l)) fun (x : Fin (@List.length α l)) ↦ h) (@List.get α l)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (h_1 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (Fin (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Fin (@List.length α l)) (fun (a : Fin (@List.length α l)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repFin (@List.length α l)) fun (x : Fin (@List.length α l)) ↦ h) (@List.get α l)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (Fin (@List.length α l) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Fin (@List.length α l)) (fun (a : Fin (@List.length α l)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repFin (@List.length α l)) fun (x : Fin (@List.length α l)) ↦ h) (@List.get α l)) (OAI.NumberTheory.Transcendence.Effective.Tactic.secondEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) (@OAI.NumberTheory.Transcendence.Effective.getE (Fin (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l))) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Fin (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) (fun (a : Fin (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repFin (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) fun (x : Fin (@Sigma.fst Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) ↦ h) (@Sigma.snd Nat (fun (x : Nat) ↦ Fin x → α) (@Sigma.mk Nat (fun (n : Nat) ↦ Fin n → α) (@List.length α l) (@List.get α l)))) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (List α) (@OAI.NumberTheory.Transcendence.Effective.repList α h) l) h_1)))))

/-! ### Constructors -/

/-! ### Equality, membership, bounded quantification -/


/-! ### Countable choice

We can bring `SOME` through input quantifiers for natural numbers (or
any indexing equivalent to natural number inputs, e.g. Fin). In general
one can't assume such a law: the witness could depend on runtime details
of the argument supplied. For natural numbers we reduce to a canonical
runtime argument, then fix witnesses.
-/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Indexable: representation equivalent to a natural number index function
(not necessarily injective). -/
@[expose] noncomputable def indexable (α : Sort u) [ERep α] : ETask :=
  (@OAI.NumberTheory.Transcendence.Effective.eSome (α → Nat) fun (i : α → Nat) ↦ OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE (α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ Nat) _ fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) i) (@OAI.NumberTheory.Transcendence.Effective.eAll α fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (i x)) (@OAI.NumberTheory.Transcendence.Effective.getE α _ x)))

/-! ### Making choices on a list -/

/-! ### Some syntax -/

/-! ### Operations using equality -/

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Search
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semidecision and search

* `semi` asks to compute a semidecision (r.e. predicate).
* `enumerate`: task of effectively enumerating a type.
* `can_semi_exists`: existential quantification over an enumerated type.
* `can_search`: find a witness for such an existential.
* `can_or_cases`, `can_decide_semi`: branching or deciding by parallel semidecision.

Manual tactics here (`eff_search`, `eff_search_eq`, `eff_or`,
`eff_true_semi`, `eff_false_semi`, `eff_semi_via`) supplement
those in Tactic.lean and Basic.lean.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Semidecidable = existential over a decidable predicate -/

open Nat.Partrec (Code)


/-! ### Logic -/

/-! ### Dovetailing for natural numbers -/


/-! ### Parallel cases -/

/-! ### Effective enumeration -/


/-! ### Composing enumerations -/

@[reducible] noncomputable def ec10460_18304_1_0 :
    Prod.{0, 0} Nat Nat → Nat :=
  @Prod.fst.{0, 0} Nat Nat

@[reducible] noncomputable def ec10460_18304_1_2 :
    (Nat → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eInput.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec10460_18304_1_3 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec10460_18304_1_4 :
    Prod.{0, 0} Nat Nat → Nat :=
  @Prod.snd.{0, 0} Nat Nat

@[reducible] noncomputable def ec10460_18304_1_6 :
    Nat → Nat → Prod.{0, 0} Nat Nat :=
  @Prod.mk.{0, 0} Nat Nat

@[reducible] noncomputable def ec10460_18304_1_7 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec10460_18304_1_8 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.decEqE.{0} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec10460_18304_1_9 :
    Prop → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Prop OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec10460_18304_1_11 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec10460_18304_1_12 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec10460_18304_1_13 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second ec10460_18304_1_11

@[reducible] noncomputable def ec10460_18304_1_15 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec10460_18304_1_11

@[reducible] noncomputable def ec10460_18304_1_18 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec10460_18304_1_19 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

end OAI.NumberTheory.Transcendence.Effective
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_AmpleRel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relative ampleness

If L is ample over Y and Y has ample M, then L ⊗ f* M^n
is ample for n sufficiently large.
-/

section

open CategoryTheory Limits AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X Y : Scheme.{0}} {L K : X.Line} {U V : X.Opens} {x : X}

theorem IsAmple.on (h : L.IsAmple) (hc : IsCompact (U : Set X)) :
    L.IsAmpleOn U :=
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hc
  h.pull_immersion U.ι

end OAI.NumberTheory.Transcendence.LineBundle
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_AmpleClopen
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ampleness on clopen covers
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Scheme.{0}} {L : X.Line}

/-- Extend a line bundle section from a clopen set by zero. -/
theorem RegOn.extend_clopen {U : X.Opens} {s : X.Raw} (hs : L.RegOn U s)
    (hc : IsClosed (U : Set X)) :
    ∃ t : X.Raw, L.Reg t ∧ (∀ x ∈ U, t x = s x) ∧ X.unitOpen t = U ⊓ X.unitOpen s := by
  classical
  let t : X.Raw := fun x => if x ∈ U then s x else 0
  have ht : L.Reg t := by
    intro x
    by_cases hx : x ∈ U
    · exact (hs hx).congr (mem_of_superset (U.isOpen.mem_nhds hx)
        (fun _ hy => (ite_eq_left hy).symm))
    · exact (L.regAt_zero x).congr (mem_of_superset (hc.isOpen_compl.mem_nhds hx)
        (fun _ hy => (ite_eq_right hy).symm))
  refine ⟨t, ht, fun _ hx => ite_eq_left hx, ?_⟩
  ext x
  change x ∈ X.unitOpen t ↔ x ∈ U ∧ x ∈ X.unitOpen s
  by_cases hx : x ∈ U
  · rw [and_iff_right hx, ht.mem_unitOpen, (hs hx).mem_unitOpen]
    simp [t,hx]
  · simp [hx, ht.mem_unitOpen, t]

theorem isAmple_of_clopen [CompactSpace X]
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsClosed (U : Set X) ∧ L.IsAmpleOn U) :
    L.IsAmple := by
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨U, hx, hc, ha⟩ := h x
  obtain ⟨n, hn, s, hs, hu, ha⟩ := (isAmpleOn_iff.mp ha).2 x hx
  obtain ⟨t, ht, e, ew⟩ := hs.extend_clopen hc
  exact ⟨n, hn, t, ht, by rwa [e x hx], by rwa [ew]⟩

theorem isAmple_iff_clopen {ι : Type*} [Finite ι] (U : ι → X.Opens)
    (hc : ∀ i, IsClosed (U i : Set X)) (cov : ∀ x : X, ∃ i, x ∈ U i) :
    L.IsAmple ↔ ∀ i, L.IsAmpleOn (U i) := by
  constructor
  · intro h i
    have := h.compactSpace
    exact h.on (hc i).isCompact
  · intro h
    have : CompactSpace X := by
      constructor
      rw [← Set.iUnion_eq_univ_iff.mpr (show ∀ x, ∃ i, x ∈ (U i : Set X) from cov)]
      exact isCompact_iUnion fun i => (isAmpleOn_iff.mp (h i)).1
    exact isAmple_of_clopen fun x => let ⟨i,hx⟩ := cov x; ⟨_, hx, hc i, h i⟩

theorem IsAmple.opensRange {Y : Scheme.{0}} (p : Y ⟶ X) [IsOpenImmersion p]
    (h : (p.lineMap L).IsAmple) : L.IsAmpleOn p.opensRange := by
  unfold IsAmpleOn
  rw [← Scheme.Hom.isoOpensRange_inv_comp, Scheme.Hom.comp_lineMap]
  exact h.pull_affine _

theorem isAmple_iff_clopen_cover {ι : Type*} [Finite ι] {Y : ι → Scheme.{0}}
    (p : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (p i)] [∀ i, IsClosedImmersion (p i)]
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (p i)) :
    L.IsAmple ↔ ∀ i, ((p i).lineMap L).IsAmple :=
  ⟨fun h _ => h.pull_affine _, fun h =>
    (isAmple_iff_clopen (fun i => (p i).opensRange)
      (fun i => (p i).isClosedMap.isClosed_range) cov).mpr fun i => (h i).opensRange _⟩

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Place
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

namespace Place

variable (P : Place k)

abbrev dim : ℕ := P.π.rdim P.x

variable {ι : Type}

lemma eft : P.scalar.EssFiniteType := by
  rw [scalar_eq]
  exact (RingHom.FiniteType.of_surjective _ (base_bijective _).2).essFiniteType.comp
    P.smooth.fpAt.essFiniteType

instance instIsNoetherianRingA : IsNoetherianRing P.A := by
  let := P.scalar.toAlgebra
  have : Algebra.EssFiniteType k P.A := P.eft
  exact Algebra.EssFiniteType.isNoetherianRing k _

variable {P} {z : ι → P.A} {κ : Type}

lemma Coord.diff (h : P.Coord z) (d : ι → P.A) :
    ∃ δ : P.Diff, ∀ i, δ (z i) = d i := by
  obtain ⟨δ, e⟩ := (coord_iff.mp h).surjective_evalPi (RingHom.id _) d
  exact ⟨δ, congrFun e⟩

lemma Chart.unique {R : Type} [CommRing R] {f : P.A →+* R}
    (h : P.Chart z) {D D' : P.scalar.Tangent f} (eq : ∀ i, D (z i) = D' (z i)) :
    D = D' :=
  ((chart_iff.mp h).bijective_evalPi f).1 (funext eq)

end Place

variable {P : Place k} {H C : Ideal P.A} {c : ℕ} {ι : Type}

/-! ## Exchange -/

variable [Finite ι]

lemma exchange_fin (w : ι → P.A) (h : gen w ≤ P.m)
    {n : ℕ} {z : Fin n → P.A} (hz : P.Coord z) (le : gen z ≤ gen w) :
    ∃ (κ : Type) (_ : Finite κ) (v : κ → P.A),
      n + Nat.card κ = Nat.card ι ∧ gen z ⊔ gen v = gen w := by
  induction n with
  | zero => exact ⟨ι, inferInstance, w, zero_add _, sup_eq_right.mpr le⟩
  | succ n ih =>
    let z' := z ∘ Fin.succ
    have hzz : gen z' ≤ gen z := gen_le.mpr fun i => mem_gen z _
    obtain ⟨κ, _, v, card, eq⟩ := ih (hz.restrict (Fin.succ_injective n)) (hzz.trans le)
    change gen z' ⊔ gen v = _ at eq
    obtain ⟨δ, hδ⟩ := hz.diff (fun i => if i = 0 then 1 else 0)
    have hd : Logs δ (gen z') := logs_gen fun i => by simp [z', hδ]
    have hu : δ (z 0) ∉ P.m := by
      rw [hδ, ite_eq_left rfl]
      exact fun hh => hh isUnit_one
    rw [← eq] at h le ⊢
    obtain ⟨i, hi⟩ := exchange_one v h (le (mem_gen _ _)) hd hu
    refine ⟨{j // j ≠ i}, inferInstance, fun j => v j, ?_, ?_⟩
    · rw [← card, ← card_ne_add_one i]; omega
    refine le_antisymm (sup_le le (le_trans (gen_le.mpr fun j => mem_gen v j.val) (le_sup_right (b := gen v))))
      (sup_le (hzz.trans le_sup_left) (hi.trans (sup_le_sup ?_ le_rfl)))
    exact sup_le hzz (van_le.mpr (mem_gen z _))

lemma Clean.extend_gen (h : Clean C c) (ne : C ≠ ⊤)
    {z : ι → P.A} (hz : P.Coord z) (le : gen z ≤ C) :
    ∃ (κ : Type) (_ : Finite κ) (v : κ → P.A),
      Nat.card ι + Nat.card κ = c ∧ gen z ⊔ gen v = C := by
  obtain ⟨w, _, rfl⟩ := h ne
  let e := (Finite.equivFin ι).symm
  simpa only [Nat.card_fin, gen_comp e.surjective] using
    exchange_fin w (le_m ne) (hz.restrict e.injective) (by rw [gen_comp e.surjective]; exact le)

lemma Clean.codim_le {d : ℕ} (h : Clean H d) (hc : Clean C c)
    (le : H ≤ C) (ne : C ≠ ⊤) : d ≤ c := by
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le ne)
  obtain ⟨κ, _, v, card, _⟩ := hc.extend_gen ne hz le
  rw [← card, Nat.card_fin]; exact Nat.le_add_right _ _

lemma Clean.eq_of_le (h : Clean H c) (hc : Clean C c)
    (le : H ≤ C) (ne : C ≠ ⊤) : H = C := by
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le ne)
  obtain ⟨κ, _, v, card, eq⟩ := hc.extend_gen ne hz le
  have : IsEmpty κ := by
    by_contra! dn
    have : 0 < Nat.card κ := Nat.card_pos
    rw [Nat.card_fin] at card
    omega
  rwa [gen_empty v, sup_bot_eq] at eq

lemma Clean.codim_unique {d : ℕ} (h : Clean H c) (h' : Clean H d)
    (ne : H ≠ ⊤) : c = d :=
  (h.codim_le h' le_rfl ne).antisymm (h'.codim_le h le_rfl ne)

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Difference
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

lemma FormalChart.sum_smul_partDir [Fintype ι] (h : f.FormalChart z) {x : A →+* k}
    (v : f.Tangent x) : ∑ i, v (z i) • f.partDir x z i = v := by
  classical
  exact h.unramCoord.ext_tangent fun i ↦ by simp [h.partDir_coord]

lemma FormalChart.tangent_eq_sum [Fintype ι] (h : f.FormalChart z) {x : A →+* k}
    (v : f.Tangent x) (a : A) :
    v a = ∑ i, v (z i) * x (f.partDeriv z i a) := by
  simpa only [Tangent.sum_apply, Tangent.smul_apply, partDir_apply] using
    DFunLike.congr_fun (h.sum_smul_partDir v).symm a

lemma FormalChart.partDeriv_map {S B : Type*} [CommRing S] [CommRing B] {g : S →+* B}
    (h : f.FormalChart z) (a : R →+* S) (b : A →+* B) (sq : b.comp f = g.comp a)
    (hg : g.FormalChart (b ∘ z)) (i : ι) (c : A) :
    g.partDeriv (b ∘ z) i (b c) = b (f.partDeriv z i c) := by
  classical
  have : Tangent.push a b sq (RingHom.id_comp b) (g.partDeriv (b ∘ z) i) =
      f.partDir b z i :=
    h.unramCoord.ext_tangent fun j ↦ (hg.partDeriv_coord i j).trans (h.partDir_coord b i j).symm
  exact DFunLike.congr_fun this c

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Filtration
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

/-! ## Euler's identity -/

/-! ## Products

Very roughly, a symbol killed in a product can be squared so as to
kill a derivative of the other factor, whose degree is lower.
Iterating, some power kills a nonzero scalar, so must vanish
(we check multiplication by scalars separately). This reduces to
excluding nilpotents, which we also do by induction.
-/

/-! ## Separation and primality -/

lemma fil_sep (ne : C ≠ ⊤) (ha : ∀ n, a ∈ fil H C n) : a ∈ H := by
  by_cases he : H = ⊤
  · rw [he]; trivial
  have : Nontrivial (P.A ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr he
  have : IsLocalRing (P.A ⧸ H) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk H) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hp : C.map (Ideal.Quotient.mk H) ≠ ⊤ :=
    proper_of_le ((Ideal.map_mono (le_m ne)).trans (IsLocalRing.map_maximalIdeal_le _))
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hp]
  refine Ideal.mem_iInf.mpr fun n => ?_
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk H) (ha n)
  rwa [fil, Ideal.map_sup, Ideal.map_quotient_self, Ideal.map_pow, bot_sup_eq] at this

lemma exists_sharp (ne : C ≠ ⊤) (ha : a ∉ H) : ∃ n, Sharp H C n a := by
  by_contra! hn
  apply ha
  apply fil_sep ne
  intro n
  induction n with
  | zero => rw [fil_zero]; trivial
  | succ n ih => by_contra hm; exact hn n ⟨ih, hm⟩

/-! ## Order of an ideal -/

lemma exists_grade (ne : C ≠ ⊤) (hn : ¬ I ≤ H) : ∃ n, Grade H C n I := by
  by_contra! bad
  have le (n) : I ≤ fil H C n := by
    induction n with
    | zero => rw [fil_zero]; exact le_top
    | succ n ih => by_contra hi; exact bad n ⟨ih, hi⟩
  exact hn fun a ha => fil_sep ne fun n => le n ha

lemma exists_grade_of_not_le (hi : ¬ I ≤ fil H C n) :
    ∃ m < n, Grade H C m I := by
  have ne : C ≠ ⊤ := fun e => hi (by rw [e, fil_top_right]; exact le_top)
  obtain ⟨m, g⟩ := exists_grade ne (show ¬ I ≤ H from fun h => hi (h.trans le_fil))
  exact ⟨m, not_le.mp (mt g.le_fil_iff.mpr hi), g⟩

/-! ## Order one -/

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Modulo
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

variable {E : Ideal R} {a t : R}

lemma factor_van (h : I ≤ H ⊔ van t) :
    Same H I (van t * (H ⊔ I).quotBy (van t)) := by
  refine Same.of_le ?_ (by rw [mul_comm]; exact Ideal.quotBy_mul_le)
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h hx)
  obtain ⟨c, rfl⟩ := mem_van_iff.mp hb
  refine Submodule.mem_sup.mpr
    ⟨_, ha, _, mem_van_mul.mpr ⟨c, mem_quotBy_van.mpr ?_, rfl⟩, rfl⟩
  exact ((H ⊔ I).add_mem_iff_right (Submodule.mem_sup_left ha)).mp (Submodule.mem_sup_right hx)

namespace Cuts

lemma factor (h : Cuts H E) (hi : I ≤ H ⊔ E) : Same H I (E * (H ⊔ I).quotBy E) := by
  obtain ⟨t, rfl⟩ := h.1; exact factor_van hi

end Cuts

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Move
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

namespace Move

variable {P Q : Place k} (s : Move P Q)
  {H I J K : Ideal P.A} {c d : ℕ}

lemma strict_passive (h : s.C = ⊤) : s.strict H = H.map s.φ := by
  rw [strict, s.E_passive h, Ideal.quotBy_top]

lemma map_le_strict : H.map s.φ ≤ s.strict H := Ideal.le_quotBy

lemma strict_mono (h : H ≤ I) : s.strict H ≤ s.strict I :=
  Ideal.quotBy_mono (Ideal.map_mono h) le_rfl

/-! ## Controlled transform -/

variable {n m : ℕ} {I' J' : Ideal Q.A}

lemma ctrl_passive (hs : s.C = ⊤) (hi : H ≤ I) :
    s.ctrl H n I = I.map s.φ := by
  rw [ctrl, s.strict_passive hs, sup_eq_right.mpr (Ideal.map_mono hi), s.E_passive hs,
    ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, Ideal.quotBy_top]

lemma le_ctrl : s.strict H ≤ s.ctrl H n I :=
  le_sup_left.trans Ideal.le_quotBy

lemma map_le_ctrl : I.map s.φ ≤ s.ctrl H n I :=
  le_sup_right.trans Ideal.le_quotBy

lemma ctrl_top : s.ctrl H n ⊤ = ⊤ :=
  top_unique ((Ideal.map_top _).ge.trans s.map_le_ctrl)

lemma ctrl_mono (hi : I ≤ J) : s.ctrl H n I ≤ s.ctrl H n J :=
  Ideal.quotBy_mono (sup_le_sup le_rfl (Ideal.map_mono hi)) le_rfl

namespace Carries

variable {s}

lemma mono (hc : s.Carries H n I I') (h : H ≤ K) : s.Carries K n I I' :=
  hc.same.mono (s.strict_mono h)

lemma change (hc : s.Carries H n I I')
    (h : Same H I J) (h' : Same (s.strict H) I' J') :
    s.Carries H n J J' :=
  ((h.symm.map s.φ).mono s.map_le_strict).trans (hc.same.trans (h'.mul_left _))

end Carries

/-! ## Compatibility with clean orders -/

end Move

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Border
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

variable {P Q : Place k} {H C I J : Ideal P.A} {c d : ℕ}
  {F S T : Finset ℕ} {i : ℕ}

variable {B : Border P}

namespace Meets

lemma wall_not_le (h : Meets B F H c) (ne : H ≠ ⊤) (hi : i ∉ F) :
    ¬ B.wall i ≤ H := by
  intro hl
  have hc := h.clean_wall hi
  rw [sup_eq_left.mpr hl] at hc
  exact Nat.succ_ne_self _ (hc.codim_unique h.clean ne)

end Meets

namespace Fits

lemma wall_le_iff (h : Fits B F H c) (ne : H ≠ ⊤) : B.wall i ≤ H ↔ i ∈ F :=
  ⟨fun hi => by_contra fun hn => h.meets.wall_not_le ne hn hi, h.wall_le⟩

end Fits

/-! ## Crossing a border with a move -/

namespace Border


namespace Center

lemma wall_le_iff (h : B.Center S C) (ne : C ≠ ⊤) : B.wall i ≤ C ↔ i ∈ S :=
  h.choose_spec.wall_le_iff ne

end Center

end Border

variable {B' : Border Q} {s : Move P Q}

namespace Cross

lemma wall_le_strict (x : Cross B B' s S) (hn : i ≠ B.n) :
    B'.wall i ≤ s.strict (B.wall i) := by
  by_cases hi : i ∈ S
  · rw [x.strict hi]
  rw [x.map hn hi]
  exact s.map_le_strict

lemma map_le_wall (x : Cross B B' s S) (hn : i ≠ B.n) :
    (B.wall i).map s.φ ≤ B'.wall i := by
  by_cases hi : i ∈ S
  · rw [x.strict hi]; exact s.map_le_strict
  rw [x.map hn hi]

lemma map_passive (x : Cross B B' s S) (hs : s.C = ⊤) (i : ℕ) :
    B'.wall i = (B.wall i).map s.φ := by
  by_cases hn : i = B.n
  · rw [hn, x.new, s.E_passive hs, B.past _ le_rfl, Ideal.map_top]
  exact le_antisymm ((x.wall_le_strict hn).trans (s.strict_passive hs).le) (x.map_le_wall hn)

lemma active_old (x : Cross B B' s S) (hn : i ≠ B.n) (hi : i ∈ B'.active) :
    i ∈ B.active := by
  rw [B'.mem_active] at hi
  rw [B.mem_active]
  intro eq
  exact hi (top_unique ((show (B.wall i).map s.φ = ⊤ by rw [eq, Ideal.map_top]).ge.trans
    (x.map_le_wall hn)))

lemma strict_of_le (x : Cross B B' s S) (hi : B.wall i ≤ s.C) :
    B'.wall i = s.strict (B.wall i) := by
  by_cases hs : s.C = ⊤
  · rw [x.map_passive hs, s.strict_passive hs]
  exact x.strict ((x.center.wall_le_iff hs).mp hi)

end Cross

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Lift
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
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

namespace DiffIn


lemma quotBy (h : DiffIn δ I J) (hl : Logs δ H) :
    DiffIn δ (I.quotBy H) (J.quotBy H) := by
  refine ⟨Ideal.quotBy_mono h.le le_rfl, fun x hx => Ideal.mem_quotBy.mpr fun y hy => ?_⟩
  have ha := Ideal.mem_quotBy.mp hx
  have hb := h.send (ha y hy)
  rw [δ.mul, J.add_mem_iff_right (h.le (ha _ (hl hy)))] at hb
  rwa [mul_comm]

end DiffIn

namespace Move

variable (s : Move P Q)

variable {e : Q.A}

lemma lifts_of_coords {ι : Type} {z : ι → P.A}
    (he : van e = s.E) (hz : P.Chart z)
    (hd : ∀ i, δ' (s.φ (z i)) = e * s.φ (δ (z i))) :
    s.Lifts e δ δ' := by
  let a : P.scalar.Tangent s.φ :=
    RingHom.Tangent.push (RingHom.id k) s.φ s.scalar rfl δ'
  let b : P.scalar.Tangent s.φ := e • RingHom.Tangent.map s.φ δ
  have eq : a = b := hz.unique hd
  exact ⟨he, DFunLike.congr_fun eq⟩

variable {s}

lemma Lifts.logs_strict (hd : s.Lifts e δ δ') (hl : Logs δ H) :
    Logs δ' (s.strict H) := by
  have d : DiffIn δ' (H.map s.φ) (H.map s.φ) :=
    DiffIn.of_map _ le_rfl fun x hx => by
      rw [hd.eq]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hl hx))
  exact (d.quotBy hd.logs).send

end Move

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Problem
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

variable {P Q : Place k} {m n : ℕ+}
  {B : Border P} {B' : Border Q} {c : ℕ} {F S : Finset ℕ}
  {p : Problem P m} {q : Problem P n} {s : Move P Q}
  {C : Ideal P.A}

namespace Problem

variable (p)

def turn (s : Move P Q) : Problem Q m where
  H := s.strict p.H
  I := s.ctrl p.H m p.I
  le := s.le_ctrl

end Problem

structure IsBisim (R : Simulation k m n) : Prop where
  accept : ∀ ⦃P B p q⦄, @R P B p q →
    ∀ ⦃S C⦄, B.Center S C → (p.Accept C ↔ q.Accept C)
  turn : ∀ ⦃P B p q⦄, @R P B p q →
    ∀ ⦃Q : Place k⦄ ⦃B' : Border Q⦄ ⦃s S⦄,
      Cross B B' s S → p.Accept s.C → R B' (p.turn s) (q.turn s)

def Similar (B : Border P) (p : Problem P m) (q : Problem P n) : Prop :=
  ∃ R : Simulation k m n, IsBisim R ∧ R B p q

namespace Similar

lemma coinduct (R : Simulation k m n) (h : R B p q) (hr : IsBisim R) : Similar B p q :=
  ⟨R,hr,h⟩

lemma accept (h : Similar B p q) (hc : B.Center S C) : p.Accept C ↔ q.Accept C :=
  let ⟨_,hr,h⟩ := h
  hr.accept h hc

lemma turn (h : Similar B p q) (x : Cross B B' s S) (a : p.Accept s.C) :
    Similar B' (p.turn s) (q.turn s) :=
  let ⟨R,hr,h⟩ := h
  ⟨R,hr,hr.turn h x a⟩

@[refl]
lemma refl : Similar B p p := by
  refine coinduct (fun _ p q => p = q) rfl ?_
  constructor
  · rintro _ _ _ _ rfl; intros; rfl
  · rintro _ _ _ _ rfl; intros; rfl

@[symm]
lemma symm (h : Similar B p q) : Similar B q p := by
  refine coinduct (fun B p q => Similar B q p) h ?_
  constructor
  · intro _ _ _ _ h _ _ hc
    exact (h.accept hc).symm
  · intro _ _ _ _ h _ _ _ _ x a
    exact h.turn x ((h.accept x.center).mpr a)

lemma trans {m' : ℕ+} {p' : Problem P m'}
    (h : Similar B p q) (h' : Similar B q p') : Similar B p p' := by
  refine coinduct (fun {P} B p p' => ∃ q : Problem P n, Similar B p q ∧ Similar B q p')
    ⟨_,h,h'⟩ ?_
  constructor
  · rintro _ _ _ _ ⟨_,h,h'⟩ _ _ hc
    exact (h.accept hc).trans (h'.accept hc)
  · rintro _ _ _ _ ⟨_,h,h'⟩ _ _ _ _ x a
    exact ⟨_, h.turn x a, h'.turn x ((h.accept x.center).mp a)⟩

end Similar

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Probe
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probing a problem

This file and `Axis` implement the Hironaka trick: a similarity
forces equality of orders on the cosupport, at least when dimensions
and marks agree. We isolate the two geometric inputs as `Probes`.

Here we analyze the terminal phase of the probe: testing order
along a wall, in units of the mark. In `Axis` we build up a wall
of sufficiently high order.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {s : Move P Q}
  {H C I T : Ideal P.A} {c n : ℕ}

/-- Adding a variable with zero section T. -/
structure Move.Line (s : Move P Q) (T : Ideal Q.A) : Prop where
  passive : s.C = ⊤
  clean : ∀ ⦃H c⦄, Clean H c → Clean (H.map s.φ ⊔ T) (c+1)
  reflects : ∀ (H : Ideal P.A), (H.map s.φ ⊔ T).comap s.φ ≤ H

/-- Blowing up along C and observing at the strict transform of H.
Here C has codimension one more than H. -/
structure Move.Watch (s : Move P Q) (H C : Ideal P.A) : Prop where
  center : s.C = C
  reflects : (s.strict H ⊔ s.E).comap s.φ ≤ C

structure Probes (k : Type) [Field k] [CharZero k] : Prop where
  line : ∀ P : Place k, ∃ Q, ∃ s : Move P Q, ∃ T, s.Line T
  watch : ∀ {P : Place k} {H C T : Ideal P.A}, Clean T 1 → C = H ⊔ T →
    Neat H → Cuts H T → Neat C → C ≠ ⊤ →
    ∃ Q, ∃ s : Move P Q, s.Watch H C


lemma proper_of_reflects (φ : P.A →+* Q.A) {C' : Ideal Q.A}
    (href : C'.comap φ ≤ C) (ne : C ≠ ⊤) : C' ≠ ⊤ := by
  intro he
  rw [he, Ideal.comap_top] at href
  exact ne (top_unique href)

lemma fil_sup : fil H (H ⊔ T) n = H ⊔ T^n :=
  ((Same.add_left (H := H) (I := T)).symm).pow _

namespace Move

lemma Watch.proper (w : s.Watch H C) (ne : C ≠ ⊤) : s.strict H ⊔ s.E ≠ ⊤ :=
  proper_of_reflects s.φ w.reflects ne

lemma Watch.strict_proper (w : s.Watch H C) (ne : C ≠ ⊤) : s.strict H ≠ ⊤ :=
  proper_of_le le_sup_left (w.proper ne)

end Move

namespace Similar

variable {B : Border P} {F : Finset ℕ} {i : ℕ} {m : ℕ+} {p q : Problem P m}

/-- At a nonfrozen wall: if the restriction of the wall to one
space is an accepted center, it agrees with the restriction to
the other space. -/
lemma wall_eq (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hi : i ∉ F) (eq : C = p.H ⊔ B.wall i)
    (ne : C ≠ ⊤) (a : p.Accept C) :
    q.Accept C ∧ C = q.H ⊔ B.wall i := by
  subst C
  have old := B.old (proper_of_le le_sup_right ne)
  have wf := hp.wall old hi
  have b := (sim.accept (S := insert i F) ⟨_, wf⟩).mp a
  exact ⟨b, ((hq.wall old hi).clean.eq_of_le wf.clean
    (sup_le b.le le_sup_right) ne).symm⟩

end Similar

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Axis
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probing along an axis

We prove invariance of order under similarity, by adding a line
and repeatedly blowing up along the zero point on the axis.
Everything works also starting with a permissible center
instead of the closed point of the germ: order along the
center is invariant too.

Here is the count. Suppose p has order at least r+1, while
q has order at least r, with r at least the mark m.
After N blows there is a wall with p in order at least
N(r+1-m), a multiple of m if N was. Thus q is also in that
order by peeling the wall. This forces q's residual (after
removing a factor of degree N(r-m)) into order at least r+1
if N was chosen large. Working back down, control of derivative
ideals now gives order at least r+1 for q itself.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q} {s : Move P Q}
  {L C T I J : Ideal P.A} {F S : Finset ℕ} {c l d n : ℕ}
  {m : ℕ+} {p q : Problem P m}

namespace Axis

/-- p in residual order at least m+d after n steps. L is
the axis, T the transverse wall ideal (initially the zero section),
I the residual ideal. -/
structure Along (p : Problem P m) (L T I : Ideal P.A) (d n : ℕ) : Prop where
  le : p.H ≤ L
  factor : Same p.H p.I (T ^ (n*d) * I)
  order : I ≤ fil p.H L ((m:ℕ)+d)


namespace Along

lemma accept (a : Along p L T I d n) : p.Accept L :=
  ⟨a.le, a.factor.fil_iff.mpr (Ideal.mul_le_right.trans
    (a.order.trans (fil_anti (Nat.le_add_right ..))))⟩

lemma wall (a : Along p L T I d n) :
    p.I ≤ fil p.H (p.H ⊔ T) (n*d) := by
  rw [fil_sup, a.factor.le_iff le_sup_left]
  exact Ideal.mul_le_left.trans le_sup_right

end Along

variable {U : Ideal Q.A}

lemma along_line (line : s.Line U) (le : p.H ≤ C)
    (hi : p.I ≤ fil p.H C ((m:ℕ)+d)) :
    Along (p.turn s) (s.strict C) U (s.ctrl p.H ((m:ℕ)+d) p.I) d 0 := by
  refine ⟨s.strict_mono le, ?_, ?_⟩
  · change Same _ (s.ctrl _ _ _) _
    rw [zero_mul, pow_zero, one_mul, s.ctrl_passive line.passive p.le,
      s.ctrl_passive line.passive p.le]
  · change _ ≤ fil (s.strict p.H) _ _
    rw [s.ctrl_passive line.passive p.le, s.strict_passive line.passive,
      s.strict_passive line.passive, ← map_fil]
    exact Ideal.map_mono hi

end Axis

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Bound
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded problems

Assign weights to border labels, zero on the frozen ones.
A problem with bound r has a factorization with this border
monomial, the residual ideal having order at most r on the
cosupport.

Suitably controlled moves update this factorization, with the
residual ideal transforming at any marking subject to compatibility.
We will use this calculation both when lowering the bound and
later when stripping off monomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}

def weight (w : ℕ → ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, w i

/-- Weight condition on frozen labels. -/
def NullWeights (w : ℕ → ℕ) (F : Finset ℕ) : Prop := ∀ i ∈ F, w i = 0

def reweight (w : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) (m a : ℕ) : ℕ → ℕ :=
  Function.update w n (weight w S + a - m)

def Border.mon (B : Border P) (w : ℕ → ℕ) : Ideal P.A :=
  ∏ i ∈ B.labels, B.wall i ^ w i

lemma weight_union (w : ℕ → ℕ) (hd : Disjoint S T) :
    weight w (S ∪ T) = weight w S + weight w T :=
  Finset.sum_union hd

lemma weight_mono (w : ℕ → ℕ) (h : S ⊆ T) : weight w S ≤ weight w T :=
  Finset.sum_le_sum_of_subset h

lemma weight_zero_iff : weight w F = 0 ↔ NullWeights w F := Finset.sum_eq_zero_iff

lemma weight_ite (w : ℕ → ℕ) (hs : S ⊆ T) :
    weight w S = ∑ i ∈ T, if i ∈ S then w i else 0 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs]; rfl

lemma exists_pos_of_weight (hw : 0 < weight w S) : ∃ i ∈ S, 0 < w i := by
  by_contra! h
  exact hw.ne' (weight_zero_iff.mpr fun i hi => Nat.eq_zero_of_le_zero (h i hi))

section

variable {n m a : ℕ}

lemma reweight_old (hi : i ≠ n) : reweight w n S m a i = w i :=
  Function.update_of_ne hi ..

lemma reweight_new : reweight w n S m a n = weight w S + a - m :=
  Function.update_self ..

lemma weight_reweight (h : n ∉ T) : weight (reweight w n S m a) T = weight w T :=
  Finset.sum_congr rfl fun i hi => reweight_old (by rintro rfl; exact h hi)

lemma NullWeights.reweight_old (h : NullWeights w F) (hn : n ∉ F) :
    NullWeights (reweight w n S m a) F :=
  weight_zero_iff.mp ((weight_reweight hn).trans (weight_zero_iff.mpr h))

end

lemma Border.fresh (B : Border P) : B.n ∉ B.labels := by rw [B.mem_labels]; exact lt_irrefl _

lemma Border.mon_top (h : NullWeights w B.active) : B.mon w = ⊤ := by
  rw [Border.mon, ← Ideal.one_eq_top]
  apply Finset.prod_eq_one
  intro i _
  by_cases e : B.wall i = ⊤
  · rw [e, ← Ideal.one_eq_top, one_pow]
  rw [h i (B.mem_active.mpr e), pow_zero]

lemma Border.mon_zero (B : Border P) : B.mon 0 = ⊤ := Border.mon_top (fun _ _ => rfl)

lemma Border.Bare.mon_top (h : B.Bare) : B.mon w = ⊤ :=
  Border.mon_top (fun i hi => (B.mem_active.mp hi (h i)).elim)

lemma Border.mon_le_wall (hi : i ∈ B.labels) (hw : 0 < w i) : B.mon w ≤ B.wall i :=
  Ideal.prod_le_inf.trans ((Finset.inf_le hi).trans (Ideal.pow_le_self hw.ne'))

variable {H : Ideal P.A}

lemma Cross.labels_eq (x : Cross B B' s S) : B'.labels = insert B.n B.labels := by
  rw [Border.labels, x.next, Finset.range_add_one]
  rfl

namespace Problem

def residual (p : Problem P m) (B : Border P) (w : ℕ → ℕ) : Ideal P.A :=
  p.I.quotBy (B.mon w)

structure Bound (p : Problem P m) (B : Border P) (F : Finset ℕ) (c : ℕ)
    (w : ℕ → ℕ) (r : ℕ) : Prop where
  fit : Fits B F p.H c
  null : NullWeights w F
  divides : p.I ≤ p.H ⊔ B.mon w
  low : p.Hit → ¬ p.residual B w ≤ fil p.H P.m (r+1)

lemma le_residual : p.I ≤ p.residual B w := Ideal.le_quotBy

lemma residual_eq (h : B.mon w = ⊤) : p.residual B w = p.I := by
  rw [residual, h, Ideal.quotBy_top]

variable {r : ℕ}

lemma bound_zero (h : Fits B F p.H c)
    (low : p.Hit → ¬ p.I ≤ fil p.H P.m (r+1)) :
    p.Bound B F c 0 r :=
  ⟨h, fun _ _ => rfl, by rw [B.mon_zero, sup_top_eq]; exact le_top,
    by rw [residual_eq B.mon_zero]; exact low⟩

namespace Bound

variable (h : p.Bound B F c w r)
include h

lemma neat : Neat p.H := h.fit.neat

lemma mono {r' : ℕ} (le : r ≤ r') : p.Bound B F c w r' :=
  { h with low := fun a g => h.low a (g.trans (fil_anti (Nat.succ_le_succ le))) }

lemma low_of_accept (a : p.Accept C) (ne : C ≠ ⊤) :
    ¬ p.residual B w ≤ fil p.H C (r+1) :=
  fun g => h.low (a.hit ne) (g.trans (fil_mono le_rfl (le_m ne)))

variable {a : ℕ}

lemma null_turn : NullWeights (reweight w B.n S m a) F :=
  h.null.reweight_old (fun hn => B.fresh (h.fit.labels hn))

end Bound

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Contact
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Permitted centers and contact

The goal is to obtain a problem which is not Bad, using only Permitted
centers. The gentle mode is used with mark 1 and asks for a transverse
section at the end instead of empty cosupport. In this mode centers
must avoid points with a transverse section.

Simple problems admit a contact section; we allow an exceptional set of
labels for transversality, which will shrink.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

/-- Square of the maximal ideal on the deepest stratum, modulo H. -/
def Border.deep (B : Border P) (H : Ideal P.A) : Ideal P.A :=
  fil (H ⊔ B.zone B.active) P.m 2

namespace Problem

variable (p)

/-- This point needs improvement. -/
def Bad (B : Border P) (gentle : Prop) : Prop :=
  p.Hit ∧ (gentle → p.I ≤ B.deep p.H)

structure Permitted (B : Border P) (gentle : Prop) (C : Ideal P.A) : Prop where
  accept : p.Accept C
  shield : p.Shield B C
  bad : C ≠ ⊤ → p.Bad B gentle

lemma bad_iff (hn : ¬ gentle) : p.Bad B gentle ↔ p.Hit :=
  ⟨And.left, fun h => ⟨h, fun hg => (hn hg).elim⟩⟩

lemma permitted_iff (hn : ¬ gentle) :
    p.Permitted B gentle C ↔ p.Accept C ∧ p.Shield B C :=
  ⟨fun h => ⟨h.accept, h.shield⟩, fun ⟨a,h⟩ =>
    ⟨a,h,fun ne => (p.bad_iff hn).mpr (a.hit ne)⟩⟩

lemma permits_top : p.Permitted B gentle ⊤ :=
  ⟨p.accepts_top, fun _ ne => (ne rfl).elim, fun ne => (ne rfl).elim⟩

def topJet : Ideal P.A := jets p.H ((m:ℕ)-1) p.I

def Contact (B : Border P) (R : Finset ℕ) (c : ℕ) : Prop :=
  ∃ t ∈ p.topJet, Meets B R (p.H ⊔ van t) (c+1)

variable {p} {t : P.A}

lemma contact_empty (e : p.H = ⊤) : p.Contact B R c :=
  ⟨0, p.topJet.zero_mem, by rw [e, top_sup_eq]; exact meets_top⟩

lemma Contact.mono (hc : p.Contact B F c) (le : F ⊆ R) : p.Contact B R c :=
  let ⟨t, ht, hm⟩ := hc
  ⟨t, ht, hm.mono le⟩

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Geom
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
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

lemma site_scalar (hx : π.SmoothAt (p y)) (hy : (p ≫ π).SmoothAt y) :
    (p.mapOs y).comp (site hx).scalar = (site hy).scalar := by
  rw [Place.scalar_eq, Place.scalar_eq]
  simp only [site, Hom.comp_mapOs]
  rfl

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Order
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

lemma extend_ideal (C : Ideal P.A) :
    ∃ I : P.X.IdealSheafData, I.stalk P.x = C := by
  let f : Sp P.A ⟶ P.X := (P.X.ptOs P.x).hom
  have : IsPreimmersion f := inferInstanceAs (IsPreimmersion (P.X.fromSpecStalk P.x))
  let I := (Sp.ideal C).map f
  refine ⟨I, Sp.ideal_injective ?_⟩
  rw [← eval_ptOs, ideal_eval]
  exact comap_map (Sp.ideal C) f

omit [CharZero k] in
lemma fg_here (hx : π.SmoothAt x) (I : X.IdealSheafData) :
    FGAt x I.stalk := by
  obtain ⟨U,hxU,h⟩ := hx.nhds
  have := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ π)
  exact (fgAt_comap_iff I U.ι ⟨x,hxU⟩).mp ((I.comap U.ι).fg.fgAt _)

lemma support_retract {R : Type} [CommRing R] [IsLocalRing R]
    (q : X.Os x →+* R) [IsLocalHom q]
    (a : Y.pt R) (ea : f.pt a = (X.ptOs x).map q) :
    ∃ h : f a.support = x, a.evalOs.comp (f.mapOs' _ _ h) = q := by
  have h : f a.support = x := by
    rw [← pt.support_pt, ea, pt.support_map, pt.support_ptOs]
  refine ⟨h, (pt.evalOs'_pt f a _ _ rfl h).symm.trans ?_⟩
  apply ptOs_map_injective x
  erw [pt.ptOs_map_evalOs']
  exact ea

lemma line_of_retract (hx : π.SmoothAt x)
    (h : f y = x) (w : Unit → Y.Os y) (hw : f.Coord y w)
    (g : Y.Os y →+* X.Os x) (e : g.comp (f.mapOs' _ _ h) = RingHom.id _)
    (gw : ∀ i, g (w i) = 0) :
    ∃ Q, ∃ s : Move (site hx) Q, ∃ T, s.Line T := by
  subst x
  let Q := site (hw.smoothAt.comp hx)
  let s : Move (site hx) Q := {
    C := ⊤
    neat := neat_top
    φ := f.mapOs y
    scalar := site_scalar ..
    passive := fun _ _ _ _ hz => Hom.Coord.precomp hz hw.smoothAt
    isLocal := fun hh => (hh rfl).elim
    changeCoord := fun hh => (hh rfl).elim }
  refine ⟨Q,s,gen w,rfl,?_,?_⟩
  · intro H c hc
    by_cases ne : H = ⊤
    · rw [ne, Ideal.map_top, top_sup_eq]; exact clean_top
    obtain ⟨z,hz,rfl⟩ := hc ne
    have hzw : Q.Coord (Sum.elim (s.φ ∘ z) w) := hw.comp hz
    erw [map_gen, ← gen_elim]
    simpa only [Nat.card_sum, Nat.card_fin, Nat.card_unique] using hzw.clean
  · intro H
    change Q.A →+* (site hx).A at g
    change g.comp s.φ = RingHom.id _ at e
    refine le_trans (Ideal.comap_mono (Ideal.le_comap_map (f := g))) ?_
    erw [Ideal.map_sup, Ideal.map_map, Ideal.comap_comap, e,
      Ideal.comap_id, Ideal.map_id, map_gen, sup_le_iff]
    refine ⟨le_rfl, gen_le.mpr fun i => ?_⟩
    have : (g ∘ w) i = 0 := gw i
    exact this.symm ▸ H.zero_mem

lemma line (hx : π.SmoothAt x) :
    ∃ Q, ∃ s : Move (site hx) Q, ∃ T, s.Line T := by
  obtain ⟨a,e,h⟩ := AffineSpace.exists_pt_raw (X.ptOs x) (fun _ : Unit => 0)
  obtain ⟨he,eq⟩ := support_retract (RingHom.id (X.Os x)) a (e.trans (pt.map_id _).symm)
  exact line_of_retract hx he _ (AffineSpace.chart _).coord _ eq h

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Companion
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The companion problem

At a positive bound r, we create a new problem asking to
lower that bound. The companion tests both the original
ideal at the original marking and the residual ideal at r.
Using intrinsicness of order it is compatible with similarity.
Crucially it is simple, since the residual ideal already has
order at most r on the cosupport.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}
  {r : ℕ+}

namespace Problem

def companion (p : Problem P m) (B : Border P) (w : ℕ → ℕ)
    (r : ℕ+) : Problem P (m*r) where
  H := p.H
  I := p.H ⊔ (p.I ^ (r:ℕ) ⊔ p.residual B w ^ (m:ℕ))
  le := le_sup_left

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Scene
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

structure Scene (k : Type) [Field k] [CharZero k] where
  X : Scheme.{0}
  π : X ⟶ Sp k
  [smooth : Smooth π]
  [compact : CompactSpace X]
  n : ℕ
  wall : ℕ → X.IdealSheafData
  past : ∀ x i, n ≤ i → (wall i).stalk x = ⊤
  clean : ∀ (x : X) (T : Finset ℕ),
    Clean (P := site (π.smoothAt x)) (T.sup fun i => (wall i).stalk x) T.card

attribute [instance] Scene.smooth Scene.compact

variable {X Y : Scene k} {A : Finset ℕ} {C : X.X.IdealSheafData}

namespace Scene

variable (X)

instance instIsLocallyNoetherianX : IsLocallyNoetherian X.X :=
  LocallyOfFiniteType.isLocallyNoetherian X.π

def place (x : X.X) : Place k := site (X.π.smoothAt x)

def border (x : X.X) : Border (X.place x) :=
  ⟨X.n, fun i => (X.wall i).stalk x, X.past x, X.clean x⟩

def labels : Finset ℕ := Finset.range X.n

def DimLE (d : ℕ) : Prop := ∀ x, (X.place x).dim ≤ d

def Center (A : Finset ℕ) (C : X.X.IdealSheafData) : Prop :=
  ∀ x, (X.border x).Center A (C.stalk x)

/-- New wall sheaves after a blowup. -/
def newWall (A : Finset ℕ) (C : X.X.IdealSheafData) {Z : Scheme.{0}} (f : Z ⟶ X.X)
    (i : ℕ) : Z.IdealSheafData :=
  if i = X.n then C.comap f
  else if i ∈ A then ((X.wall i).comap f).quotBy (C.comap f)
  else (X.wall i).comap f

variable {X}

lemma smoothIdeal_of_neat
    (h : ∀ x, Neat (P := X.place x) (C.stalk x)) : X.π.SmoothIdeal C := by
  refine ⟨C.fg, fun x hx => ?_⟩
  obtain ⟨c,hc⟩ := h x
  obtain ⟨z,hz,e⟩ := hc ((mem_support_iff_stalk_ne_top _).mp hx)
  exact ⟨Fin c,inferInstance,z,hz,e.symm⟩

lemma Center.smoothIdeal (h : X.Center A C) : X.π.SmoothIdeal C :=
  smoothIdeal_of_neat fun x => (h x).neat

end Scene

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Spread
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spreading ideal families

Ideal families occurring in coherent problems are locally generated
by finite systems of functions. We prove preservation by jets,
and openness of cleanness and of meeting a border.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}

abbrev Terms (X : Scene k) := ∀ x, (X.place x).A
abbrev Ideals (X : Scene k) := ∀ x, Ideal (X.place x).A

def Spread (x : X.X) (I : Ideals X) : Prop := FGAt x I

namespace Spread

variable {I J H : Ideals X} {t : Terms X}
  {ι κ : Type} {c : ℕ}

lemma fgAt (h : Spread x I) : FGAt x I := h

lemma congr (h : Spread x I) (e : ∀ᶠ y in 𝓝 x, I y = J y) : Spread x J :=
  h.fgAt.congr e

lemma eventually_eq (h : Spread x I) (h' : Spread x J) (e : I x = J x) :
    ∀ᶠ y in 𝓝 x, I y = J y :=
  h.fgAt.eventually_eq h' e

lemma eventually_le (h : Spread x I) (h' : Spread x J) (e : I x ≤ J x) :
    ∀ᶠ y in 𝓝 x, I y ≤ J y :=
  h.fgAt.eventually_le h'.fgAt.qcAt e

lemma eventually_mem (h : Spread x I) (ht : X.X.RegAt x t) (hm : t x ∈ I x) :
    ∀ᶠ y in 𝓝 x, t y ∈ I y :=
  h.fgAt.qcAt.eventually_mem ht hm

lemma top : Spread x (fun _ => ⊤) := fgAt_top x

lemma bot : Spread x (fun _ => ⊥) := fgAt_bot x

lemma one : Spread x (fun _ => 1) := by simp only [Ideal.one_eq_top]; exact top

lemma stalk (K : X.X.IdealSheafData) : Spread x K.stalk :=
  K.fg.fgAt x

lemma mul (h : Spread x I) (h' : Spread x J) : Spread x (fun y => I y * J y) :=
  h.fgAt.mul h'

lemma pow (h : Spread x I) (n : ℕ) : Spread x (fun y => I y ^ n) :=
  h.fgAt.pow n

lemma span [Finite ι] (z : ι → Terms X) (hz : ∀ i, X.X.RegAt x (z i)) :
    Spread x (fun y => gen (fun i => z i y)) :=
  fgAt_span hz

lemma principal (ht : X.X.RegAt x t) : Spread x (fun y => van (t y)) :=
  fgAt_span_singleton ht

lemma prod (s : Finset ι) (L : ι → Ideals X) (h : ∀ i, Spread x (L i)) :
    Spread x (fun y => ∏ i ∈ s, L i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

lemma wall (i : ℕ) : Spread x (fun y => (X.border y).wall i) :=
  stalk (X.wall i)

lemma extend_term (a : (X.place x).A) :
    ∃ t : Terms X, X.X.RegAt x t ∧ t x = a :=
  X.X.exists_regAt a

lemma extend_terms (z : ι → (X.place x).A) :
    ∃ u : ι → Terms X, (∀ i, X.X.RegAt x (u i)) ∧ (fun i => u i x) = z := by
  choose u hu e using fun i => extend_term (z i)
  exact ⟨u,hu,funext e⟩

lemma clean (h : Spread x H) (hc : Clean (H x) c) :
    ∀ᶠ y in 𝓝 x, Clean (H y) c := by
  by_cases ne : H x = ⊤
  · filter_upwards [h.eventually_eq top ne] with y e
    rw [e]; exact clean_top
  obtain ⟨z,hz,eq⟩ := hc ne
  obtain ⟨u,hu,rfl⟩ := extend_terms z
  have hz' : ∀ᶠ y in 𝓝 x, (X.place y).Coord (fun i => u i y) :=
    Hom.Coord.eventually u hz hu
  filter_upwards [hz', h.eventually_eq (span u hu) eq.symm] with y hy e
  rw [e]; exact hy.clean_fin

/-! ## Jets -/

section

-- In a chart adapted to H, the derivative ideal is generated using
-- just the coordinate differentials tangent to H.

variable {P : Place k} {σ : Type} [Fintype ι] [Fintype κ]

lemma chart_deriv {z : ι ⊕ κ → P.A} (hz : P.Chart z) (g : σ → P.A)
    (le : gen (z ∘ Sum.inl) ≤ gen g) :
    D (gen (z ∘ Sum.inl)) (gen g) =
      gen g ⊔ gen (fun i : κ × σ => P.scalar.partDeriv z (.inr i.1) (g i.2)) := by
  classical
  have hf := Place.chart_iff.mp hz
  apply le_antisymm
  · refine D_le le_sup_left fun δ hl a ha => diff_gen le_sup_left (fun j => ?_) ha
    rw [hf.tangent_eq_sum δ]
    refine Ideal.sum_mem _ ?_
    rintro (i|i) _
    · exact Ideal.mul_mem_right _ _ (Submodule.mem_sup_left
        (le (hl (mem_gen (z ∘ Sum.inl) i))))
    · exact Ideal.mul_mem_left _ _ (Submodule.mem_sup_right (mem_gen _ (i,j)))
  · refine sup_le le_D (gen_le.mpr ?_)
    rintro ⟨i,j⟩
    have hl : Logs (P.scalar.partDeriv z (.inr i)) (gen (z ∘ Sum.inl)) := by
      apply logs_gen
      intro t
      simp [hf.partDeriv_coord]
    exact hl.mem_D (mem_gen g j)

end

end Spread

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Family
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

abbrev Sys (X : Scene k) (m : ℕ+) := ∀ x, Problem (X.place x) m

structure RegularSys (x : X.X) (p : Sys X m) : Prop where
  space : Spread x (fun y => (p y).H)
  ideal : Spread x (fun y => (p y).I)

structure Family (X : Scene k) (m : ℕ+) where
  has : ∀ x, Problem (X.place x) m → Prop

namespace Family

variable (L : Family X m)

def Nearby (x : X.X) (p : Sys X m) : Prop := ∀ᶠ y in 𝓝 x, L.has y (p y)

structure Valid (F : Finset ℕ) (c : ℕ) : Prop where
  labels : F ⊆ X.labels
  fit : ∀ {x p}, L.has x p → Fits (X.border x) F p.H c
  similar : ∀ {x p q}, L.has x p → L.has x q → Similar (X.border x) p q
  localize : ∀ x, ∃ p, L.Nearby x p ∧ RegularSys x p

def Done (gentle : Prop) : Prop :=
  ∀ x p, L.has x p → ¬ p.Bad (X.border x) gentle

variable {L}

lemma Nearby.here {p : Sys X m} (h : L.Nearby x p) : L.has x (p x) :=
  Eventually.self_of_nhds (p := fun y => L.has y (p y)) h

lemma Valid.member (h : L.Valid F c) (x : X.X) : ∃ p, L.has x p :=
  let ⟨_,hn,_⟩ := h.localize x
  ⟨_,hn.here⟩

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Coefficient
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient descent

The lower dimensional problem determined by a section t of maximal
contact. For descent from mark m use the jets of orders j = 0 to m−1
with markings m−j; combine them with common mark m!.

We give a direct differential proof of equivalence. The coefficient
system itself needn't transform exactly as jets. We keep auxiliary
ideals K(j) that do transform exactly; they stay contained in jets,
and are related by a derivation transverse to the section. That is
enough both to test by restriction and to continue.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

def big (m : ℕ+) : ℕ+ := ⟨_, Nat.factorial_pos m⟩
lemma big_one : big 1 = 1 := rfl

def copies (m : ℕ+) (j : ℕ) : ℕ := (big m:ℕ) / ((m:ℕ)-j)

lemma copies_mul {j : ℕ} (hj : j < m) :
    copies m j * ((m:ℕ)-j) = (big m:ℕ) :=
  Nat.div_mul_cancel (Nat.dvd_factorial (Nat.sub_pos_of_lt hj) (Nat.sub_le ..))

lemma copies_pos {j : ℕ} (hj : j < m) : 0 < copies m j := by
  have := (big m).pos
  rw [← copies_mul hj] at this
  exact Nat.pos_of_mul_pos_right this

namespace Problem

variable {K : ℕ → Ideal P.A} {q : Problem P (big m)} {t : P.A} {j : ℕ}

/-- Weighted sum with marking big m. -/
def combined (m : ℕ+) (K : ℕ → Ideal P.A) : Ideal P.A :=
  (Finset.range m).sup fun j => K j ^ copies m j

lemma pow_le_combined (hj : j < m) : K j ^ copies m j ≤ combined m K :=
  Finset.le_sup (f := fun j => K j ^ copies m j) (Finset.mem_range.mpr hj)

lemma combined_one (K : ℕ → Ideal P.A) : combined 1 K = K 0 := by
  simp [combined, copies, big_one]

def coeff (p : Problem P m) (V : Ideal P.A) : Problem P (big m) where
  H := p.H ⊔ V
  I := (p.H ⊔ V) ⊔ combined m (fun j => jets p.H j p.I)
  le := le_sup_left

/-- Certificate that q still represents coefficient descent from p. -/
structure Expansion (p : Problem P m) (q : Problem P (big m)) where
  neat : Neat p.H
  neat' : Neat q.H
  t : P.A
  mem : t ∈ p.topJet
  eq : q.H = p.H ⊔ van t
  K : ℕ → Ideal P.A
  first : K 0 = p.I
  formula : q.I = q.H ⊔ combined m K
  sub : ∀ j < (m:ℕ), K j ≤ jets p.H j p.I
  diff : q.H ≠ ⊤ → ∃ δ : P.Diff, Logs δ p.H ∧ IsUnit (δ t) ∧
    ∀ (j : ℕ), j+1 < (m:ℕ) → DiffIn δ (K j) (K j ⊔ K (j+1))

def Expands (p : Problem P m) (q : Problem P (big m)) : Prop := Nonempty (Expansion p q)

namespace Expansion

variable (e : Expansion p q)
include e

lemma le : p.H ≤ q.H := le_sup_left.trans e.eq.ge

lemma sub_fil (a : p.Accept C) (hj : j < m) :
    e.K j ≤ fil p.H C ((m:ℕ)-j) :=
  (e.sub j hj).trans (jets_le_fil a.order j)

end Expansion

namespace Expands

variable (h : p.Expands q)
include h

lemma ideal_one (hm : m = 1) : q.I = p.I := by
  subst m
  obtain ⟨e⟩ := h
  rw [e.formula, combined_one, e.first, e.eq]
  exact sup_eq_right.mpr (sup_le p.le (van_le.mpr e.mem))

end Expands

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Wall
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clearing a wall

To upgrade a contact across an old border label, cut by
that wall (adding its marked power), then descend the cut
problem via coefficient expansion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

def cut (p : Problem P m) (B : Border P) (i : ℕ) : Problem P m where
  H := p.H
  I := p.I ⊔ (B.wall i) ^ (m:ℕ)
  le := p.le.trans le_sup_left

def wallCoeff (p : Problem P m) (B : Border P) (i : ℕ) : Problem P (big m) :=
  (p.cut B i).coeff (B.wall i)

structure Wall (p : Problem P m) (B : Border P) (i : ℕ)
    (q : Problem P (big m)) : Prop where
  space : q.H = p.H ⊔ B.wall i
  expands : (p.cut B i).Expands q

namespace Wall

variable {q : Problem P (big m)} (h : p.Wall B i q)
include h

lemma neat : Neat p.H := h.expands.some.neat

lemma deep_iff (hi : i ∈ B.active) (hm : m = 1) :
    q.I ≤ B.deep q.H ↔ p.I ≤ B.deep p.H := by
  rw [h.expands.ideal_one hm, Border.deep, h.space,
    sup_assoc, sup_eq_right.mpr (B.le_zone hi)]
  exact sup_le_iff.trans (and_iff_left ((Ideal.pow_le_self m.ne_zero).trans
    ((B.le_zone hi).trans (le_sup_right.trans le_sup_left))))

end Wall

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Simple
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Solving a simple family

Inductively suppose we can solve all families in codimension c+1.
On this basis we solve a simple family in codimension c.

With full contact, descend directly to coefficient problems,
solving simultaneously for all choices. To achieve full contact,
count the number of nonfrozen labels we exclude from the
transversality requirement. To exclude one fewer, solve a
wall-coefficient problem for such a label: afterwards we are good
wherever it is active, so the exclusion is no longer needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

namespace Family

variable {L : Family X m} {R : Finset ℕ}

def Simple (L : Family X m) : Prop :=
  ∀ x p, L.has x p → p.Simple

def Contact (L : Family X m) (R : Finset ℕ) (c : ℕ) : Prop :=
  ∀ x p, L.has x p → p.Contact (X.border x) R c

def descent (L : Family X m) (F : Finset ℕ) (c : ℕ) : Family X (big m) where
  has x q := Fits (X.border x) F q.H (c+1) ∧
    ∃ p, L.has x p ∧ p.Expands q

def wall (L : Family X m) (i : ℕ) : Family X (big m) where
  has x q := ∃ p, L.has x p ∧ p.Wall (X.border x) i q

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Strip
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endgame for bounded problems

If a set T of nonfrozen labels has weight at least m,
its stratum within the subspace H is an intrinsic permissible center.
At final bound zero, we can strip away such strata until there are none.
In gentle mode we use final bound one; T may be taken of size one and
the move along a codimension one stratum preserves linear terms.
This file gives the local calculus for these steps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}

open Classical in
def stop (gentle : Prop) : ℕ := if gentle then 1 else 0

lemma stop_one (h : gentle) : stop gentle = 1 := ite_eq_left h
lemma stop_zero (h : ¬ gentle) : stop gentle = 0 := ite_eq_right h
lemma stop_le : stop gentle ≤ 1 := by unfold stop; split <;> decide

structure Heavy (m : ℕ+) (F : Finset ℕ) (w : ℕ → ℕ) (T : Finset ℕ) : Prop where
  disjoint : Disjoint F T
  weight_ge : (m:ℕ) ≤ weight w T

lemma Heavy.exists_pos (h : Heavy m F w T) : ∃ i ∈ T, 0 < w i :=
  exists_pos_of_weight (m.pos.trans_le h.weight_ge)

lemma Heavy.union_ge (h : Heavy m F w T) : (m:ℕ) ≤ weight w (F ∪ T) :=
  h.weight_ge.trans (weight_mono w Finset.subset_union_right)

namespace Problem

def stratum (p : Problem P m) (B : Border P) (T : Finset ℕ) : Ideal P.A :=
  p.H ⊔ B.zone T

lemma stratum_proper : p.stratum B T ≠ ⊤ ↔ p.H ≠ ⊤ ∧ T ⊆ B.active := by
  rw [← B.zone_proper, ← le_m_iff, ← le_m_iff, ← le_m_iff]
  exact sup_le_iff

variable {r t : ℕ}

namespace Bound

section

variable (h : p.Bound B F c w r) (heavy : Heavy m F w T) (labels : T ⊆ B.labels)
include h heavy labels

lemma stratum_fit : Fits B (F ∪ T) (p.stratum B T) (c+T.card) :=
  h.fit.zone labels heavy.disjoint

lemma stratum_center : B.Center (F ∪ T) (p.stratum B T) :=
  ⟨_,h.stratum_fit heavy labels⟩

end

end Bound

/-! ## Termination measure for stripping -/

structure Hot (p : Problem P m) (B : Border P) (F : Finset ℕ)
    (w : ℕ → ℕ) (t : ℕ) (T : Finset ℕ) : Prop where
  heavy : Heavy m F w T
  ge : ∀ i ∈ T, t ≤ w i
  proper : p.stratum B T ≠ ⊤

namespace Hot

lemma active (h : p.Hot B F w t T) : T ⊆ B.active := (stratum_proper.mp h.proper).2

lemma labels (h : p.Hot B F w t T) : T ⊆ B.labels :=
  h.active.trans B.active_subset

lemma bound (h : p.Hot B F w t T) : t ≤ B.labels.sup w :=
  let ⟨i,hi,_⟩ := h.heavy.exists_pos
  (h.ge i hi).trans (Finset.le_sup (h.labels hi))

lemma select (hw : NullWeights w F)
    (hex : ∃ T, p.Hot B F w t T)
    (cold : ∀ T, ¬ p.Hot B F w (t+1) T) :
    ∃ T, p.Hot B F w t T ∧ (m = 1 → T.card = 1) ∧
      weight w (F ∪ T) - m < t := by
  obtain ⟨T,h,hmin⟩ := wellFounded_lt.has_min {T | p.Hot B F w t T} hex
  change p.Hot B F w t T at h
  have min (R) (hr : R ⊂ T) : weight w R < m :=
    not_le.mp fun high => hmin R (show p.Hot B F w t R from
      ⟨⟨h.heavy.disjoint.mono_right hr.1, high⟩,
        fun i hi => h.ge i (hr.1 hi),
        stratum_proper.mpr ⟨(stratum_proper.mp h.proper).1, hr.1.trans h.active⟩⟩) hr
  refine ⟨T,h,fun e => ?_,?_⟩
  · obtain ⟨i,hi,pos⟩ := h.heavy.exists_pos
    suffices {i} = T by rw [← this]; exact Finset.card_singleton _
    by_contra hn
    have := min {i} (lt_of_le_of_ne (Finset.singleton_subset_iff.mpr hi) hn)
    rw [weight, Finset.sum_singleton, e] at this
    exact not_lt_of_ge pos this
  · obtain ⟨i,hi,lo⟩ : ∃ i ∈ T, w i ≤ t := by
      by_contra! dn
      exact cold T { h with ge := dn }
    rw [weight_union w h.heavy.disjoint, weight_zero_iff.mpr hw, zero_add]
    have := min _ (Finset.erase_ssubset hi)
    have := h.heavy.weight_ge
    have e : weight w (T.erase i) + w i = weight w T := T.sum_erase_add w hi
    omega

end Hot

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Bounded
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Solving a family of bounded problems

We finish the inductions for a bounded family, assuming the
result for higher codimension.

* Main induction on the bound r, solving companions
  (a simple family) to lower the bound.
* At the stopping bound we strip heavy strata until
  there are none. The family then becomes simple.
  Stripping terminates: if no hot strata at threshold t+1,
  one can strip hotspots at threshold t without creating
  new ones.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

namespace Family

variable {L : Family X m} {w : ℕ → ℕ} {t r : ℕ} {T : Finset ℕ}

def Bounded (L : Family X m) (F : Finset ℕ) (c : ℕ)
    (w : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ x p, L.has x p → p.Bound (X.border x) F c w r

def Cold (L : Family X m) (F : Finset ℕ) (w : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ x p, L.has x p → ∀ T, ¬ p.Hot (X.border x) F w t T

def companion (L : Family X m) (w : ℕ → ℕ) (r : ℕ+) : Family X (m*r) where
  has x q := ∃ p, L.has x p ∧ p.companion (X.border x) w r = q

lemma Bounded.mono (b : L.Bounded F c w r) (le : r ≤ t) : L.Bounded F c w t :=
  fun x p hp => (b x p hp).mono le

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Disjoint
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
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

lemma sigma_line (M : ∀ i, (X i).Line) :
    ∃ L : (∐ X).Line, ∀ i, (Sigma.ι X i).lineMap L = M i := by
  classical
  let P (y : (∐ X :)) (u : (∐ X).Rawˣ) :=
    ∃ i x, Sigma.ι X i x = y ∧ (M i).RegAt x ((Sigma.ι X i).rawMap u)
  have pull {i} {x} {u} (h : P (Sigma.ι X i x) u) :
      (M i).RegAt x ((Sigma.ι X i).rawMap u) := by
    obtain ⟨j,z,e,hz⟩ := h
    cases (sigmaι_eq_iff ..).mp e
    exact hz
  let a : Atlas (∐ X).𝒪 := {
    Frame := P
    cover := by
      intro y
      obtain ⟨i,x,rfl⟩ := sigma_cover y
      obtain ⟨v,hv⟩ := (M i).exists_frame' x
      obtain ⟨u,hu⟩ := sigma_raw_unit (X := X) (Function.update 1 i v)
      exact ⟨u,i,x,rfl, by rwa [hu, Function.update_self]⟩
    eventually := by
      rintro y u ⟨i,x,rfl,h⟩
      exact ((Sigma.ι X i).isOpenEmbedding.isOpenMap.nhds_le x)
        (eventually_map.mpr (h.eventually.mono fun z hz => ⟨i,z,rfl,hz⟩))
    compat := by
      rintro y u v ⟨i,x,rfl,h⟩ hv
      apply Scheme.RegAt.line
      apply ((Sigma.ι X i).regAt_rawMap_iff x _).mp
      let w := Units.map (Sigma.ι X i).rawMap.toMonoidHom u
      rw [map_mul]
      exact (RegAt.frame_iff' (u := w) h).mp (pull hv) }
  refine ⟨a.line,fun i => ext_frame fun x => ?_⟩
  obtain ⟨u,h⟩ := a.cover (Sigma.ι X i x)
  exact ⟨Units.map (Sigma.ι X i).rawMap.toMonoidHom u,
    (a.regAt_line h).pull (Sigma.ι X i) x, pull h⟩

lemma sigma_ample [Finite ι] {V : Set (∐ X :)}
    (h : ∀ i, AmpleUnit ((Sigma.ι X i) ⁻¹' V)) :
    AmpleUnit V := by
  choose M s hM hs hV using h
  obtain ⟨L,hL⟩ := sigma_line M
  obtain ⟨t,ht⟩ := sigma_raw s
  refine ⟨L,t,?_,?_,?_⟩
  · exact (isAmple_iff_clopen_cover _ sigma_cover).mpr fun i => by rw [hL]; exact hM i
  · intro y
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    apply (regAt_pull_iff (Sigma.ι X i) x).mp
    rw [hL, ht]
    exact hs i x
  · intro y
    obtain ⟨i,x,rfl⟩ := sigma_cover y
    rw [← isUnit_map_iff ((Sigma.ι X i).mapOs x)]
    change IsUnit ((Sigma.ι X i).rawMap t x) ↔ _
    rw [ht]
    exact hV i x

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Start
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The initial center

Eventually the jet ideal is either the subspace ideal or the unit ideal.
This stabilization is open and, for sufficiently high jet level, transfers
across similarity. At a common such level the jet ideal is a well-defined
permissible center, and the transforms over it have bounded order.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

variable {r : ℕ}

def start (p : Problem P m) (r : ℕ) : Ideal P.A := jets p.H r p.I

def Ready (p : Problem P m) (r : ℕ) : Prop := p.start r = p.H ∨ p.start r = ⊤

lemma le_start : p.H ≤ p.start r := p.le.trans le_jets

namespace Ready

variable (hr : p.Ready r)
include hr

lemma fits (h : Fits B F p.H c) : Fits B F (p.start r) c := by
  rcases hr with a|a
  · rwa [a]
  · rw [a]; exact fits_top h.labels

lemma center (h : Fits B F p.H c) : B.Center F (p.start r) := ⟨_,hr.fits h⟩

lemma accept : p.Accept (p.start r) := by
  rcases hr with e|e
  · rw [e]; exact ⟨le_rfl, le_jets.trans (e.le.trans le_fil)⟩
  · rw [e]; exact p.accepts_top

end Ready

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Run
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw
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

/-- Point where no more steps are necessary. -/
def Scene.Good (X : Scene k) (gentle : Prop) (I : X.X.IdealSheafData) (x : X.X) : Prop :=
  I.stalk x = ⊤ ∨
    (gentle ∧ ∃ t : (X.place x).A, t ∈ I.stalk x ∧ Meets (X.border x) ∅ (van t) 1)

lemma Scene.good_normal (x : X.X) :
    X.Good False I x ↔ I.stalk x = ⊤ := by simp [Good]

section

def start (I : X.X.IdealSheafData) : Sys X 1 :=
  fun x => ⟨⊥, I.stalk x, bot_le⟩

end

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_SceneBorder
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw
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

abbrev CleanAt {x : X} (hx : f.SmoothAt x) (I : Ideal (X.Os x)) (c : ℕ) :=
  Clean (P := site hx) I c

lemma clean_of_open [IsOpenImmersion i] {g : Y ⟶ Sp k} (e : i ≫ f = g)
    {I : Ideal (X.Os (i y))} {hx : f.SmoothAt (i y)} {hy : g.SmoothAt y}
    (h : CleanAt hy (I.map (i.mapOs y)) c) :
    CleanAt hx I c := by
  subst g
  intro ne
  have ne' : I.map (i.mapOs y) ≠ ⊤ := fun e => ne (map_top_iff.mp e)
  obtain ⟨t,ht,eq⟩ := h ne'
  have b := i.bijective_mapOs_flat y
  choose z hz using fun j => b.surjective (t j)
  obtain rfl : i.mapOs y ∘ z = t := funext hz
  have hn : f.Coord (i y) z := (Hom.coord_iff_open i y z).mpr ht
  refine ⟨z,hn,?_⟩
  have e' : (gen z).map (i.mapOs y) = I.map (i.mapOs y) := (map_gen ..).trans eq
  exact (Ideal.comap_map_of_bijective _ b).symm.trans
    ((congrArg (Ideal.comap _) e').trans (Ideal.comap_map_of_bijective _ b))

end

namespace Scene

variable {X : Scene k} {ι : Type}

lemma cleanAt (X : Scene k) (x : X.X) (T : Finset ℕ) :
    CleanAt (X.π.smoothAt x) (T.sup fun i => (X.wall i).stalk x) T.card :=
  X.clean x T

lemma clean_range (X : Scene k) (x : X.X) [Finite ι]
    {e : ι → ℕ} (he : Function.Injective e) :
    CleanAt (X.π.smoothAt x) (⨆ i, (X.wall (e i)).stalk x) (Nat.card ι) := by
  let := Fintype.ofFinite ι
  have h := X.cleanAt x (Finset.univ.image e)
  rw [Finset.sup_image, Finset.card_image_of_injective _ he] at h
  simpa [Finset.sup_eq_iSup, Nat.card_eq_fintype_card] using h

variable {C : X.X.IdealSheafData}

/-- The condition for adding a new label. -/
def CanAdd (X : Scene k) (K : X.X.IdealSheafData) : Prop :=
  ∀ x, Meets (X.border x) ∅ (K.stalk x) 1

def more (X : Scene k) (K : X.X.IdealSheafData) (i : ℕ) : X.X.IdealSheafData :=
  if i = X.n then K else X.wall i

variable {K : X.X.IdealSheafData}

lemma CanAdd.clean (h : X.CanAdd K) (x : X.X) (T : Finset ℕ) :
    CleanAt (X.π.smoothAt x) (T.sup fun i => (X.more K i).stalk x) T.card := by
  have eq {T : Finset ℕ} (hn : X.n ∉ T) :
      (T.sup fun i => (X.more K i).stalk x) = T.sup fun i => (X.wall i).stalk x :=
    Finset.sup_congr rfl fun i hi => by
      rw [more, ite_eq_right (show i ≠ X.n from fun e => hn (e ▸ hi))]
  by_cases hn : X.n ∈ T
  · rw [← Finset.insert_erase hn, Finset.sup_insert, eq (Finset.notMem_erase _ _),
      Finset.card_insert_of_notMem (Finset.notMem_erase _ _), add_comm _ 1, more, ite_eq_left rfl]
    exact h x _ (by simp)
  · rw [eq hn]; exact X.cleanAt x T

def CanAdd.scene (h : X.CanAdd K) : Scene k where
  X := X.X
  π := X.π
  n := X.n + 1
  wall := X.more K
  past x i hi := by rw [more, ite_eq_right (by omega)]; exact X.past x i (by omega)
  clean x T := h.clean x T

def trivialBorder {B : Scheme.{0}} [CompactSpace B] (f : B ⟶ Sp k) [Smooth f] :
    Scene k where
  X := B
  π := f
  n := 0
  wall _ := ⊤
  past _ _ _ := stalk_top _
  clean x T := by
    change CleanAt (f.smoothAt x)
      (T.sup fun _ => (⊤ : B.IdealSheafData).stalk x) _
    rcases T.eq_empty_or_nonempty with rfl|hne
    · exact clean_bot
    · rw [Finset.sup_const hne, stalk_top]
      exact clean_top

lemma bare_trivialBorder {B : Scheme.{0}} [CompactSpace B] (f : B ⟶ Sp k) [Smooth f] (x : B) :
    ((trivialBorder f).border x).Bare := fun _ => stalk_top _

end Scene

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Journey
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

/-- A projective model in progress over a base `B`, with interior `U` via
the specified map `g`. The interior is the full preimage of `V`. -/
structure Journey (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B) (X : Scene k) where
  p : X.X ⟶ B
  [proj : IsProjective p]
  «over» : p ≫ f = X.π
  j : U ⟶ X.X
  [op : IsOpenImmersion j]
  comm : j ≫ p = g
  interior : Set.range j = p ⁻¹' V
  ample : AmpleUnit V → AmpleUnit (Set.range j)

attribute [instance] Journey.proj Journey.op

/-- Off all the walls except possibly those in `H`. -/
def Scene.Free (X : Scene k) (H : Set ℕ) (x : X.X) : Prop :=
  ∀ i, i ∉ H → (X.wall i).stalk x = ⊤

lemma Scene.free_empty (X : Scene k) (x : X.X) :
    X.Free ∅ x ↔ (X.border x).Bare :=
  ⟨fun h i => h i (by simp), fun h i _ => h i⟩

namespace Journey

variable (T : Journey f V g X) {H : Set ℕ}

include T in
lemma qp [IsQuasiProjective f] : IsQuasiProjective X.π := by
  have := IsProjective.isQuasiProjective T.p
  rw [← T.over]
  infer_instance

lemma base : T.j ≫ X.π = g ≫ f := by rw [← T.over, ← Category.assoc, T.comm]

def Complete (H : Set ℕ) : Prop :=
  ∀ x, X.Free H x ↔ x ∈ Set.range T.j

lemma bare_iff (h : T.Complete ∅) (x : X.X) :
    (X.border x).Bare ↔ x ∈ Set.range T.j := (X.free_empty x).symm.trans (h x)

end Journey

/-- Goal before adding horizontal labels. -/
def Vertical (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B) : Prop :=
  ∃ (X : Scene k) (T : Journey f V g X), T.Complete ∅

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Extraction
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting a model at the first hit
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

namespace Journey

variable {W : Scheme.{0}} {a : W ⟶ B}

lemma range_iff (i : U ⟶ W) [IsClosedImmersion i] (w : W) :
    w ∈ Set.range i ↔ i.ker.stalk w ≠ ⊤ := by
  rw [← mem_support_iff_stalk_ne_top]
  change _ ↔ w ∈ (i.ker.support : Set W)
  rw [i.support_ker, i.isClosedMap.isClosed_range.closure_eq]

lemma eq_of_connected [IsLocallyNoetherian W] [PreconnectedSpace U]
    (i : U ⟶ W) [IsClosedImmersion i] {J : W.IdealSheafData} {w : W}
    (hw : J.stalk w ≠ ⊤) (e : ∀ v, J.stalk v ≠ ⊤ → J.stalk v = i.ker.stalk v) :
    J = i.ker := by
  have wr : w ∈ Set.range i := (range_iff i w).mpr (by rwa [← e w hw])
  let P := i ⁻¹' (J.support : Set W)
  have mem (u) : u ∈ P ↔ J.stalk (i u) ≠ ⊤ := mem_support_iff_stalk_ne_top _
  have eq : P = Set.univ := by
    have op : IsOpen P := by
      refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
      have ev := (J.fg.fgAt _).eventually_eq (i.ker.fg.fgAt _) (e _ ((mem u).mp hu))
      refine Filter.mem_of_superset (i.continuous.continuousAt.eventually ev) ?_
      intro v (hv : J.stalk (i v) = i.ker.stalk (i v))
      refine (mem v).mpr ?_
      rw [hv, ← range_iff]
      exact Set.mem_range_self _
    have cl : IsClosed P := J.support.isClosed.preimage i.continuous
    apply IsClopen.eq_univ ⟨cl,op⟩
    obtain ⟨u,rfl⟩ := wr
    exact ⟨u,(mem u).mpr hw⟩
  refine ext_stalk fun v => ?_
  by_cases hv : J.stalk v = ⊤
  · exact hv.trans (Eq.symm (by_contra fun hn => by
      obtain ⟨u,rfl⟩ := (range_iff i v).mpr hn
      exact (mem u).mp (by rw [eq]; trivial) hv))
  exact e v hv

end Journey

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Horizontal
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding horizontal labels
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

variable {ι : Type} {D : ι → U.IdealSheafData} {S : Set ι} {e : ι → ℕ} {b : ι}
  {T : Journey f V g X} {I : X.X.IdealSheafData}

namespace Journey

structure Labels (T : Journey f V g X) (D : ι → U.IdealSheafData)
    (S : Set ι) (e : ι → ℕ) : Prop where
  inj : S.InjOn e
  lt : ∀ i ∈ S, e i < X.n
  label : ∀ i ∈ S, (X.wall (e i)).comap T.j = D i
  complete : T.Complete (e '' S)

open Filter Topology

lemma free_add {K : X.X.IdealSheafData} (a : X.CanAdd K)
    (H : Set ℕ) (x : X.X) :
    a.scene.Free (insert X.n H) x ↔ X.Free H x := by
  change (∀ l, l ∉ insert X.n H → (X.more K l).stalk x = ⊤) ↔ _
  simp only [Set.mem_insert_iff, not_or]
  constructor
  · intro h l hl
    by_cases he : l = X.n
    · exact X.past x l he.ge
    have := h l ⟨he,hl⟩
    rwa [Scene.more, ite_eq_right he] at this
  · rintro h l ⟨he,hl⟩
    rw [Scene.more, ite_eq_right he, h l hl]

end Journey

def Horizontal (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B)
    (D : ι → U.IdealSheafData) (S : Set ι) : Prop :=
  ∃ (X : Scene k) (T : Journey f V g X) (e : ι → ℕ), T.Labels D S e

namespace Journey.Labels

lemma add (h : T.Labels D S e) (hb : b ∉ S)
    {K : X.X.IdealSheafData} (a : X.CanAdd K) (eq : K.comap T.j = D b) :
    Horizontal f V g D (insert b S) := by
  classical
  let l := Function.update e b X.n
  have lb : l b = X.n := Function.update_self ..
  have old (i) (hi : i ∈ S) : l i = e i :=
    Function.update_of_ne (fun (he : i = b) => hb (he ▸ hi)) ..
  let R : Journey f V g a.scene := {
    p := T.p, proj := T.proj, «over» := T.over, j := T.j, op := T.op
    comm := T.comm, interior := T.interior, ample := T.ample }
  refine ⟨_,R,l,?_,?_,?_,?_⟩
  · rw [Set.injOn_insert hb, lb, Set.image_congr old]
    exact ⟨h.inj.congr (fun i hi => (old i hi).symm),
      by rintro ⟨i,hi,eq⟩; exact (h.lt i hi).ne eq⟩
  · rintro i (hi|hi)
    · rw [hi, lb]; exact Nat.lt_succ_self _
    · rw [old i hi]; exact Nat.lt_succ_of_lt (h.lt i hi)
  · intro i hi
    change (X.more K (l i)).comap T.j = D i
    rcases hi with hi|hi
    · rw [hi, lb, Scene.more, ite_eq_left rfl, eq]
    · rw [old i hi, Scene.more, ite_eq_right (h.lt i hi).ne, h.label i hi]
  · rw [Set.image_insert_eq, lb, Set.image_congr old]
    exact fun x => (free_add a _ x).trans (h.complete x)

end Journey.Labels

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Spec
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsProjective.comp _root_.AlgebraicGeometry.IsQuasiProjective.comp _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstScheme _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsProjectiveOfIsIsoScheme _root_.AlgebraicGeometry.instIsQuasiProjectiveOverSchemeAffineSpaceInferInstanceOverClassOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

namespace Model

variable {u : U ⟶ Sp k} (M : Model u)

/-- A projective map to `X` is an isomorphism over `U` via the specified map `M.j`. -/
structure Resolves (g : U ⟶ X) (f : X ⟶ Sp k) (p : M.Y ⟶ X) : Prop where
  projective : IsProjective p
  projective_comp : IsProjective f → IsProjective M.π
  «over» : p ≫ f = M.π
  comm : M.j ≫ p = g
  preimage : p ⁻¹' Set.range g = Set.range M.j
  isPullback : IsPullback M.j (𝟙 U) p g

end Model

end Resolution

open Resolution

/-- Assembly interface for resolution and SNC compactification. -/
class Resolution : Prop where
  resolve {k : Type} [Field k] [CharZero k] {U X : Scheme.{0}}
    (g : U ⟶ X) [IsImmersion g] (f : X ⟶ Sp k) [IsQuasiProjective f]
    (h : Smooth (g ≫ f)) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p
  compactify {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsQuasiProjective u]
    (h : Smooth u) :
    ∃ M : Model u, IsProjective M.π
  compactifyAffine {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsAffine U]
    (h : Smooth u) :
    ∃ M : Model u, IsProjective M.π ∧ M.Hyperplane
  resolveExt {k : Type} [Field k] [CharZero k] {U X : Scheme.{0}}
    (g : U ⟶ X) [IsImmersion g] (f : X ⟶ Sp k) [IsQuasiProjective f]
    {ι : Type} (D : ι → U.IdealSheafData) (h : (g ≫ f).SNC D) :
    ∃ (M : Model (g ≫ f)) (p : M.Y ⟶ X), M.Resolves g f p ∧ M.Extends D
  compactifyExt {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsQuasiProjective u]
    {ι : Type} (D : ι → U.IdealSheafData) (h : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Extends D
  compactifyAffineExt {k : Type} [Field k] [CharZero k] {U : Scheme.{0}}
    (u : U ⟶ Sp k) [IsAffine U]
    {ι : Type} (D : ι → U.IdealSheafData) (h : u.SNC D) :
    ∃ M : Model u, IsProjective M.π ∧ M.Hyperplane ∧ M.Extends D

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Vertical
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vertical models: assembling the connected components
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

open Limits

variable {ι : Type} [Finite ι]

attribute [local instance] sigma_open sigma_closed

namespace Vertical

lemma of_iso {U' : Scheme.{0}} (e : U' ⟶ U) [IsIso e] (h : Vertical f V (e ≫ g)) :
    Vertical f V g := by
  obtain ⟨X,T,hT⟩ := h
  have range : Set.range (inv e ≫ T.j) = Set.range T.j := by
    change Set.range (T.j ∘ inv e) = _
    rw [Set.range_comp, (inv e).surjective.range_eq, Set.image_univ]
  let R : Journey f V g X := {
    T with
    j := inv e ≫ T.j
    op := inferInstance
    comm := by rw [Category.assoc, T.comm, IsIso.inv_hom_id_assoc]
    interior := range.trans T.interior
    ample := by rw [range]; exact T.ample }
  exact ⟨X,R,fun x => (hT x).trans (Set.ext_iff.mp range.symm x)⟩

end Vertical

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Output
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Read off a model
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {U B : Scheme.{0}} {f : B ⟶ Sp k} {g : U ⟶ B} {u : U ⟶ Sp k}
    {ι : Type} {D : ι → U.IdealSheafData}

omit [CharZero k] in
lemma Model.resolves_of [Mono g] (M : Model u) {p : M.Y ⟶ B}
    [IsProjective p] (hp : p ≫ f = M.π) (hj : M.j ≫ p = g)
    (sub : p ⁻¹' Set.range g ⊆ Set.range M.j) :
    M.Resolves g f p where
  projective := inferInstance
  projective_comp _ := by rw [← hp]; infer_instance
  «over» := hp
  comm := hj
  preimage := sub.antisymm (by
    rintro _ ⟨x,rfl⟩
    rw [Set.mem_preimage, ← Hom.comp_apply, hj]
    exact Set.mem_range_self _)
  isPullback := by
    refine IsPullback.mk' (by rw [hj, Category.id_comp])
      (fun _ _ _ h _ => (cancel_mono M.j).mp h) ?_
    intro Z a b e
    have le : Set.range a ⊆ Set.range M.j := by
      rintro _ ⟨x,rfl⟩
      apply sub
      rw [Set.mem_preimage, ← Hom.comp_apply, e, Hom.comp_apply]
      exact Set.mem_range_self _
    refine ⟨_,IsOpenImmersion.lift_fac _ _ le,?_⟩
    rw [Category.comp_id, ← cancel_mono g, ← e, ← hj,
      ← Category.assoc, IsOpenImmersion.lift_fac]

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Resolution_Main
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of resolution and SNC compactification
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Limits

variable {U X B : Scheme.{0}} {f : X ⟶ Sp k} {g : U ⟶ X} {u : U ⟶ Sp k}
    {ι : Type} {D : ι → U.IdealSheafData}

open scoped AlgebraicGeometry

lemma smooth_p (S : Scheme.{0}) (σ : Type) [Finite σ] :
    Smooth (prod.fst : S ⨯ PSpace σ ⟶ S) := by
  rw [Hom.smooth_iff_forall_smoothAt]
  intro x
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart S x
  rw [← PSpace.opensRange_ofAffine] at hi
  obtain ⟨y,rfl⟩ := hi
  apply Hom.SmoothAt.of_open
  rw [PSpace.ofAffine_fst]
  exact Hom.smoothAt _ _

attribute [local instance] smooth_p

open LineBundle

lemma ample_chart {σ : Type} [Finite σ] (S : Scheme.{0}) [IsAffine S] (i : σ) :
    AmpleUnit (Set.range (PSpace.ofAffine S i)) := by
  refine ⟨_,_,?_,PSpace.reg_relX S i,fun x => ?_⟩
  · have : IsAffineHom (prod.snd : S ⨯ PSpace σ ⟶ _) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasBinaryProduct' _ _) inferInstance
    exact (PSpace.isAmple_O1 σ).pull_affine prod.snd
  · rw [PSpace.isUnit_relX, ← PSpace.opensRange_ofAffine]
    rfl

omit [CharZero k] in
lemma empty_snc (h : Smooth u) : u.SNC Empty.elim :=
  Hom.snc_empty.mpr h

end OAI.NumberTheory.Transcendence.Resolution
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Birational_Existence
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

lemma chow (π : X ⟶ Sp k) [IsIntegral X] [IsProper π] :
    ∃ (Y : Scheme) (p : Y ⟶ X), IsIntegral Y ∧ IsProjective (p ≫ π) ∧ Birat p := by
  obtain ⟨Y, p, U, j, -, hd, hpb, _, _, -, -, hp⟩ := BoxProjective.chow π
  have := integral_of_denseOpen U hd
  refine ⟨Y, p, isIntegral_of_schemeDominant j, hp.isProjective, _, j, ?_, inferInstance, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance
  · rw [hpb.w, Category.id_comp, isDominant_iff, DenseRange, U.range_ι]
    exact ⟨inferInstance, hd⟩

attribute [local instance] IsProjective.isProper

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Exceptional_ResolutionIndependence
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Independence of resolution

Comparing log canonical bundles (cf. [L] “Comparison on a resolved graph”,
and discussion of the definition of log general type).
For a proper birational morphism of smooth pairs with NC boundary and
reduced total-transform SNC upstairs, the log canonical upstairs differs from
the pullback of log canonical downstairs by an effective exceptional divisor.
Thus in the projective case log bigness is unchanged. Relate arbitrary resolutions
by a common resolution.

Also stability under base change by field extensions.
-/

section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

variable {k K : Type} [Field k] [Field K] {X Y : Scheme.{0}}

lemma etaleAt_of_mem_isoLocus {f : Y ⟶ X} {y : Y} (h : f y ∈ isoLocus f) : f.EtaleAt y := by
  apply Scheme.Hom.EtaleAt.of_open (f := (f ⁻¹ᵁ isoLocus f).ι) (x := ⟨y, h⟩)
  rw [← morphismRestrict_ι]
  exact Scheme.Hom.etaleAt _ _

end OAI.NumberTheory.Vojta.Geometry
end
end


