-- Prove2me | Definitions.hex_36.hex_97.Def_OAIQ844VE229
-- name    : OAIQ844VE229
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:50:03.271817+00:00
-- url     : https://prove2.me/theorems/3697d65e-744a-5854-b579-732099feb6c2
-- title:
--   Definitions bundle OAIQ844VE229 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 194 declarations of OpenAI's Lean: 156 definitions, 3 inductive types or structures, 2 instances and 33 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2765_1_458`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2765_1_459`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2765_1_460`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2765_1_461`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2765_1_462`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2765_1_463`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2765_1_464`, `OAI.NumberTheory.EffectiveVojta.Algorithm.ec71327_2765_1_465`, `OAI.NumberTheory.EffectiveVojta.Geometry.AdelicPrice`, `OAI.NumberTheory.EffectiveVojta.Geometry.FrameCost`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_100`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_101`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_102`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_103`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_104`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_105`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_106`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_107`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_108`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_109`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_110`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_111`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_112`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_113`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_114`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_115`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_116`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_117`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_118`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_119`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_120`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_121`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_122`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_123`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_124`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_125`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_126`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_127`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_128`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.ec85619_8168_1_129` and 119 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Algorithm_Violation`, `EffectiveVojta_Geometry_GenericPointInequality`, `EffectiveVojta_ManySortedModel_NumberFieldTransfer`, `NumberTheory_EffectiveVojta_ManySortedModel_NumberFieldTransfer`, `Transcendence_ModSh_Comparison`, `Transcendence_ModSh_TensorOperations`, `Transcendence_QC_Comparison`, `Transcendence_RingSh_DirectImage`, `Transcendence_RingSh_Restriction`, `Transcendence_RingSh_SchemeModules`, `Transcendence_ToposInterop_AbelianSheaves`, `Transcendence_ToposInterop_ChartMaps`, `Vojta_Geometry_Comparison_LineBundles`, `Vojta_Geometry_LineBundle_InvertibleSheaves`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE214` and `OAIQ844VE216` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE246` and `OAIQ844VE247`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.QuasiAffine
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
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
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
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
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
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
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_05.hex_3e.Def_OAIQ844VE214
import Definitions.hex_56.hex_fa.Def_OAIQ844VE216

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Algorithm_Violation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of a violation

Identify the internal predicate `Bad` with a violation of the inequality.
The interpretation works uniformly for quoted standard codes.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

open ManySortedModel

variable (M : ManySortedModel World)

set_option synthInstance.maxSize 12288

@[reducible] noncomputable def ec71327_2765_1_458 :
    OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → Type :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_459 :
    (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World A B) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_460 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_458 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_459 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_458 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_459 M ec71327_2765_1_36 ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_458 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_458 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (x : Nat) (y : OAI.NumberTheory.EffectiveVojta.RatCode), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_73) (ec71327_2765_1_77 M (ec71327_2765_1_5 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36 ec71327_2765_1_54 (ec71327_2765_1_46 M x) (ec71327_2765_1_68 M y))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : Int) (y : Nat), @Eq.{1} (ec71327_2765_1_458 M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@ec71327_2765_1_459 M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) → (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_458 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@ec71327_2765_1_459 M ec71327_2765_1_36 ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_458 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_458 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M) (ec71327_2765_1_16 OAI.NumberTheory.EffectiveVojta.RatCode ec71327_2765_1_15 ec71327_2765_1_41 ec71327_2765_1_6 ec71327_2765_1_42 OAI.NumberTheory.EffectiveVojta.instNamedNat ec71327_2765_1_25 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2765_1_63) ec71327_2765_1_457

@[reducible] noncomputable def ec71327_2765_1_461 :
    OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → Type :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_462 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_461 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36 ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_461 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_461 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (x : Int) (y : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_60) (ec71327_2765_1_70 M (ec71327_2765_1_7 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_38 ec71327_2765_1_36 (ec71327_2765_1_47 M x) (ec71327_2765_1_46 M y))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (x : Nat) (y : Int), @Eq.{1} (ec71327_2765_1_461 M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36 ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) → (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_461 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_461 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote_prod.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World Int Nat ec71327_2765_1_21 ec71327_2765_1_15 ec71327_2765_1_12 ec71327_2765_1_6 OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeInt.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) ec71327_2765_1_460

@[reducible] noncomputable def ec71327_2765_1_463 :
    OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → OAI.NumberTheory.EffectiveVojta.Fam.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World → Type :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M

@[reducible] noncomputable def ec71327_2765_1_464 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_463 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_463 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (x : Nat) (y : Int), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_58) (ec71327_2765_1_71 M (ec71327_2765_1_14 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36 ec71327_2765_1_38 (ec71327_2765_1_46 M x) (ec71327_2765_1_47 M y))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ (n : Nat), @Eq.{1} (ec71327_2765_1_463 M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (ec71327_2765_1_463 M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M) (ec71327_2765_1_16 Int ec71327_2765_1_15 ec71327_2765_1_21 ec71327_2765_1_6 ec71327_2765_1_12 OAI.NumberTheory.EffectiveVojta.instNamedNat OAI.NumberTheory.EffectiveVojta.instNamedInt (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeInt.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World)) ec71327_2765_1_462

@[reducible] noncomputable def ec71327_2765_1_465 :
    @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M :=
  @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ (n : Nat), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_36) (ec71327_2765_1_46 M n) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) fun (c : OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ instNatCastNat) n)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) → OAI.NumberTheory.EffectiveVojta.Algorithm.Violations M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote_nat.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2765_1_464

end OAI.NumberTheory.EffectiveVojta.Algorithm
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_ToposInterop_AbelianSheaves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Equivalence with Mathlib sheaves of abelian groups

As for sets in Interop. `Site.abFunctor h` is induced by taking sections
on charts; fully faithful additive, equivalence in the stable universe range.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

universe u v

variable {S : Site.{u}}

namespace ToposInterop

variable {C : Type u} [Category.{0} C]

scoped instance hasSheafifyAb (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{max u v} :=
  hasSheafifyEssentiallySmallSite.{_,_,_,_,max u v} J _

end ToposInterop

open scoped ToposInterop

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_ModSh_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

universe u v w

variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}

/-! ## Lifting binary operations -/

/-! ## Isomorphisms -/

open scoped RingSh.Realization

namespace ModSh

variable {R : RingSh S} {M N : ModSh.{_, _, v} R}

def Equiv.toIso (e : M.Equiv N) : M ≅ N where
  hom := e.toHom
  inv := e.symm.toHom
  hom_inv_id := Hom.ext (funext fun p => LinearMap.ext ((e p).symm_apply_apply))
  inv_hom_id := Hom.ext (funext fun p => LinearMap.ext ((e p).apply_symm_apply))

lemma isIso_iff_bijective (f : M.Hom N) :
    IsIso f.asArrow ↔ ∀ p, Function.Bijective (f p) := by
  constructor
  · intro _ p
    let g := Hom.stalk (inv f.asArrow) p
    have left : Function.LeftInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.hom_inv_id f.asArrow)
    have right : Function.RightInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.inv_hom_id f.asArrow)
    exact ⟨left.injective, right.surjective⟩
  · intro h
    exact (Equiv.ofBijective f h).toIso.isIso_hom

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_ToposInterop_ChartMaps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chart maps

If a geometric map is presented by a functor on charts, this
functor is continuous. Identify the induced direct image (by
evaluation on charts) and inverse image (mate).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace ToposInterop

variable {C₁ C₂ D₁ D₂ : Type*}
variable [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
variable {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁}
variable {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂}
variable (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂)
variable {F : C₁ ⥤ C₂} {G : D₁ ⥤ D₂}
variable (e : R₁ ⋙ F ≅ G ⋙ R₂)

def leftAdjointMap : F ⋙ L₂ ⟶ L₁ ⋙ G :=
  (mateEquiv a b).symm e.hom

lemma leftAdjointMap_adj {X : C₁} {Y : D₁} (f : L₁.obj X ⟶ Y) :
    (b.homEquiv (F.obj X) (G.obj Y)) ((leftAdjointMap a b e).app X ≫ G.map f) =
      F.map ((a.homEquiv X Y) f) ≫ e.hom.app Y := by
  rw [b.homEquiv_unit, a.homEquiv_unit, F.map_comp, R₂.map_comp,
    Category.assoc, show F.map (R₁.map f) ≫ e.hom.app Y =
      e.hom.app _ ≫ R₂.map (G.map f) from e.hom.naturality f,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ R₂.map (G.map f)) (unit_mateEquiv_symm a b e.hom X).symm

variable [F.Full] [F.Faithful] [G.IsEquivalence]

instance instIsIsoFunctorLeftAdjointMap : IsIso (leftAdjointMap a b e) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have H (Y : D₁) : Function.Bijective
      (fun f : G.obj (L₁.obj X) ⟶ G.obj Y => (leftAdjointMap a b e).app X ≫ f) := by
    have hf : Function.Bijective (F.map : (X ⟶ R₁.obj Y) → _) :=
      ⟨F.map_injective,F.map_surjective⟩
    have hg : Function.Bijective (G.map : (L₁.obj X ⟶ Y) → _) :=
      ⟨G.map_injective,G.map_surjective⟩
    rw [← hg.of_comp_iff, ← (b.homEquiv (F.obj X) (G.obj Y)).bijective.of_comp_iff']
    simp only [Function.comp_def, leftAdjointMap_adj]
    exact (e.app Y).homToEquiv.bijective.comp (hf.comp (a.homEquiv X Y).bijective)
  rw [isIso_iff_coyoneda_map_bijective]
  intro Y
  let i := G.objObjPreimageIso Y
  rw [← i.homToEquiv.bijective.of_comp_iff]
  change Function.Bijective (fun f => (leftAdjointMap a b e).app X ≫ f ≫ i.hom)
  simp only [← Category.assoc]
  exact i.homToEquiv.bijective.comp (H _)

def leftAdjointComparison : F ⋙ L₂ ≅ L₁ ⋙ G :=
  asIso (leftAdjointMap a b e)

end ToposInterop

namespace Geom

open scoped ToposInterop
open Opposite

universe u v w

variable {S : Site.{u}} {T : Site.{v}}

namespace Models

variable {f : Geom S T} {F : T.Obj ⥤ S.Obj}
variable (m : Models f F)
variable {A : S.pt → Type*} {a : Sheets A}

def eval (U : T.Obj) (s : (f.pushSheets a).Sec U) : a.Sec (F.obj U) :=
  (f.fromPushSec s).comp (m.sec U)

lemma bijective_eval (U : T.Obj) : Function.Bijective (m.eval (a := a) U) := by
  constructor
  · intro s t e
    rw [← f.pushSec_fromPushSec s, ← f.pushSec_fromPushSec t]
    congr 1
    ext p x
    obtain ⟨x,rfl⟩ := (m.bijective U p).surjective x
    exact congrArg (fun v : a.Sec (F.obj U) => v p x) e
  · intro s
    let e p := Equiv.ofBijective _ (m.bijective U p)
    let t : (f.over U).Hom (S.chart (F.obj U)) :=
      ⟨fun p => (e p).symm,
       fun _ _ h => (m.sec U).map.reflect (fun p => (m.bijective U p).injective)
         (h.congr fun p _ => ((e p).apply_symm_apply _).symm)⟩
    refine ⟨f.pushSec (s.comp t), ?_⟩
    ext p x
    exact congrArg (s p) ((e p).symm_apply_apply x)

end Models
end Geom
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_RingSh_DirectImage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing ringed geometric morphisms and direct/inverse images

For `f : Geom X Y` with `φ : RingSh.Map f S R` (a morphism of ringed
(pointed) topoi) we have an adjunction between modules.
The `RingSh.Map` datum is equivalently the usual morphism into the
direct image ring.

If `f` is presented by a functor on chart categories (`Geom.Models`),
we have a corresponding morphism of Mathlib sheaves of rings
(`RingSh.Realization.Compatible`, `mapHom`; bijective correspondence
in a stable universe range). We identify pushforward and pullback of
modules with Mathlib's, compatibly with adjunction (`pushIso`, `pullIso`).
In particular:

* For a `ModSh.Map`, we have `pushArrow` the corresponding Mathlib
  module morphism to the pushforward; it is defined by the formula
  on sections one expects from the given stalk maps.
  This correspondence is bijective.
* We also have `pullArrow`, the adjoint Mathlib morphism.
* `IsPush` iff `pushArrow` an iso; `IsBC` iff `pullArrow` an iso.

The comparison results have natural stable universe constraints; when
working across several site/coefficients universes, the precise levels
may need to be given explicitly. `pullIso` etc take a right-adjointness
instance as required by the statement (Mathlib's pullback construction);
this is available by `Compatible.isRightAdjoint`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite
open scoped RingSh.Realization

universe x y z a b v w

variable {X : Site.{x}} {Y : Site.{y}} {f : Geom X Y}
variable {R : RingSh.{x, a} X} {S : RingSh.{y, b} Y}

namespace RingSh.Map

variable (φ : RingSh.Map f S R)

def pullPushHom (N : ModSh S) (M : ModSh R) :
    (φ.pullMod N).Hom M ≃ N.Hom (φ.pushMod M) :=
  ((φ.isBC_unitMod N).homEquiv M).trans ((φ.isPush_counitMod M).homEquiv N).symm

variable {N N' : ModSh S} {M M' : ModSh R}

lemma counitMod_pullPushHom (u : (φ.pullMod N).Hom M) (p : X.pt) (z : N (f p)) :
    φ.counitMod M p (φ.pullPushHom N M u (f p) z) = u p (φ.unitMod N p z) :=
  ((φ.unitMod N).postcomp u).counitMod_transpose p z

lemma pullPushHom_symm_unitMod (u : N.Hom (φ.pushMod M)) (p : X.pt) (z : N (f p)) :
    (φ.pullPushHom N M).symm u p (φ.unitMod N p z) = φ.counitMod M p (u (f p) z) :=
  ((φ.counitMod M).precomp u).fromPull_unitMod p z

lemma pullPushHom_comp_right (u : (φ.pullMod N).Hom M) (v : M.Hom M') :
    φ.pullPushHom N M' (v.comp u) = (φ.pushHom v).comp (φ.pullPushHom N M u) :=
  (φ.isPush_counitMod M').ext_hom (by simp [counitMod_pullPushHom, counitMod_pushHom])

lemma pullPushHom_symm_comp (u : N'.Hom N) (v : N.Hom (φ.pushMod M)) :
    (φ.pullPushHom N' M).symm (v.comp u) = ((φ.pullPushHom N M).symm v).comp (φ.pullHom u) :=
  (φ.isBC_unitMod N').ext_hom (by simp [pullPushHom_symm_unitMod, pullHom_unitMod])

/-- The adjunction for a morphism of ringed (pointed) toposes. -/
def modAdjunction :
    (φ.pullFunctor : ModSh.{y, b, max x y a v} S ⥤ _) ⊣ φ.pushFunctor :=
  Adjunction.mkOfHomEquiv {
    homEquiv := φ.pullPushHom
    homEquiv_naturality_left_symm := φ.pullPushHom_symm_comp
    homEquiv_naturality_right := φ.pullPushHom_comp_right }

lemma modAdjunction_homEquiv (N : ModSh.{y, b, max x y a v} S) (M : ModSh R) :
    (modAdjunction.{x, y, a, b, v} φ).homEquiv N M = φ.pullPushHom N M :=
  by rw [modAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

lemma pullPushHom_fromPull (u : ModSh.Map φ N M) :
    φ.pullPushHom N M u.fromPull = u.transpose :=
  (φ.isPush_counitMod M).ext_hom
    (by simp [counitMod_pullPushHom, u.fromPull_unitMod, u.counitMod_transpose])

end RingSh.Map

variable {J : GrothendieckTopology X.Obj} {K : GrothendieckTopology Y.Obj}
variable {R' : Sheaf J RingCat.{z}} {S' : Sheaf K RingCat.{z}}
variable {F : Y.Obj ⥤ X.Obj} [F.IsContinuous K J]

namespace RingSh.Realization

variable (e : Realization R R') (d : Realization S S') (m : f.Models F)
variable (φ : RingSh.Map f S R)

variable (φ' : S' ⟶ (F.sheafPushforwardContinuous RingCat K J).obj R')

/-! ## Pushforward and pullback of modules -/

variable {e d m φ φ'}

namespace Compatible

variable (h : Compatible e d m φ φ')
variable {N : ModSh.{y, b, max x y w} S} {M : ModSh.{x, a, max x y w} R}

def pushArrow (u : ModSh.Map φ N M) :
    d.modFunctor.obj N ⟶ (SheafOfModules.pushforward φ').obj (e.modFunctor.obj M) :=
  homMk (fun U => (u.sec (m.sec U)).toAddMonoidHom)
    (by
      intro U V i s
      change N.Sec U at s
      change u.sec _ (s.res i) = (u.sec _ s).res (F.map i)
      ext
      simp only [Sheets.Hom.res_app, ModSh.Map.sec_apply, m.natural])
    (by
      intro U r s
      change N.Sec U at s
      change u.sec (m.sec U) (d.app U r • s) =
        e.app _ (φ'.hom.app (op U) r) • u.sec (m.sec U) s
      rw [LinearMap.map_smulₛₗ, h U r])

def pushIsoApp (M : ModSh.{x, a, max x y w} R) :
    d.modFunctor.obj (φ.pushMod M) ≅
      (SheafOfModules.pushforward φ').obj (e.modFunctor.obj M) :=
  let v := pushArrow.{x, y, z, a, b, w} h (φ.counitMod M)
  have : IsIso v := (isIso_iff_bijective v).mpr (fun U => m.bijective_eval (a := M.sheets) U)
  asIso v

/-- Pushforward comparison. -/
def pushIso :
    (φ.pushFunctor : ModSh.{x, a, max x y w} R ⥤ _) ⋙ d.modFunctor ≅
      e.modFunctor ⋙ SheafOfModules.pushforward φ' :=
  NatIso.ofComponents (pushIsoApp.{x, y, z, a, b, w} h) (by
    intro M M' v
    ext U s
    exact Sheets.Hom.ext <| funext fun p => funext fun i =>
      φ.counitMod_pushHom v p ((show (φ.pushMod M).Sec U.unop from s)
        (f p) (m.sec _ p i)))

lemma pushArrow_eq (u : ModSh.Map φ N M) :
    pushArrow.{x, y, z, a, b, w} h u =
      d.modFunctor.map u.transpose ≫ (pushIsoApp.{x, y, z, a, b, w} h M).hom := by
  ext U s
  exact Sheets.Hom.ext <| funext fun p => funext fun i =>
    (u.counitMod_transpose p ((show N.Sec U.unop from s) (f p) (m.sec _ p i))).symm

variable [(SheafOfModules.pushforward.{max x y a w} φ').IsRightAdjoint]
variable {N : ModSh.{y, b, max x y a w} S} {M : ModSh.{x, a, max x y a w} R}

/-- Pullback comparison (the mate of pushforward comparison). -/
def pullIso :
    (d.modFunctor : ModSh.{y, b, max x y a w} S ⥤ _) ⋙ SheafOfModules.pullback φ' ≅
      φ.pullFunctor ⋙ e.modFunctor :=
  have : (e.modFunctor : ModSh.{x, a, max x y a w} R ⥤ _).IsEquivalence :=
    (modEquivalence.{x, max y a w} e).isEquivalence_functor
  ToposInterop.leftAdjointComparison (Map.modAdjunction.{x, y, a, b, w} φ)
    (SheafOfModules.pullbackPushforwardAdjunction φ')
    (pushIso.{x, y, z, a, b, max a w} h)

def pullArrow (u : ModSh.Map φ N M) :
    (SheafOfModules.pullback φ').obj (d.modFunctor.obj N) ⟶ e.modFunctor.obj M :=
  ((SheafOfModules.pullbackPushforwardAdjunction φ').homEquiv _ _).symm
    (pushArrow.{x, y, z, a, b, max a w} h u)

def pullIsoApp (N : ModSh.{y, b, max x y a w} S) :
    (SheafOfModules.pullback φ').obj (d.modFunctor.obj N) ≅ e.modFunctor.obj (φ.pullMod N) :=
  (pullIso.{x, y, z, a, b, w} h).app N

lemma pullArrow_eq (u : ModSh.Map φ N M) :
    pullArrow.{x, y, z, a, b, w} h u =
      (pullIsoApp.{x, y, z, a, b, w} h N).hom ≫ e.modFunctor.map u.fromPull := by
  apply ((SheafOfModules.pullbackPushforwardAdjunction φ').homEquiv _ _).injective
  rw [pullArrow, _root_.Equiv.apply_symm_apply]
  have eq := ToposInterop.leftAdjointMap_adj (Map.modAdjunction.{x, y, a, b, w} φ)
    (SheafOfModules.pullbackPushforwardAdjunction φ')
    (pushIso.{x, y, z, a, b, max a w} h)
    (X := N) (Y := M) u.fromPull
  have eh : ((Map.modAdjunction.{x, y, a, b, w} φ).homEquiv N M) u.fromPull = u.transpose := by
    rw [Map.modAdjunction_homEquiv.{x, y, a, b, w}]
    exact φ.pullPushHom_fromPull u
  rw [eh] at eq
  rw [pushArrow_eq.{x, y, z, a, b, max a w}]
  exact eq.symm

lemma isIso_pullArrow (u : ModSh.Map φ N M) :
    IsIso (pullArrow.{x, y, z, a, b, w} h u) ↔ u.IsBC := by
  rw [pullArrow_eq.{x, y, z, a, b, w}, isIso_comp_left_iff, isIso_iff_of_reflects_iso,
      u.isBC_iff_bijective_fromPull]
  exact ModSh.isIso_iff_bijective _

end Compatible

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_RingSh_SchemeModules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

variable {X Y Z : Scheme.{0}}
local instance instIsRightAdjointSheafOfModulesOpensCarrierCarrierCommRingCatRingCatSheafPushforwardToRingCatSheafHom_solutions (f : X ⟶ Y) : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint


namespace OAI.NumberTheory.Transcendence.ModSh.Map

open Scheme.Modules

variable {f : X ⟶ Y} {g : Y ⟶ Z}
  {M M' : ModSh.{0, 0, 0} X.𝒪} {N N' : ModSh.{0, 0, 0} Y.𝒪} {P : ModSh.{0, 0, 0} Z.𝒪}
  (u : Map f.map𝒪 N M) (v : Map g.map𝒪 P N)

def schemePushArrow :
    Y.modFunctor.obj N ⟶ (pushforward f).obj (X.modFunctor.obj M) :=
  f.map𝒪_compatible.pushArrow u

def schemePullArrow :
    (pullback f).obj (Y.modFunctor.obj N) ⟶ X.modFunctor.obj M :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm u.schemePushArrow

lemma homEquiv_schemePullArrow :
    (pullbackPushforwardAdjunction f).homEquiv _ _ u.schemePullArrow = u.schemePushArrow :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply _

lemma isIso_schemePullArrow : IsIso u.schemePullArrow ↔ u.IsBC :=
  f.map𝒪_compatible.isIso_pullArrow u

end OAI.NumberTheory.Transcendence.ModSh.Map
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Comparison_LineBundles
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Meaning of the Line representation

Explicit Mathlib comparison, to facilitate audit of the headline statements.

A line is interpreted as a sheaf of modules (`X.Modules` in Mathlib), with each stalk
identified with a copy of the stalk of the structure sheaf as module
(by a different basis at each point). This uses `modFunctor` from Transcendence,
part of a categorical equivalence.

The bridge below spells out:

* These are invertible sheaves, i.e. locally isomorphic to the structure sheaf
  (using restrictions to opens as over-sites), and this is exhaustive up to iso.
* Isomorphism is what it should be.
* A raw section is regular iff it corresponds to a section.
* 1, tensor product and pullback.

In particular, all invertible sheaves are covered. There is no need to rely
on particular presentations of line bundles by e.g. divisors or
linear combinations of embeddings.
-/

section
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

namespace Bridge

abbrev presheaf (M : X.Modules) :
    PresheafOfModules.{0} (X.presheaf ⋙ forget₂ _ RingCat) := M.val

open MonoidalCategory in
def tensor (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (presheaf M ⊗ presheaf N :)

end Bridge

open Bridge

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_ModSh_TensorOperations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_scalar _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Identification of algebraic operations

On modules on a concrete site:

* Bilinear operations, multilinear operations (finite arity)
  and alternating operations are equivalently such operations
  on sections on charts.
* The tensor product represents bilinear operations on sections;
  the exterior power represents alternating operations on sections.
  So these are the ordinary tensor product and exterior power of
  module sheaves (`ModSh.tensorUniversal`, `ModSh.exteriorUniversal`).
* The tensor product is canonically the sheafification of Mathlib's
  tensor product of presheaves (`RingSh.Realization.tensorComparison`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

universe u v

variable {X : Site.{u}}

namespace ModSh

variable {R : RingSh X}

/-- Bilinear operations on sections. -/
@[ext]
structure SecPairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  app (U : X.Obj) : M.Sec U →ₗ[R.Sec U] N.Sec U →ₗ[R.Sec U] P.Sec U
  naturality {U V : X.Obj} (i : V ⟶ U) s t :
    app V (s.res i) (t.res i) = (app U s t).res i

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

def Pairing.toSecPairing (f : M.Pairing N P) : M.SecPairing N P :=
  ⟨f.sec, fun _ _ _ => rfl⟩

lemma Pairing.bijective_toSecPairing :
    Function.Bijective (toSecPairing : M.Pairing N P → _) := by
  constructor
  · intro f g h
    ext p x y
    obtain ⟨U, i, s, t, rfl, rfl⟩ := M.sheets.exists_sec₂ N.sheets x y
    exact congrArg (fun a => a.app U s t p i) h
  · intro f
    obtain ⟨g, hg, eq⟩ := Sheets.exists_op (fun U s t => f.app U s t) (fun _ _ => f.naturality)
    refine ⟨⟨fun p => LinearMap.mk₂ (R p) (g p) ?_ ?_ ?_ ?_, hg⟩, ?_⟩
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := M.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p ((s + t) p i) _ = _
      rw [eq, eq, eq, map_add]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p ((s • t) p i) _ = _
      rw [eq, eq, map_smul]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := M.sheets.exists_sec₃ N.sheets N.sheets x y z
      change g p _ ((t + u) p i) = _
      rw [eq, eq, eq, map_add]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p _ ((s • u) p i) = _
      rw [eq, eq, map_smul]
      rfl
    · ext; exact eq ..

variable (M N P)

/-- Tensor product represents bilinear operations on sections. -/
def tensorUniversal : (M.tensor N).Hom P ≃ M.SecPairing N P :=
  _root_.Equiv.trans ⟨Hom.curry, Pairing.lift, Hom.lift_curry, Pairing.curry_lift⟩
    (_root_.Equiv.ofBijective _ Pairing.bijective_toSecPairing)

variable {M N P}

variable {ι : Type*}

/-- Multilinear operations on sections. -/
@[ext]
structure SecMulti (M : ι → ModSh R) (N : ModSh R) where
  app (U : X.Obj) : MultilinearMap (R.Sec U) (fun i => (M i).Sec U) (N.Sec U)
  naturality {U V : X.Obj} (i : V ⟶ U) (s : ∀ j, (M j).Sec U) :
    app V (fun j => (s j).res i) = (app U s).res i

/-- Alternating operations on sections. -/
@[ext]
structure SecAlt (M : ModSh R) (N : ModSh R) (ι : Type*) where
  app (U : X.Obj) : M.Sec U [⋀^ι]→ₗ[R.Sec U] N.Sec U
  naturality {U V : X.Obj} (i : V ⟶ U) (s : ι → M.Sec U) :
    app V (fun j => (s j).res i) = (app U s).res i

variable [Finite ι]

def Alt.toSecAlt (f : Alt M N ι) : SecAlt M N ι :=
  ⟨f.sec, fun _ _ => rfl⟩

end ModSh

namespace RingSh.Realization

open Opposite MonoidalCategory

/-! ## Tensor comparison -/

section MathlibTensor

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
variable (M N : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))

def presheafTMul (U : Cᵒᵖ) :
    M.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U]
    N.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U] (M ⊗ N).obj U :=
  TensorProduct.mk _ _ _

lemma presheafTMul_naturality {U V : Cᵒᵖ} (i : U ⟶ V) (m : M.obj U) (n : N.obj U) :
    (M ⊗ N).restrictₛₗ i (presheafTMul M N U m n) =
      presheafTMul M N V (M.restrictₛₗ i m) (N.restrictₛₗ i n) :=
  PresheafOfModules.Monoidal.tensorObj_map_tmul i m n

variable {M N} {M' N' P : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)}

lemma presheafTMul_ext {f g : M ⊗ N ⟶ P}
    (h : ∀ U m n, f.app U (presheafTMul M N U m n) = g.app U (presheafTMul M N U m n)) :
    f = g :=
  PresheafOfModules.hom_ext fun U => ModuleCat.MonoidalCategory.tensor_ext (h U)

lemma exists_tensor_app
    (φ : ∀ U, M.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U]
      N.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U] P.obj U)
    (h : ∀ ⦃U V⦄ (i : U ⟶ V) m n,
      φ V (M.restrictₛₗ i m) (N.restrictₛₗ i n) = P.restrictₛₗ i (φ U m n)) :
    ∃ f : M ⊗ N ⟶ P, ∀ U m n, f.app U (presheafTMul M N U m n) = φ U m n := by
  let g (U) : (M ⊗ N).obj U ⟶ P.obj U := ModuleCat.ofHom (TensorProduct.lift (φ U))
  have e U m n : g U (presheafTMul M N U m n) = φ U m n := TensorProduct.lift.tmul m n
  refine ⟨{ app := g, naturality := ?_ }, e⟩
  intro U V i
  refine ModuleCat.MonoidalCategory.tensor_ext (fun m n => ?_)
  change g V ((M ⊗ N).restrictₛₗ i (presheafTMul M N U m n)) =
    P.restrictₛₗ i (g U (presheafTMul M N U m n))
  rw [presheafTMul_naturality, e, e, h]

end MathlibTensor

variable {J : GrothendieckTopology X.Obj}
variable {R : RingSh.{u, v} X} {R' : Sheaf J CommRingCat.{max u v}}

abbrev asRingSheaf (R' : Sheaf J CommRingCat.{max u v}) : Sheaf J RingCat :=
  (sheafCompose _ (forget₂ _ RingCat)).obj R'

variable (e : Realization R (asRingSheaf R')) (M N : ModSh.{u, v, max u v} R)

abbrev presheafModFunctor :
    ModSh.{u, v, max u v} R ⥤ PresheafOfModules (R'.obj ⋙ forget₂ _ RingCat) :=
  e.modFunctor ⋙ SheafOfModules.forget _

abbrev presheafTensor := e.presheafModFunctor.obj M ⊗ e.presheafModFunctor.obj N

def secTMul (U : X.Obj) :
    M.Sec U → N.Sec U → (e.presheafTensor M N).obj (op U) :=
  fun s t => presheafTMul _ _ (op U) s t

variable {M N} {P : ModSh.{u, v, max u v} R}

def secPairing (f : e.presheafTensor M N ⟶ e.presheafModFunctor.obj P) :
    M.SecPairing N P where
  app U := by
    let g := LinearMap.compr₂
      (presheafTMul (e.presheafModFunctor.obj M) (e.presheafModFunctor.obj N) (op U))
      (f.app (op U)).hom
    exact LinearMap.mk₂ _ (fun x y => g x y)
      (fun x y z => g.map_add₂ x y z)
      (fun r x y => by
        obtain ⟨r, rfl⟩ := (e.app U).surjective r
        exact g.map_smul₂ r x y)
      (fun x y z => (g x).map_add y z)
      (fun r x y => by
        obtain ⟨r, rfl⟩ := (e.app U).surjective r
        exact (g x).map_smul r y)
  naturality {U V} i s t := by
    have eq := PresheafOfModules.naturality_apply f i.op (e.secTMul M N U s t)
    exact (congrArg (f.app (op V))
      (presheafTMul_naturality (e.presheafModFunctor.obj M) (e.presheafModFunctor.obj N) i.op s t).symm).trans eq

lemma bijective_secPairing :
    Function.Bijective (e.secPairing (M := M) (N := N) (P := P)) := by
  constructor
  · intro f g h
    exact presheafTMul_ext fun U m n => congrArg (fun a => a.app U.unop m n) h
  · intro g
    obtain ⟨f, h⟩ := exists_tensor_app
      (M := e.presheafModFunctor.obj M)
      (N := e.presheafModFunctor.obj N)
      (P := e.presheafModFunctor.obj P)
      (fun U => LinearMap.mk₂ _ (fun m n => g.app U.unop m n)
        (fun x y z => (g.app U.unop).map_add₂ x y z)
        (fun r x y => (g.app U.unop).map_smul₂ (e.app _ r) x y)
        (fun x y z => (g.app U.unop x).map_add y z)
        (fun r x y => (g.app U.unop x).map_smul (e.app _ r) y))
      (fun _ _ i m n => g.naturality i.unop m n)
    exact ⟨f, ModSh.SecPairing.ext (funext fun U =>
      LinearMap.ext fun s => LinearMap.ext fun t => h (op U) s t)⟩

variable (M N)

def tensorArrow : e.presheafTensor M N ⟶ e.presheafModFunctor.obj (M.tensor N) :=
  (e.bijective_secPairing.surjective (M.tmul N).toSecPairing).choose

lemma tensorArrow_tmul (U : X.Obj) (s : M.Sec U) (t : N.Sec U) :
    (e.tensorArrow M N).app (op U) (e.secTMul M N U s t) =
      ((M.tmul N).sec U s t : (M.tensor N).Sec U) :=
  congrArg (fun a => a.app U s t)
    (e.bijective_secPairing.surjective (M.tmul N).toSecPairing).choose_spec

lemma bijective_comp_tensorArrow :
    Function.Bijective (fun f : (M.tensor N).Hom P =>
      e.tensorArrow M N ≫ e.presheafModFunctor.map f) := by
  have h (f : (M.tensor N).Hom P) :
      e.secPairing (e.tensorArrow M N ≫ e.presheafModFunctor.map f) =
      M.tensorUniversal N P f := by
    refine ModSh.SecPairing.ext (funext fun U =>
      LinearMap.ext fun s => LinearMap.ext fun t => ?_)
    exact congrArg (f.sec U) (e.tensorArrow_tmul M N U s t)
  rw [← Function.Bijective.of_comp_iff' e.bijective_secPairing]
  change Function.Bijective (fun f : (M.tensor N).Hom P =>
    e.secPairing (e.tensorArrow M N ≫ e.presheafModFunctor.map f))
  simp_rw [h]
  exact (M.tensorUniversal N P).bijective

variable {M N} {M' N' : ModSh.{u, v, max u v} R}

variable (M N)

lemma isIso_adj_equivalence {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : E ⥤ D) [F.IsEquivalence] {L : C ⥤ D} {G : D ⥤ C} (a : L ⊣ G)
    {c : C} {m : E} (f : c ⟶ G.obj (F.obj m))
    (h : ∀ n, Function.Bijective (fun g : m ⟶ n => f ≫ G.map (F.map g))) :
    IsIso ((a.homEquiv _ _).symm f) := by
  let x := (a.homEquiv _ _).symm f
  have he (n : E) : Function.Bijective (fun g : F.obj m ⟶ F.obj n => x ≫ g) := by
    apply (Function.Bijective.of_comp_iff _ (show Function.Bijective
      (F.map : (m ⟶ n) → _) from ⟨F.map_injective, F.map_surjective⟩)).mp
    apply ((a.homEquiv c (F.obj n)).bijective.of_comp_iff' _).mp
    simpa only [Function.comp_def, x, a.homEquiv_naturality_right,
      _root_.Equiv.apply_symm_apply] using h n
  obtain ⟨n, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage F (L.obj c)
  obtain ⟨g, hg⟩ := (he n).surjective j.inv
  dsimp only at hg
  change IsIso x
  have hx : x ≫ g ≫ j.hom = 𝟙 _ := by rw [← Category.assoc, hg];simp
  exact ⟨g ≫ j.hom, hx, (he m).injective (by simp [← Category.assoc, hg])⟩

section

open scoped ToposInterop

def modSheafify (R' : Sheaf J CommRingCat.{max u v}) :
    PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat) ⥤
      SheafOfModules (asRingSheaf R') :=
  PresheafOfModules.sheafification (R₀ := (asRingSheaf R').obj) (𝟙 (asRingSheaf R').obj)

def sheafifyAdj (S : Sheaf J RingCat.{max u v}) :
    PresheafOfModules.sheafification.{max u v} (𝟙 S.obj) ⊣ SheafOfModules.forget S :=
  PresheafOfModules.sheafificationAdjunction.{max u v} (𝟙 S.obj)

def modSheafifyAdj (R' : Sheaf J CommRingCat.{max u v}) :
    modSheafify R' ⊣ (SheafOfModules.forget (asRingSheaf R') :
      _ ⥤ PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat)) :=
  sheafifyAdj _

end

variable {L : PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat) ⥤
    SheafOfModules (asRingSheaf R')}
  (a : L ⊣ SheafOfModules.forget (asRingSheaf R'))

def tensorCompare :
    L.obj (e.presheafTensor M N) ⟶
    e.modFunctor.obj (M.tensor N) :=
  (a.homEquiv _ _).symm (e.tensorArrow M N)

instance instIsIsoSheafOfModulesObjAsRingSheafTensorCompare : IsIso (e.tensorCompare M N a) :=
  isIso_adj_equivalence e.modFunctor a (m := M.tensor N) (e.tensorArrow M N)
    (fun _ => e.bijective_comp_tensorArrow M N)

/-- Comparison with the sheafification of the Mathlib presheaf tensor product.
Use e.g. `modSheafifyAdj` as adjunction, the one in Mathlib for identity change
of rings. `tensorCompare_adj` and `tensorArrow_tmul` say that pure tensors on the
presheaf side go to pure tensors on the concrete side.
-/
def tensorComparison :
    L.obj (e.presheafTensor M N) ≅
    e.modFunctor.obj (M.tensor N) :=
  asIso (e.tensorCompare M N a)

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_RingSh_Restriction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison for restriction to opens

For a ring sheaf comparison `e : Realization R R'` on a topological
space and an open subset `U`, `e.overEquivalence U` compares concrete
modules on the subspace with Mathlib sheaves of modules on the slice
site. Compatible with restriction and unit object.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Opposite

universe v w

variable {X : Type} [TopologicalSpace X]

namespace TopSite

/-- Image along the open inclusion. -/
abbrev includeOpens (U : Opens X) : Opens (↥U) ⥤ Opens X :=
  (Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.functor

variable (U : Opens X) (V : Opens U)

lemma includeOpens_le : (includeOpens U).obj V ≤ U := by
  rintro _ ⟨x, -, rfl⟩
  exact x.property

lemma mem_includeOpens (x : U) : (x : X) ∈ (includeOpens U).obj V ↔ x ∈ V :=
  Subtype.val_injective.mem_set_image

lemma mem_of_includeOpens {x : X} (hx : x ∈ (includeOpens U).obj V) :
    (⟨x, includeOpens_le U V hx⟩ : U) ∈ V :=
  (mem_includeOpens _ _ _).mp hx

end TopSite

open TopSite

namespace Sheets

variable {A : X → Type*}

/-- Sections of a restriction. -/
def secInclude (a : TopSheets A) (U : Opens X) (V : Opens U) :
    a.Sec ((includeOpens U).obj V) ≃ (a.onSet U).Sec V where
  toFun s :=
    (s.pullOpen (TopSite.val U)).res (homOfLE (fun x => (mem_includeOpens _ _ x).mpr))
  invFun t := mkSec _ (fun x hx =>
    t ⟨x, includeOpens_le U V hx.down⟩ ⟨mem_of_includeOpens _ _ hx.down⟩) (by
      apply good_of_pull (TopSite.val U)
      · intro W hW ho
        have e : Subtype.val '' ((TopSite.val U) ⁻¹' W) = W :=
          Set.image_preimage_eq_of_subset
            (by rw [Subtype.range_coe]; exact hW.trans (includeOpens_le U V))
        exact e ▸ U.isOpen.isOpenMap_subtype_val _ ho
      · exact t.good.res (homOfLE (fun x => (mem_includeOpens _ _ x).mp)))
  left_inv _ := rfl
  right_inv _ := rfl

end Sheets

namespace RingSh.Realization

variable {R : RingSh.{0, v} (TopSite X)} {R' : Sheaf (Opens.grothendieckTopology X) RingCat}
variable (e : Realization R R')

/-- Comparing the restrictions to an open. -/
def restrict (U : Opens X) :
    Realization (R.onSet U) ((Opens.sheafRestrict (X := TopCat.of X) U).obj R') where
  topology_eq := TopSite.topology_eq _
  app V :=
    (e.app ((includeOpens U).obj V)).trans
      { toEquiv := R.sheets.secInclude U V
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
  naturality {_ W} i x :=
    congrArg (R.sheets.secInclude U W)
      (e.naturality ((includeOpens U).map i) x)

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_QC_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison of quasi-coherent sheaves and vector bundles

For the equivalence `RingSh.Realization.modEquivalence`, we show compatibility
with the predicates QC, FT, FP, VB: the first three correspond exactly to
Mathlib's quasi-coherence, finite-type and finite-presentation conditions;
VB corresponds to finite presentation plus local freeness.

See the `qc_iff`, `ft_iff`, `fp_iff`, `vb_iff` lemmas in namespace `QC.Bridge`.
They take an arbitrary identification, so can also be used for modules
constructed by the inverse functor, with `i` the counit.

We spell out the specialization to the equivalence for a scheme.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory Limits SheafOfModules

namespace QC.Bridge

universe u
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0, u} (TopSite X)}
variable {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
variable (e : RingSh.Realization R R')
variable {M : ModSh.{0, u, u} R} {M' : SheafOfModules.{u} R'} (i : e.modFunctor.obj M ≅ M')

-- sheafification at universe u
open scoped ToposInterop

variable (U : Opens X) (I J : Type u)

lemma freeOn_iso_iff :
    M.FreeOn U I ↔ Nonempty (((R.free I).onSet U) ≅ M.onSet U) := by
  constructor
  · rintro ⟨g, hg, s⟩
    exact ⟨(ModSh.Equiv.ofBijective hg.onSet (fun x => s _ x.2)).toIso⟩
  · rintro ⟨g⟩
    obtain ⟨f, hf, a⟩ := ModSh.Hom.exists_extend g.hom U.isOpen
    refine ⟨f, hf, fun x hx => (funext (a ⟨x, hx⟩)).symm ▸ ?_⟩
    exact (ModSh.isIso_iff_bijective g.hom).mp g.isIso_hom ⟨x, hx⟩

end QC.Bridge
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_InvertibleSheaves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Realizing `X.Line` as mathlib invertible sheaves

We collect bridges here, as a convenience for checking statement meaning.
`realize` associates a mathlib `X.Modules` object (sheaf of modules for the
structure sheaf) to the line bundle model `X.Line`. In particular:

* The modules realizable this way, up to isomorphism, are exactly the
  invertible sheaves (*i.e.*, locally isomorphic to the unit).
* The notion of isomorphism is the expected one.
* Pullback/product correspond to pullback/tensor.
* Raw regular sections correspond to global sections; evaluation at each
  point corresponds to taking the germ.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry.Line

variable {X Y : Scheme.{0}}

/-- Realization in mathlib sheaves of modules. -/
def realize (L : X.Line) : X.Modules := X.modFunctor.obj L.toMod

end OAI.NumberTheory.Vojta.Geometry.Line
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_GenericPointInequality
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height inequality at a generic point

Each local cost records one logarithmic term per place of the internal
number field. At a place above a fixed rational place, `trim` discards
bounded errors. At a moving place it leaves each term unchanged.

`FrameCost` compares local heights with a frame of the line bundle.
`ContactCost` bounds the contribution of places centered in the divisor.
The height and contact tests produce costs satisfying these conditions.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Geometry

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
  {X : Scheme.{0}}

/-- Matches the log of a local frame, after trimming. -/
def FrameCost (x : X.pt (M.ty F)) (L : X.Line) (g : M.Cost F) : Prop :=
  ∀ (v : M.Place F) (z : X.pt v.O), z.map (algebraMap v.O (M.ty F)) = x →
    ∀ (u : X.Rawˣ), L.RegAt z.support u.val →
      v.trim (g v) = v.trim (M.logAbs (x.eval u) v)

/-- Height obtained by averaging local prices. -/
def AdelicPrice (x : X.pt (M.ty F)) (L : X.Line) (h : M.R) : Prop :=
  ∃ g : M.Cost F, M.mean g = h ∧ FrameCost x L g

end OAI.NumberTheory.EffectiveVojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_NumberFieldTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Number field theory: validation

Proof of the raw number field laws, as model events. Reuses in
particular:
* elementary place theory and absolute heights from
  `Transcendence.Arith`, with `Gauge.mean` on places the weighted sum;
* the ramification estimate in `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification`;
* `OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.ticks_fin` (value groups) and
  `OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.abs_log_sum` (height formula).
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

/-! ## Some of the facts before transfer -/

/-! ## Transfer -/

namespace ManySortedModel

open Transfer
open OAI.NumberTheory.Transcendence

universe u
variable {C : Type u}
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
theorem ec85619_8168_1_12.{ec_u} :
    ∀ (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)), (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1.{ec_u} C K ec_h0 ec_h1

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
theorem ec85619_8168_1_18.{ec_u} :
    ∀ (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)), (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1.{ec_u} C L ec_h2 ec_h3

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_78.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_79.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_80.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_81.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_82.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_83.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)) A :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_84.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) A :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_85.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) A :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_86.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) L → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) L → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) L

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_87.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C L B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) L → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_82.{ec_u} C K ec_h0 L ec_h2 ec_h4 L

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_88.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) K → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) K :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_77.{ec_u} C K ec_h0 L ec_h2 ec_h4 K

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_89.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C K B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) K → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_82.{ec_u} C K ec_h0 L ec_h2 ec_h4 K

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_90.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2 → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_9.{ec_u} C K (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_91.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C K K) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) K → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) K :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_89.{ec_u} C K ec_h0 L ec_h2 ec_h4 K

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_92.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C L L) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) L → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) L :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_87.{ec_u} C K ec_h0 L ec_h2 ec_h4 L

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_93.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_94.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_95.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_96.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C K (ec85619_8168_1_7.{ec_u} C K)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) K → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_7.{ec_u} C K) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_89.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_7.{ec_u} C K)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_97.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_79.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_98.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C K B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) K → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_93.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 K

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_99.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_81.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_100.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C L (ec85619_8168_1_8.{ec_u} C L)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) L → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_8.{ec_u} C L) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_87.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_8.{ec_u} C L)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_101.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2 → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_37.{ec_u} C L ec_h2 ec_h3 (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_102.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85619_8168_1_4.{ec_u} C K (ec85619_8168_1_7.{ec_u} C K)) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_4.{ec_u} C K (ec85619_8168_1_7.{ec_u} C K)) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_85.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_4.{ec_u} C K (ec85619_8168_1_7.{ec_u} C K))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_103.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85619_8168_1_2.{ec_u} C L (ec85619_8168_1_8.{ec_u} C L)) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_2.{ec_u} C L (ec85619_8168_1_8.{ec_u} C L)) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_85.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_2.{ec_u} C L (ec85619_8168_1_8.{ec_u} C L))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_104.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_105.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_106.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_107.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_93.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_108.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_93.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_109.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) K (ec85619_8168_1_46.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_74.{ec_u} C K ec_h0 L ec_h2 ec_h4 K (ec85619_8168_1_44.{ec_u} C K ec_h0 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_110.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_105.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_111.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_57.{ec_u} C K ec_h0 L ec_h2 ec_h4) K :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_61.{ec_u} C K ec_h0 L ec_h2 ec_h4 K (ec85619_8168_1_54.{ec_u} C K ec_h0 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_112.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_105.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_113.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_105.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_114.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) (ec85619_8168_1_46.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_74.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) (ec85619_8168_1_44.{ec_u} C K ec_h0 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_115.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1) (ec85619_8168_1_46.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_74.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1) (ec85619_8168_1_44.{ec_u} C K ec_h0 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_116.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) K :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_88.{ec_u} C K ec_h0 L ec_h2 ec_h4 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85619_8168_1_57.{ec_u} C K ec_h0 L ec_h2 ec_h4) K)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_117.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_84.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1) (ec85619_8168_1_67.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_118.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_78.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) (ec85619_8168_1_65.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_119.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) K :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_94.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) K)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_120.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) K :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_88.{ec_u} C K ec_h0 L ec_h2 ec_h4 (@ec85619_8168_1_62.{ec_u} C K ec_h0 L ec_h2 ec_h4 K K (ec85619_8168_1_54.{ec_u} C K ec_h0 L ec_h2 ec_h4))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_121.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_104.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_122.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_94.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) (@ec85619_8168_1_83.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) K (ec85619_8168_1_65.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_123.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_104.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1) (@ec85619_8168_1_75.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (ec85619_8168_1_16.{ec_u} C K ec_h0 ec_h1) (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) (ec85619_8168_1_67.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_124.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_94.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (@ec85619_8168_1_83.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) K (ec85619_8168_1_114.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_125.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_104.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (@ec85619_8168_1_75.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) (ec85619_8168_1_115.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_126.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@RingHom.instFunLike.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) f x

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_127.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_46.{ec_u} C K ec_h0 L ec_h2 ec_h4) K → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_46.{ec_u} C K ec_h0 L ec_h2 ec_h4) L :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_48.{ec_u} C K ec_h0 L ec_h2 ec_h4 K L (@ec85619_8168_1_48.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_6.{ec_u} C K L) (ec85619_8168_1_49.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_45.{ec_u} C K ec_h0 L ec_h2 ec_h4) ec85619_8168_1_25 (ec85619_8168_1_126.{ec_u} C K ec_h0 L ec_h2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85619_8168_1_46.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_44.{ec_u} C K ec_h0 L ec_h2 ec_h4)))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_128.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) K → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) L :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @ec85619_8168_1_89.{ec_u} C K ec_h0 L ec_h2 ec_h4 L (@ec85619_8168_1_82.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_6.{ec_u} C K L) (ec85619_8168_1_85.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_45.{ec_u} C K ec_h0 L ec_h2 ec_h4) ec85619_8168_1_25 (ec85619_8168_1_126.{ec_u} C K ec_h0 L ec_h2)) (@ec85619_8168_1_77.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (@ec85619_8168_1_62.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) K (ec85619_8168_1_109.{ec_u} C K ec_h0 L ec_h2 ec_h4))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_129.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) L :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_128.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_116.{ec_u} C K ec_h0 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_130.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85619_8168_1_73.{ec_u} C K ec_h0 L ec_h2 ec_h4) L :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_128.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_120.{ec_u} C K ec_h0 L ec_h2 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_131.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85619_8168_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_41.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_55.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_127.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_52.{ec_u} C K ec_h0 L ec_h2 ec_h4 ec85619_8168_1_29 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@AddMonoidWithOne.toOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))))))) (ec85619_8168_1_56.{ec_u} C K ec_h0 L ec_h2 ec_h4 ec85619_8168_1_29 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@AddMonoidWithOne.toOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_132.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85619_8168_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_41.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_55.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_127.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_52.{ec_u} C K ec_h0 L ec_h2 ec_h4 ec85619_8168_1_23 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))))))) (ec85619_8168_1_56.{ec_u} C K ec_h0 L ec_h2 ec_h4 ec85619_8168_1_23 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_133.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85619_8168_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_41.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_66.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85619_8168_1_81.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_17.{ec_u} C K ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85619_8168_1_80.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_33.{ec_u} C K ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)) ec85619_8168_1_20 fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.prime (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K x) (ec_h0 x) (ec_h1 x)) (@ec85619_8168_1_99.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_17.{ec_u} C K ec_h0 ec_h1) (@ec85619_8168_1_81.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_42.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3) (ec85619_8168_1_80.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_72.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) ec85619_8168_1_22 (ec85619_8168_1_47.{ec_u} C K ec_h0 L ec_h2)) (@ec85619_8168_1_78.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_114.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4))) (ec85619_8168_1_118.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4))) (@ec85619_8168_1_99.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85619_8168_1_80.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_34.{ec_u} C L ec_h2 ec_h3 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)) ec85619_8168_1_20 fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.prime (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L x) (ec_h2 x) (ec_h3 x)) (ec85619_8168_1_118.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_134.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85619_8168_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_41.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_63.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85619_8168_1_79.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (ec85619_8168_1_14.{ec_u} C L ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85619_8168_1_76.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (ec85619_8168_1_36.{ec_u} C L ec_h2 ec_h3 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) ec85619_8168_1_27 fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mean (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L x) (ec_h2 x) (ec_h3 x)) (@ec85619_8168_1_97.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (ec85619_8168_1_14.{ec_u} C L ec_h2 ec_h3) (@ec85619_8168_1_79.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_43.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3) (ec85619_8168_1_76.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (ec85619_8168_1_69.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) ec85619_8168_1_30 (ec85619_8168_1_58.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3)) (@ec85619_8168_1_84.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_115.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4))) (ec85619_8168_1_117.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4))) (@ec85619_8168_1_97.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85619_8168_1_76.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (ec85619_8168_1_35.{ec_u} C K ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) ec85619_8168_1_27 fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mean (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K x) (ec_h0 x) (ec_h1 x)) (ec85619_8168_1_117.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_135.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85619_8168_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_41.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_53.{ec_u} C K ec_h0 L ec_h2 ec_h4 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85619_8168_1_57.{ec_u} C K ec_h0 L ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85619_8168_1_60.{ec_u} C K ec_h0 L ec_h2 ec_h4 L (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85619_8168_1_59.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_15.{ec_u} C L) ec85619_8168_1_31 fun (x : C) ↦ @OAI.NumberTheory.Transcendence.Arith.height.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L x) (ec_h2 x) (ec85619_8168_1_18.{ec_u} C L ec_h2 ec_h3 x)) (@ec85619_8168_1_64.{ec_u} C K ec_h0 L ec_h2 ec_h4 L (@ec85619_8168_1_60.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_6.{ec_u} C K L) (ec85619_8168_1_59.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_45.{ec_u} C K ec_h0 L ec_h2 ec_h4) ec85619_8168_1_25 (ec85619_8168_1_126.{ec_u} C K ec_h0 L ec_h2)) (@ec85619_8168_1_61.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_32.{ec_u} C K ec_h0 L ec_h2 ec_h4) (ec85619_8168_1_109.{ec_u} C K ec_h0 L ec_h2 ec_h4))) (ec85619_8168_1_111.{ec_u} C K ec_h0 L ec_h2 ec_h4))) (@ec85619_8168_1_64.{ec_u} C K ec_h0 L ec_h2 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85619_8168_1_59.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_19.{ec_u} C K) ec85619_8168_1_31 fun (x : C) ↦ @OAI.NumberTheory.Transcendence.Arith.height.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K x) (ec_h0 x) (ec85619_8168_1_12.{ec_u} C K ec_h0 ec_h1 x)) (ec85619_8168_1_111.{ec_u} C K ec_h0 L ec_h2 ec_h4))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_136.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85619_8168_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_41.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_63.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85619_8168_1_71.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h4) (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85619_8168_1_101.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85619_8168_1_110.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85619_8168_1_105.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_14.{ec_u} C L ec_h2 ec_h3) (ec85619_8168_1_38.{ec_u} C L ec_h2 ec_h3) (ec85619_8168_1_106.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_36.{ec_u} C L ec_h2 ec_h3 (ec85619_8168_1_38.{ec_u} C L ec_h2 ec_h3)) ec85619_8168_1_24 fun (c : C) (f : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) (ec_h3 c)) (v : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85619_8168_1_10.{ec_u} C L ec_h2 ec_h3) c) ↦ @DFunLike.coe.{1, 1, 1} (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) (ec_h3 c)) (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (fun (x : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ Real) (@Finsupp.instFunLike.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) Real Real.instZero) f v) (@ec85619_8168_1_112.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_14.{ec_u} C L ec_h2 ec_h3) (@ec85619_8168_1_113.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_43.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3) (ec85619_8168_1_106.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_69.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) ec85619_8168_1_30 (ec85619_8168_1_58.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3)) (ec85619_8168_1_125.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (ec85619_8168_1_123.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4))) (ec85619_8168_1_121.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@ec85619_8168_1_105.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_17.{ec_u} C K ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85619_8168_1_112.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_39.{ec_u} C K ec_h0 ec_h1) (ec85619_8168_1_106.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_35.{ec_u} C K ec_h0 ec_h1 (ec85619_8168_1_39.{ec_u} C K ec_h0 ec_h1)) ec85619_8168_1_24 fun (c : C) (f : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c) (ec_h1 c)) (v : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85619_8168_1_17.{ec_u} C K ec_h0 ec_h1) c) ↦ @DFunLike.coe.{1, 1, 1} (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c) (ec_h1 c)) (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (fun (x : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) ↦ Real) (@Finsupp.instFunLike.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) Real Real.instZero) f v) (ec85619_8168_1_123.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@ec85619_8168_1_110.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_17.{ec_u} C K ec_h0 ec_h1) (@ec85619_8168_1_113.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_42.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3) (ec85619_8168_1_106.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_72.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) ec85619_8168_1_22 (ec85619_8168_1_47.{ec_u} C K ec_h0 L ec_h2)) (ec85619_8168_1_125.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (ec85619_8168_1_121.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4))))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_137.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85619_8168_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_41.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_66.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85619_8168_1_70.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85619_8168_1_90.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85619_8168_1_98.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85619_8168_1_93.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_17.{ec_u} C K ec_h0 ec_h1) (ec85619_8168_1_19.{ec_u} C K) (ec85619_8168_1_95.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_33.{ec_u} C K ec_h0 ec_h1 (ec85619_8168_1_19.{ec_u} C K)) ec85619_8168_1_21 fun (c : C) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) ↦ @DFunLike.coe.{1, 1, 1} (@AbsoluteValue.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) Real (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)))) Real.semiring Real.partialOrder) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) ↦ Real) (@AbsoluteValue.funLike.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) Real (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)))) Real.semiring Real.partialOrder) (@OAI.NumberTheory.Transcendence.Arith.Place.abv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c) (ec_h1 c) v) x) (@ec85619_8168_1_107.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_17.{ec_u} C K ec_h0 ec_h1) (@ec85619_8168_1_108.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_42.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3) (ec85619_8168_1_95.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_72.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) ec85619_8168_1_22 (ec85619_8168_1_47.{ec_u} C K ec_h0 L ec_h2)) (ec85619_8168_1_124.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)) (ec85619_8168_1_122.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4))) (ec85619_8168_1_119.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)) (@ec85619_8168_1_93.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 L (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85619_8168_1_107.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_15.{ec_u} C L) (ec85619_8168_1_95.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_34.{ec_u} C L ec_h2 ec_h3 (ec85619_8168_1_15.{ec_u} C L)) ec85619_8168_1_21 fun (c : C) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) ↦ @DFunLike.coe.{1, 1, 1} (@AbsoluteValue.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) Real (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))) Real.semiring Real.partialOrder) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) ↦ Real) (@AbsoluteValue.funLike.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) Real (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))) Real.semiring Real.partialOrder) (@OAI.NumberTheory.Transcendence.Arith.Place.abv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) (ec_h3 c) v) x) (ec85619_8168_1_122.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)) (@ec85619_8168_1_98.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 L (@ec85619_8168_1_108.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_6.{ec_u} C K L) (ec85619_8168_1_95.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_45.{ec_u} C K ec_h0 L ec_h2 ec_h4) ec85619_8168_1_25 (ec85619_8168_1_126.{ec_u} C K ec_h0 L ec_h2)) (ec85619_8168_1_124.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4)) (ec85619_8168_1_119.{ec_u} C K ec_h0 L ec_h2 ec_h3 ec_h4))))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_138.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85619_8168_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_41.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_53.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_68.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_86.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_128.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_91.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_96.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_102.{ec_u} C K ec_h0 L ec_h2 ec_h4 ec85619_8168_1_26 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))))) a b) (ec85619_8168_1_120.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (ec85619_8168_1_116.{ec_u} C K ec_h0 L ec_h2 ec_h4))) (ec85619_8168_1_92.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_100.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_103.{ec_u} C K ec_h0 L ec_h2 ec_h4 ec85619_8168_1_26 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))))) a b) (ec85619_8168_1_130.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (ec85619_8168_1_129.{ec_u} C K ec_h0 L ec_h2 ec_h4)))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_139.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85619_8168_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_41.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_53.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_68.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_86.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_128.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_91.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_96.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_102.{ec_u} C K ec_h0 L ec_h2 ec_h4 ec85619_8168_1_28 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))))) a b) (ec85619_8168_1_120.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (ec85619_8168_1_116.{ec_u} C K ec_h0 L ec_h2 ec_h4))) (ec85619_8168_1_92.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_100.{ec_u} C K ec_h0 L ec_h2 ec_h4 (ec85619_8168_1_103.{ec_u} C K ec_h0 L ec_h2 ec_h4 ec85619_8168_1_28 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))))) a b) (ec85619_8168_1_130.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (ec85619_8168_1_129.{ec_u} C K ec_h0 L ec_h2 ec_h4)))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_140.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_141.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
theorem ec85619_8168_1_142.{ec_u} :
    ∀ (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)), (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (c : C) ↦ @NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c) (ec_h1 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
theorem ec85619_8168_1_143.{ec_u} :
    ∀ (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)), (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → ∀ (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (c : C) ↦ @NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) (ec_h3 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_144.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → DivisionSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @Semifield.toDivisionSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_141.{ec_u} C L ec_h2 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_145.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → DivisionSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @Semifield.toDivisionSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_140.{ec_u} C K ec_h0 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_146.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @DivisionSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_145.{ec_u} C K ec_h0 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_147.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @DivisionSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_144.{ec_u} C L ec_h2 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_148.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → AddCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_146.{ec_u} C K ec_h0 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_149.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → AddCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @Semiring.toAddCommMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_147.{ec_u} C L ec_h2 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_150.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_140.{ec_u} C K ec_h0 c)))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_151.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_141.{ec_u} C L ec_h2 c)))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_152.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → FunLike.{1, 1, 1} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_150.{ec_u} C K ec_h0 c) (ec85619_8168_1_151.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @RingHom.instFunLike.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_150.{ec_u} C K ec_h0 c) (ec85619_8168_1_151.{ec_u} C L ec_h2 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_153.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_138.{ec_u} C K ec_h0 L ec_h2 ec_h4) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)))))) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_138.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85619_8168_1_138.{ec_u} C K ec_h0 L ec_h2 ec_h4) fun (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) ↦ @map_add.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_150.{ec_u} C K ec_h0 c) (ec85619_8168_1_151.{ec_u} C L ec_h2 c)) (@AddCommMagma.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@AddCommSemigroup.toAddCommMagma.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@AddCommMonoid.toAddCommSemigroup.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_148.{ec_u} C K ec_h0 c)))) (@AddCommMagma.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@AddCommSemigroup.toAddCommMagma.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@AddCommMonoid.toAddCommSemigroup.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_149.{ec_u} C L ec_h2 c)))) (ec85619_8168_1_152.{ec_u} C K ec_h0 L ec_h2 c) (@SemilinearMapClass.toAddHomClass.{0, 0, 0, 0, 0} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_150.{ec_u} C K ec_h0 c) (ec85619_8168_1_151.{ec_u} C L ec_h2 c)) NNRat NNRat ec85619_8168_1_3 ec85619_8168_1_3 (@RingHom.id.{0} NNRat (@Semiring.toNonAssocSemiring.{0} NNRat ec85619_8168_1_3)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_148.{ec_u} C K ec_h0 c) (ec85619_8168_1_149.{ec_u} C L ec_h2 c) (@Algebra.toModule.{0, 0} NNRat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) instCommSemiringNNRat (ec85619_8168_1_146.{ec_u} C K ec_h0 c) (@DivisionSemiring.toNNRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_145.{ec_u} C K ec_h0 c) (ec85619_8168_1_142.{ec_u} C K ec_h0 ec_h1 c))) (@Algebra.toModule.{0, 0} NNRat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) instCommSemiringNNRat (ec85619_8168_1_147.{ec_u} C L ec_h2 c) (@DivisionSemiring.toNNRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_144.{ec_u} C L ec_h2 c) (ec85619_8168_1_143.{ec_u} C L ec_h2 ec_h3 c))) (ec85619_8168_1_152.{ec_u} C K ec_h0 L ec_h2 c) (@RingHomClass.toLinearMapClassNNRat.{0, 0, 0} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_150.{ec_u} C K ec_h0 c) (ec85619_8168_1_151.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_145.{ec_u} C K ec_h0 c) (ec85619_8168_1_142.{ec_u} C K ec_h0 ec_h1 c) (ec85619_8168_1_144.{ec_u} C L ec_h2 c) (ec85619_8168_1_143.{ec_u} C L ec_h2 ec_h3 c) (ec85619_8168_1_152.{ec_u} C K ec_h0 L ec_h2 c) (@RingHom.instRingHomClass.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_150.{ec_u} C K ec_h0 c) (ec85619_8168_1_151.{ec_u} C L ec_h2 c)))) f)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_154.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_132.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_131.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_138.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4))))))))) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_132.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_131.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_138.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4))))))))) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_132.{ec_u} C K ec_h0 L ec_h2 ec_h4) M) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_131.{ec_u} C K ec_h0 L ec_h2 ec_h4) M) (ticket_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_138.{ec_u} C K ec_h0 L ec_h2 ec_h4) M) (ticket_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4) M) (ticket_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) M) (ticket_5 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) M) (ticket_6 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) M) (ticket_7 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) M) (ticket_8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) M) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.mk.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 ticket ticket_1 ticket_2 ticket_3 ticket_4 ticket_5 ticket_6 ticket_7 ticket_8

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_155.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_156.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_157.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → MulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @NonAssocSemiring.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_156.{ec_u} C K ec_h0 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_158.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → MulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @NonAssocSemiring.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_155.{ec_u} C L ec_h2 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_159.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → FunLike.{1, 1, 1} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_156.{ec_u} C K ec_h0 c) (ec85619_8168_1_155.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @RingHom.instFunLike.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_156.{ec_u} C K ec_h0 c) (ec85619_8168_1_155.{ec_u} C L ec_h2 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_160.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_131.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_138.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)))))))) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_132.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_131.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_138.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85619_8168_1_132.{ec_u} C K ec_h0 L ec_h2 ec_h4) fun (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) ↦ @map_zero.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_156.{ec_u} C K ec_h0 c) (ec85619_8168_1_155.{ec_u} C L ec_h2 c)) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@MulZeroOneClass.toMulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_157.{ec_u} C K ec_h0 c))) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@MulZeroOneClass.toMulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_158.{ec_u} C L ec_h2 c))) (ec85619_8168_1_159.{ec_u} C K ec_h0 L ec_h2 c) (@MonoidWithZeroHomClass.toZeroHomClass.{0, 0, 0} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_156.{ec_u} C K ec_h0 c) (ec85619_8168_1_155.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_157.{ec_u} C K ec_h0 c) (ec85619_8168_1_158.{ec_u} C L ec_h2 c) (ec85619_8168_1_159.{ec_u} C K ec_h0 L ec_h2 c) (@RingHomClass.toMonoidWithZeroHomClass.{0, 0, 0} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_156.{ec_u} C K ec_h0 c) (ec85619_8168_1_155.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_156.{ec_u} C K ec_h0 c) (ec85619_8168_1_155.{ec_u} C L ec_h2 c) (ec85619_8168_1_159.{ec_u} C K ec_h0 L ec_h2 c) (@RingHom.instRingHomClass.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_156.{ec_u} C K ec_h0 c) (ec85619_8168_1_155.{ec_u} C L ec_h2 c)))) f) (ec85619_8168_1_154.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_161.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_162.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_163.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → MulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @NonAssocSemiring.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_162.{ec_u} C K ec_h0 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_164.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → MulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @NonAssocSemiring.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_161.{ec_u} C L ec_h2 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_165.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → MulOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @MulOneClass.toMulOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@MulZeroOneClass.toMulOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_164.{ec_u} C L ec_h2 c))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_166.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → MulOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @MulOneClass.toMulOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@MulZeroOneClass.toMulOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_163.{ec_u} C K ec_h0 c))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_167.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → FunLike.{1, 1, 1} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_162.{ec_u} C K ec_h0 c) (ec85619_8168_1_161.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @RingHom.instFunLike.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_162.{ec_u} C K ec_h0 c) (ec85619_8168_1_161.{ec_u} C L ec_h2 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_168.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_138.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4))))))) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_131.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_138.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85619_8168_1_131.{ec_u} C K ec_h0 L ec_h2 ec_h4) fun (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) ↦ @map_one.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_162.{ec_u} C K ec_h0 c) (ec85619_8168_1_161.{ec_u} C L ec_h2 c)) (@MulOne.toOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_166.{ec_u} C K ec_h0 c)) (@MulOne.toOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_165.{ec_u} C L ec_h2 c)) (ec85619_8168_1_167.{ec_u} C K ec_h0 L ec_h2 c) (@MonoidHomClass.toOneHomClass.{0, 0, 0} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_162.{ec_u} C K ec_h0 c) (ec85619_8168_1_161.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_166.{ec_u} C K ec_h0 c) (ec85619_8168_1_165.{ec_u} C L ec_h2 c) (ec85619_8168_1_167.{ec_u} C K ec_h0 L ec_h2 c) (@MonoidWithZeroHomClass.toMonoidHomClass.{0, 0, 0} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_162.{ec_u} C K ec_h0 c) (ec85619_8168_1_161.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_163.{ec_u} C K ec_h0 c) (ec85619_8168_1_164.{ec_u} C L ec_h2 c) (ec85619_8168_1_167.{ec_u} C K ec_h0 L ec_h2 c) (@RingHomClass.toMonoidWithZeroHomClass.{0, 0, 0} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_162.{ec_u} C K ec_h0 c) (ec85619_8168_1_161.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_162.{ec_u} C K ec_h0 c) (ec85619_8168_1_161.{ec_u} C L ec_h2 c) (ec85619_8168_1_167.{ec_u} C K ec_h0 L ec_h2 c) (@RingHom.instRingHomClass.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_162.{ec_u} C K ec_h0 c) (ec85619_8168_1_161.{ec_u} C L ec_h2 c))))) f) (ec85619_8168_1_160.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_169.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)))))) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ ec85619_8168_1_153.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4 (ec85619_8168_1_168.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_170.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_171.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_172.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_170.{ec_u} C K ec_h0 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_173.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → NonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_171.{ec_u} C L ec_h2 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_174.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → FunLike.{1, 1, 1} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_170.{ec_u} C K ec_h0 c) (ec85619_8168_1_171.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @RingHom.instFunLike.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_170.{ec_u} C K ec_h0 c) (ec85619_8168_1_171.{ec_u} C L ec_h2 c)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_175.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4))))) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85619_8168_1_139.{ec_u} C K ec_h0 L ec_h2 ec_h4) fun (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) ↦ @map_mul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_170.{ec_u} C K ec_h0 c) (ec85619_8168_1_171.{ec_u} C L ec_h2 c)) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec85619_8168_1_172.{ec_u} C K ec_h0 c))) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@NonUnitalNonAssocSemiring.toDistrib.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_173.{ec_u} C L ec_h2 c))) (ec85619_8168_1_174.{ec_u} C K ec_h0 L ec_h2 c) (@NonUnitalRingHomClass.toMulHomClass.{0, 0, 0} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_170.{ec_u} C K ec_h0 c) (ec85619_8168_1_171.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_172.{ec_u} C K ec_h0 c) (ec85619_8168_1_173.{ec_u} C L ec_h2 c) (ec85619_8168_1_174.{ec_u} C K ec_h0 L ec_h2 c) (@RingHomClass.toNonUnitalRingHomClass.{0, 0, 0} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_170.{ec_u} C K ec_h0 c) (ec85619_8168_1_171.{ec_u} C L ec_h2 c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_174.{ec_u} C K ec_h0 L ec_h2 c) (ec85619_8168_1_170.{ec_u} C K ec_h0 c) (ec85619_8168_1_171.{ec_u} C L ec_h2 c) (@RingHom.instRingHomClass.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec85619_8168_1_170.{ec_u} C K ec_h0 c) (ec85619_8168_1_171.{ec_u} C L ec_h2 c)))) f) (ec85619_8168_1_169.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_176.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)))) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85619_8168_1_137.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) fun (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) ↦ @OAI.NumberTheory.Transcendence.Arith.Place.abv_comap.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h0 c) (ec_h1 c) (ec_h2 c) (ec_h3 c) f) (ec85619_8168_1_175.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_177.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (c : C) → @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) → Option.{0} Nat.Primes :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (c : C) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ @OAI.NumberTheory.Transcendence.Arith.Place.base.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) (ec_h3 c) v

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_178.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (c : C) → @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) → Nat → (Nat.Primes → Nat) → Nat :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (c : C) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ ec85619_8168_1_1 (ec85619_8168_1_177.{ec_u} C L ec_h2 ec_h3 c v)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_179.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (c : C) → @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) → (Nat.Primes → Nat) → Nat :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (c : C) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ ec85619_8168_1_178.{ec_u} C L ec_h2 ec_h3 c v ec85619_8168_1_11

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_180.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (c : C) → @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) → Nat :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (c : C) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ ec85619_8168_1_179.{ec_u} C L ec_h2 ec_h3 c v ec85619_8168_1_13

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_181.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))) → @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) → @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ @OAI.NumberTheory.Transcendence.Arith.Place.comap.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) f v

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_182.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))) → @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) → Option.{0} Nat.Primes :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ @OAI.NumberTheory.Transcendence.Arith.Place.base.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c) (ec_h1 c) (ec85619_8168_1_181.{ec_u} C K ec_h0 L ec_h2 c f v)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_183.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))) → @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) → Nat :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.prime (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c) (ec_h1 c) (ec85619_8168_1_181.{ec_u} C K ec_h0 L ec_h2 c f v)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_184.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))) → @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) → Nat → (Nat.Primes → Nat) → Nat :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ ec85619_8168_1_1 (ec85619_8168_1_182.{ec_u} C K ec_h0 ec_h1 L ec_h2 c f v)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_185.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4))) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85619_8168_1_133.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) fun (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ @of_eq_true (@Eq.{1} Nat (ec85619_8168_1_183.{ec_u} C K ec_h0 ec_h1 L ec_h2 c f v) (ec85619_8168_1_180.{ec_u} C L ec_h2 ec_h3 c v)) (@Eq.trans.{1} Prop (@Eq.{1} Nat (ec85619_8168_1_183.{ec_u} C K ec_h0 ec_h1 L ec_h2 c f v) (ec85619_8168_1_180.{ec_u} C L ec_h2 ec_h3 c v)) (@Eq.{1} Nat (ec85619_8168_1_180.{ec_u} C L ec_h2 ec_h3 c v) (ec85619_8168_1_180.{ec_u} C L ec_h2 ec_h3 c v)) True (@congrFun'.{1, 1} Nat Prop (@Eq.{1} Nat (ec85619_8168_1_183.{ec_u} C K ec_h0 ec_h1 L ec_h2 c f v)) (@Eq.{1} Nat (ec85619_8168_1_180.{ec_u} C L ec_h2 ec_h3 c v)) (@congrArg.{1, 1} Nat (Nat → Prop) (ec85619_8168_1_183.{ec_u} C K ec_h0 ec_h1 L ec_h2 c f v) (ec85619_8168_1_180.{ec_u} C L ec_h2 ec_h3 c v) (@Eq.{1} Nat) (@congrFun'.{1, 1} ((@Subtype.{1} Nat fun (p : Nat) ↦ Nat.Prime p) → Nat) Nat (ec85619_8168_1_184.{ec_u} C K ec_h0 ec_h1 L ec_h2 c f v ec85619_8168_1_11) (ec85619_8168_1_179.{ec_u} C L ec_h2 ec_h3 c v) (@congrFun'.{1, 1} Nat ((Nat.Primes → Nat) → Nat) (ec85619_8168_1_184.{ec_u} C K ec_h0 ec_h1 L ec_h2 c f v) (ec85619_8168_1_178.{ec_u} C L ec_h2 ec_h3 c v) (@congrArg.{1, 1} (Option.{0} Nat.Primes) (Nat → (Nat.Primes → Nat) → Nat) (ec85619_8168_1_182.{ec_u} C K ec_h0 ec_h1 L ec_h2 c f v) (ec85619_8168_1_177.{ec_u} C L ec_h2 ec_h3 c v) ec85619_8168_1_1 (@OAI.NumberTheory.Transcendence.Arith.Place.base_comap.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c) (ec_h1 c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) (ec_h3 c) f v)) ec85619_8168_1_11) ec85619_8168_1_13)) (ec85619_8168_1_180.{ec_u} C L ec_h2 ec_h3 c v)) (@eq_self.{1} Nat (ec85619_8168_1_180.{ec_u} C L ec_h2 ec_h3 c v)))) (ec85619_8168_1_176.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_186.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85619_8168_1_136.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) fun (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) (d : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c) (ec_h1 c)) (v : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ @Eq.refl.{1} Real (@DFunLike.coe.{1, 1, 1} (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c) (ec_h3 c)) (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (fun (x : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) ↦ Real) (@Finsupp.instFunLike.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) Real Real.instZero) (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.pull (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h0 c) (ec_h1 c) (ec_h2 c) (ec_h3 c) f d) v)) (ec85619_8168_1_185.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_187.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{ec_u} C K ec_h0 L ec_h2) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85619_8168_1_135.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom.{ec_u} C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85619_8168_1_134.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) fun (c : C) (f : @RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c)))))) (d : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c) (ec_h1 c)) ↦ @OAI.NumberTheory.Transcendence.Arith.Place.weighted_comap.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h0 c) (ec_h1 c) (ec_h2 c) (ec_h3 c) f d.2 (@Finsupp.hasFiniteSupport.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c)) Real Real.instZero d)) (ec85619_8168_1_186.{ec_u} C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_188.{ec_u} :
    (C : Type ec_u) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) → (c : C) → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) :=
  fun (C : Type ec_u) (K : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C K c) (ec_h0 c))))

omit [∀ c, Field (K c)] [∀ c, NumberField (K c)] [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L] in
@[reducible, expose] noncomputable def ec85619_8168_1_189.{ec_u} :
    (C : Type ec_u) → (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) → (c : C) → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) :=
  fun (C : Type ec_u) (L : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C L c) (ec_h2 c))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Acquire the change-of-field laws as a model event. -/
@[expose] def nfHom : Event fun M : ManySortedModel C => M.NFHom K L := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (ec85619_8168_1_135 C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NFHom C M K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (ec85619_8168_1_135 C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4) fun (c : C) (f : @RingHom (@OAI.NumberTheory.EffectiveVojta.Fam.ty C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C L c) (@Semiring.toNonAssocSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C K c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C K c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C K c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C K c) (ec_h0 c))))) (@Semiring.toNonAssocSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C L c) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C L c) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C L c) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C L c) (ec_h2 c)))))) ↦ @OAI.NumberTheory.Transcendence.Arith.height_map (@OAI.NumberTheory.EffectiveVojta.Fam.ty C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C L c) (ec_h0 c) (ec_h2 c) (ec85619_8168_1_12 C K ec_h0 ec_h1 c) (ec85619_8168_1_18 C L ec_h2 ec_h3 c) (@RingHom (@OAI.NumberTheory.EffectiveVojta.Fam.ty C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C L c) (ec85619_8168_1_188 C K ec_h0 c) (ec85619_8168_1_189 C L ec_h2 c)) (@RingHom.instFunLike (@OAI.NumberTheory.EffectiveVojta.Fam.ty C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C L c) (ec85619_8168_1_188 C K ec_h0 c) (ec85619_8168_1_189 C L ec_h2 c)) (@RingHom.instRingHomClass (@OAI.NumberTheory.EffectiveVojta.Fam.ty C K c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C L c) (ec85619_8168_1_188 C K ec_h0 c) (ec85619_8168_1_189 C L ec_h2 c)) f) (ec85619_8168_1_187 C K ec_h0 ec_h1 L ec_h2 ec_h3 ec_h4)))

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.NumberTheory_EffectiveVojta_ManySortedModel_NumberFieldTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Auxiliary proofs of OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTransfer's original definitions, named here because the de-meta'd
definitions no longer make them (oai-demeta auxfix.py). -/

section

-- OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightLaws._proof_13
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem OAI.EcAux.ecaux_b9cd9fa467.{u_1} : ∀ {C : Type u_1} (c : C), @CharZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) c) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) c) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) c) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) c) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) c) Rat.instField)))) := by
  exact (fun {C : Type u_1} (c : C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1 C (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) c)

end
end


