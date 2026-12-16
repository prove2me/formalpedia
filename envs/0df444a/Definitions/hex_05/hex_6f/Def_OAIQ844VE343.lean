-- Prove2me | Definitions.hex_05.hex_6f.Def_OAIQ844VE343
-- name    : OAIQ844VE343
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:27:57.35463+00:00
-- url     : https://prove2.me/theorems/056f8310-57ac-5b9a-b4f5-3c808f251f63
-- title:
--   Definitions bundle OAIQ844VE343 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 268 declarations of OpenAI's Lean: 245 definitions and 23 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Piece`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Whole`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.Feasible`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.Reliable`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_0`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_1`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_10`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_101`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_102`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_103`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_104`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_106`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_107`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_108`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_109`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_11`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_110`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_111`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_112`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_113`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_114`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_115`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_116`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_117`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_118`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_119`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_12`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_120`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_121`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_122`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_123`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_124`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_125`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_126`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_127`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_128`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_129`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_13`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_130`, `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.ec27823_3197_1_131` and 205 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_ContactReading_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ContactReading/Transfer.lean), [`EffectiveVojta_CutSolver_Feasibility`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/CutSolver/Feasibility.lean), [`EffectiveVojta_ExceptionalEquationTransfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ExceptionalEquationTransfer.lean), `NumberTheory_EffectiveVojta_CutSolver_Feasibility`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundle `OAIQ844VE331` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE356` and `OAIQ844VE357`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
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
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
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
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorial.Basic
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
import Mathlib.FieldTheory.IsAlgClosed.Basic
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
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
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
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.WithBotTop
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
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_bc.hex_10.Def_OAIQ844VE331

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ContactReading_Transfer
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring contact costs

Transfer of the formula for `ContactReading` gives an internal cost
bound. For quoted data and a tuple of externally finite length, the
external contact test implies the internal condition. If an extension
to the valuation ring specializes into the divisor, the test succeeds.
These implications give `Geometry.ContactCost` at the external point.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.EffectiveVojta.ContactReading

open ManySortedModel

universe u
variable {C : Type u} {M : ManySortedModel C}
variable {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)]

namespace Internal

abbrev Piece := Recipe × List Poly

variable (v : M.Place F)

def Whole (x : M.ty F) : Prop := v.value x ≤ 1

end Internal

end OAI.NumberTheory.EffectiveVojta.ContactReading
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ExceptionalEquationTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of the patch and nonvanishing conditions

The quoted arity fixes the length of the internal coordinate tuple. The method
for clauses in `FinitePresentations` then applies to the equations and to the
condition that the point lies off the proposed exceptional set.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open ManySortedModel CutSolver

universe u
variable {C : Type u}

variable (F : Fam C) [∀ c, Field (F c)]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def EqPatch.shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (q : EqPatch) (β : M.ty F) (X : M.ty F.list),
        M.eqPatch (M.quote q) β X ↔ ∃ xs, M.list xs = X ∧ q.Holds β xs := by
  exact (by rename_i ec_h0; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (l : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.llength C M F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F l)) (@Nat.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat C) fun (c : C) ↦ instNatCastNat) (@List.length (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) l))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (ec57440_1484_1_7 C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch C M F ec_h0 (ec57440_1484_1_57 C M q) β X) (@Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (ec57440_1484_1_7 C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 inst_1) β xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.length_list C F) (ec57440_1484_1_155 C F ec_h0)))

omit [∀ c, Field (F c)] in
theorem ec57440_2331_1_74.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a b c : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a b → @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) b c → @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a c :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.trans_ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] in
theorem ec57440_2331_1_76.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) → ∀ (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ticket : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ @ticket inst inst_1 p β

omit [∀ c, Field (F c)] in
theorem ec57440_2331_1_77.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} {motive : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p → Prop} (t : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p), (∀ (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (h : p w), motive (@Exists.intro.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p w h)) → motive t :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Exists.casesOn.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))

omit [∀ c, Field (F c)] in
theorem ec57440_2331_1_78.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), p w → @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Exists.intro.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))

omit [∀ c, Field (F c)] in
theorem ec57440_2331_1_80.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) a a :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @rfl.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_82.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_73.{ec_u} C M p) β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_83.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (k : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec57440_2331_1_70.{ec_u} C M k) β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_84.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) p β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_85.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (k : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ @OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) k β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_86.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_79.{ec_u} C F M (ec57440_2331_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy.{ec_u} C M F (ec57440_2331_1_23.{ec_u} C F ec_h0)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_87.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_79.{ec_u} C F M (ec57440_2331_1_75.{ec_u} C F M (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1)))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_88.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_86.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_89.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_86.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_90.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_71.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_91.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_86.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_92.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec57440_2331_1_82.{ec_u} C F ec_h0 M p β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_93.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_87.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_94.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_95.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_90.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_96.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_91.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_97.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec57440_2331_1_92.{ec_u} C F ec_h0 M p β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_98.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_93.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_99.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_94.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_100.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_95.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_101.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_96.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_102.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_98.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_103.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_99.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_104.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec57440_2331_1_97.{ec_u} C F ec_h0 M p β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_105.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_100.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_106.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_105.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_107.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_101.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_108.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_103.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_109.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_102.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_110.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec57440_2331_1_104.{ec_u} C F ec_h0 M p β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_111.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_84.{ec_u} C F ec_h0 M inst inst_1 p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_112.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_110.{ec_u} C F ec_h0 M p β (ec57440_2331_1_106.{ec_u} C F M xs)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_113.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_107.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_114.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_106.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_115.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_108.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_116.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_109.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_117.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_112.{ec_u} C F ec_h0 M p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_118.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_111.{ec_u} C F ec_h0 M inst inst_1 p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_119.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_114.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_120.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_115.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_121.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_116.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_122.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_117.{ec_u} C F ec_h0 M p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_123.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_118.{ec_u} C F ec_h0 M inst inst_1 p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_124.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_71.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_125.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_86.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_126.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec57440_2331_1_82.{ec_u} C F ec_h0 M p β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_127.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_128.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_87.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_129.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec57440_2331_1_84.{ec_u} C F ec_h0 M inst inst_1 p β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_130.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_125.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_131.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_124.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_132.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_125.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_133.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_131.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_134.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_128.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_135.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_127.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_136.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec57440_2331_1_126.{ec_u} C F ec_h0 M p β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_137.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_129.{ec_u} C F ec_h0 M inst inst_1 p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_138.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_136.{ec_u} C F ec_h0 M p β (ec57440_2331_1_133.{ec_u} C F M xs)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_139.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_132.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_140.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_132.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_141.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_133.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_142.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_135.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_143.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec57440_2331_1_134.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_144.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_138.{ec_u} C F ec_h0 M p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_145.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_137.{ec_u} C F ec_h0 M inst inst_1 p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_146.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_140.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_147.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_140.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_148.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_141.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_149.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_140.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_150.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_144.{ec_u} C F ec_h0 M p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_151.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_145.{ec_u} C F ec_h0 M inst inst_1 p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_152.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_149.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_153.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_148.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_154.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec57440_2331_1_149.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_155.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec57440_2331_1_150.{ec_u} C F ec_h0 M p β xs

omit [∀ c, Field (F c)] in
theorem ec57440_2331_1_156.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec57440_2331_1_64.{ec_u} C F ec_h0) M → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_34.{ec_u} C M q) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) → ∀ (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (k : OAI.NumberTheory.EffectiveVojta.Coeff) (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatchOff.{ec_u} C M F ec_h0 (ec57440_2331_1_70.{ec_u} C M k) (ec57440_2331_1_72.{ec_u} C M q) (ec57440_2331_1_73.{ec_u} C M p) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec57440_2331_1_64.{ec_u} C F ec_h0) M) (ticket_1 : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (ticket_2 : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0
    (ec57440_2331_1_34.{ec_u} C M q) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) (ticket_3 : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (k : OAI.NumberTheory.EffectiveVojta.Coeff) (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M
    (ec57440_2331_1_7.{ec_u} C F)) ↦ @Trans.simple.{1, 0} Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatchOff.{ec_u} C M F ec_h0 (ec57440_2331_1_70.{ec_u} C M k) (ec57440_2331_1_72.{ec_u} C M q) (ec57440_2331_1_73.{ec_u} C M p) β X) (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_83.{ec_u} C F ec_h0 M k β) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)) (And (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_72.{ec_u} C M q) β X) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)))) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)) Iff instTransIff (ticket (ec57440_2331_1_70.{ec_u} C M k) (ec57440_2331_1_72.{ec_u} C M q) (ec57440_2331_1_73.{ec_u} C M p) β X) (@Eq.mpr.{0} (Iff (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_83.{ec_u} C F ec_h0 M k β) (ec57440_2331_1_86.{ec_u} C F ec_h0 M))
    (And (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_72.{ec_u} C M q) β X) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)))) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs))) (Iff (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)) (And (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_72.{ec_u} C M q) β X) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)))) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M
    (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs))) (@id.{0} (@Eq.{1} Prop (Iff (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_83.{ec_u} C F ec_h0 M k β) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)) (And (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_72.{ec_u} C M q) β X) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)))) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs))) (Iff (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)) (And (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_72.{ec_u} C M q) β X)
    (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)))) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)))) (@congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) Prop (ec57440_2331_1_83.{ec_u} C F ec_h0 M k β) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ Iff (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) _a (ec57440_2331_1_88.{ec_u} C F ec_h0 M)) (And (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_72.{ec_u} C M q) β X) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_88.{ec_u} C F ec_h0 M)))) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And
    (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs))) (@ticket_1 inst inst_1 k β))) (@Eq.mpr.{0} (Iff (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)) (And (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_72.{ec_u} C M q) β X) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)))) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs))) (Iff (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_86.{ec_u} C F ec_h0 M))
    (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)))) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs))) (@id.{0} (@Eq.{1} Prop (Iff (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)) (And (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_72.{ec_u} C M q) β X)
    (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)))) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs))) (Iff (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)) (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_86.{ec_u} C F ec_h0 M))))
    (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)))) (@congrArg.{1, 1} Prop Prop (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_72.{ec_u} C M q) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)) (fun (_a : Prop) ↦ Iff (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_89.{ec_u} C F ec_h0 M)) (And _a (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_89.{ec_u} C F ec_h0 M))))
    (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs))) (@propext (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_72.{ec_u} C M q) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)) (@ticket_2 inst inst_1 q β X)))) (@Iff.intro (And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)) (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And
    (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)))) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)) (fun (a : And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)) (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X)
    (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_82.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_86.{ec_u} C F ec_h0 M)))) ↦ @And.casesOn.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_91.{ec_u} C F ec_h0 M)) (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_90.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_94.{ec_u} C F ec_h0 M inst inst_1) β xs)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_92.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_91.{ec_u} C F ec_h0 M))) (fun (x : And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_91.{ec_u} C F ec_h0 M)) (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And
    (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_90.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_94.{ec_u} C F ec_h0 M inst inst_1) β xs)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_92.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_91.{ec_u} C F ec_h0 M)))) ↦ @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_90.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_94.{ec_u} C F ec_h0 M inst inst_1) β xs)) a fun (h : @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_91.{ec_u} C F ec_h0 M)) (right : And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_90.{ec_u} C F M xs) X)
    (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_94.{ec_u} C F ec_h0 M inst inst_1) β xs)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_92.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_91.{ec_u} C F ec_h0 M))) ↦ @And.casesOn.{0} (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_95.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_99.{ec_u} C F ec_h0 M inst inst_1) β xs)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_97.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_96.{ec_u} C F ec_h0 M)) (fun (x : And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_95.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_99.{ec_u} C F ec_h0 M inst inst_1) β xs))
    (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_97.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_96.{ec_u} C F ec_h0 M))) ↦ @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_95.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_99.{ec_u} C F ec_h0 M inst inst_1) β xs)) right fun (left : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_95.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_99.{ec_u} C F ec_h0 M inst inst_1) β xs)) (hp : @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_97.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_96.{ec_u} C F ec_h0 M)) ↦ @ec57440_2331_1_77.{ec_u} C F M (fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M
    (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_100.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_103.{ec_u} C F ec_h0 M inst inst_1) β xs)) (fun (x : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_100.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_103.{ec_u} C F ec_h0 M inst inst_1) β xs)) ↦ @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_100.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_103.{ec_u} C F ec_h0 M inst inst_1) β xs)) left fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (h_1 : And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_100.{ec_u} C F M xs) X)
    (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_103.{ec_u} C F ec_h0 M inst inst_1) β xs)) ↦ @And.casesOn.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_106.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_108.{ec_u} C F ec_h0 M inst inst_1) β xs) (fun (x : And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_106.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_108.{ec_u} C F ec_h0 M inst inst_1) β xs)) ↦ @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_105.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_108.{ec_u} C F ec_h0 M inst inst_1) β xs)) h_1 fun (left : @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_106.{ec_u} C F M xs) X)
    (hx : @OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_108.{ec_u} C F ec_h0 M inst inst_1) β xs) ↦ @Eq.ndrec.{0, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_114.{ec_u} C F M xs) (fun (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) ↦ @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_110.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_113.{ec_u} C F ec_h0 M) → @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_105.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_115.{ec_u} C F ec_h0 M inst inst_1) β xs)) (fun (hp : @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_117.{ec_u} C F ec_h0 M p β xs) (ec57440_2331_1_113.{ec_u} C F ec_h0 M)) ↦ @ec57440_2331_1_78.{ec_u} C F M (fun (xs_1 : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F))
    (ec57440_2331_1_105.{ec_u} C F M xs_1) (ec57440_2331_1_119.{ec_u} C F M xs)) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_120.{ec_u} C F ec_h0 M inst inst_1) β xs_1)) xs (@And.intro (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_119.{ec_u} C F M xs) (ec57440_2331_1_119.{ec_u} C F M xs)) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_120.{ec_u} C F ec_h0 M inst inst_1) β xs) (@ec57440_2331_1_80.{ec_u} C F M (ec57440_2331_1_119.{ec_u} C F M xs)) (@And.intro (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_121.{ec_u} C F ec_h0 M inst inst_1)) (And (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_120.{ec_u} C F ec_h0 M inst inst_1) β xs) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_123.{ec_u} C F ec_h0 M inst inst_1 p β xs) (ec57440_2331_1_121.{ec_u} C F ec_h0 M inst inst_1))) h (@And.intro (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_120.{ec_u} C F ec_h0 M inst inst_1) β xs) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)
    (ec57440_2331_1_123.{ec_u} C F ec_h0 M inst inst_1 p β xs) (ec57440_2331_1_121.{ec_u} C F ec_h0 M inst inst_1)) hx (@ec57440_2331_1_74.{ec_u} C F M (ec57440_2331_1_123.{ec_u} C F ec_h0 M inst inst_1 p β xs) (ec57440_2331_1_122.{ec_u} C F ec_h0 M p β xs) (ec57440_2331_1_121.{ec_u} C F ec_h0 M inst inst_1) (@Eq.symm.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_122.{ec_u} C F ec_h0 M p β xs) (ec57440_2331_1_123.{ec_u} C F ec_h0 M inst inst_1 p β xs) (ec57440_2331_1_76.{ec_u} C F ec_h0 M ticket_3 inst inst_1 p β xs)) hp))))) X left hp) fun (a : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_71.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_81.{ec_u} C F ec_h0 M inst inst_1) β xs)) ↦ @ec57440_2331_1_77.{ec_u} C F M (fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_124.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_127.{ec_u} C F ec_h0 M inst inst_1) β xs))
    (fun (x : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_124.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_127.{ec_u} C F ec_h0 M inst inst_1) β xs)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_130.{ec_u} C F ec_h0 M)) (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_124.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_127.{ec_u} C F ec_h0 M inst inst_1) β xs)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_126.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_130.{ec_u} C F ec_h0 M)))) a fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (h : And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M
    (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_124.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_127.{ec_u} C F ec_h0 M inst inst_1) β xs)) ↦ @And.casesOn.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_133.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_135.{ec_u} C F ec_h0 M inst inst_1) β xs) (fun (x : And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_133.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_135.{ec_u} C F ec_h0 M inst inst_1) β xs)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_139.{ec_u} C F ec_h0 M)) (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_131.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)
    (ec57440_2331_1_135.{ec_u} C F ec_h0 M inst inst_1) β xs)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_136.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_139.{ec_u} C F ec_h0 M)))) h fun (left : @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_133.{ec_u} C F M xs) X) (right : @OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_135.{ec_u} C F ec_h0 M inst inst_1) β xs) ↦ @Eq.ndrec.{0, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_141.{ec_u} C F M xs) (fun (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_146.{ec_u} C F ec_h0 M)) (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_131.{ec_u} C F M xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs))
    (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_136.{ec_u} C F ec_h0 M p β X) (ec57440_2331_1_146.{ec_u} C F ec_h0 M)))) (@And.casesOn.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_143.{ec_u} C F ec_h0 M inst inst_1)) (And (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_145.{ec_u} C F ec_h0 M inst inst_1 p β xs) (ec57440_2331_1_143.{ec_u} C F ec_h0 M inst inst_1))) (fun (x : @OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_147.{ec_u} C F ec_h0 M)) (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs_1 : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_131.{ec_u} C F M xs_1) (ec57440_2331_1_141.{ec_u} C F M xs)) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs_1)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_144.{ec_u} C F ec_h0 M p β xs) (ec57440_2331_1_147.{ec_u} C F ec_h0 M)))) right fun (h : @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_143.{ec_u} C F ec_h0 M inst inst_1)) (right : And (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_145.{ec_u} C F ec_h0 M inst inst_1 p β xs) (ec57440_2331_1_143.{ec_u} C F ec_h0 M inst inst_1))) ↦ @And.casesOn.{0} (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_151.{ec_u} C F ec_h0 M inst inst_1 p β xs) (ec57440_2331_1_143.{ec_u} C F ec_h0 M inst inst_1)) (fun (x : And (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)
    (ec57440_2331_1_151.{ec_u} C F ec_h0 M inst inst_1 p β xs) (ec57440_2331_1_143.{ec_u} C F ec_h0 M inst inst_1))) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β) (ec57440_2331_1_152.{ec_u} C F ec_h0 M)) (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs_1 : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_131.{ec_u} C F M xs_1) (ec57440_2331_1_148.{ec_u} C F M xs)) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs_1)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_150.{ec_u} C F ec_h0 M p β xs) (ec57440_2331_1_152.{ec_u} C F ec_h0 M)))) right fun (hx : @OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs) (hp : @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_151.{ec_u} C F ec_h0 M inst inst_1 p β xs) (ec57440_2331_1_143.{ec_u} C F ec_h0 M inst inst_1)) ↦ @And.intro (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_85.{ec_u} C F ec_h0 M inst inst_1 k β)
    (ec57440_2331_1_154.{ec_u} C F ec_h0 M)) (And (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs_1 : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_131.{ec_u} C F M xs_1) (ec57440_2331_1_153.{ec_u} C F M xs)) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs_1)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_155.{ec_u} C F ec_h0 M p β xs) (ec57440_2331_1_154.{ec_u} C F ec_h0 M))) h (@And.intro (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs_1 : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_131.{ec_u} C F M xs_1) (ec57440_2331_1_153.{ec_u} C F M xs)) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs_1)) (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_155.{ec_u} C F ec_h0 M p β xs) (ec57440_2331_1_154.{ec_u} C F ec_h0 M)) (@ec57440_2331_1_78.{ec_u} C F M
    (fun (xs_1 : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_131.{ec_u} C F M xs_1) (ec57440_2331_1_153.{ec_u} C F M xs)) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs_1)) xs (@And.intro (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (ec57440_2331_1_153.{ec_u} C F M xs) (ec57440_2331_1_153.{ec_u} C F M xs)) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec57440_2331_1_142.{ec_u} C F ec_h0 M inst inst_1) β xs) (@ec57440_2331_1_80.{ec_u} C F M (ec57440_2331_1_153.{ec_u} C F M xs)) hx)) (@ec57440_2331_1_74.{ec_u} C F M (ec57440_2331_1_155.{ec_u} C F ec_h0 M p β xs) (ec57440_2331_1_151.{ec_u} C F ec_h0 M inst inst_1 p β xs) (ec57440_2331_1_154.{ec_u} C F ec_h0 M) (ec57440_2331_1_76.{ec_u} C F ec_h0 M ticket_3 inst inst_1 p β xs) hp))) X left)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_157.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec57440_2331_1_64.{ec_u} C F ec_h0) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_34.{ec_u} C M q) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (k : OAI.NumberTheory.EffectiveVojta.Coeff) (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatchOff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M k) (ec57440_2331_1_34.{ec_u} C M q) (ec57440_2331_1_32.{ec_u} C M p) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs)))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_34.{ec_u} C M q) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (k : OAI.NumberTheory.EffectiveVojta.Coeff) (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatchOff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M k) (ec57440_2331_1_34.{ec_u} C M q) (ec57440_2331_1_32.{ec_u} C M p) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec57440_2331_1_68.{ec_u} C F ec_h0 (ec57440_2331_1_67.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_158.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec57440_2331_1_64.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_34.{ec_u} C M q) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (k : OAI.NumberTheory.EffectiveVojta.Coeff) (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatchOff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M k) (ec57440_2331_1_34.{ec_u} C M q) (ec57440_2331_1_32.{ec_u} C M p) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs)))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec57440_2331_1_69.{ec_u} C F ec_h0 (ec57440_2331_1_156.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_159.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_34.{ec_u} C M q) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (k : OAI.NumberTheory.EffectiveVojta.Coeff) (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatchOff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M k) (ec57440_2331_1_34.{ec_u} C M q) (ec57440_2331_1_32.{ec_u} C M p) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec57440_2331_1_157.{ec_u} C F ec_h0 (ec57440_2331_1_158.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_160.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_34.{ec_u} C M q) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (k : OAI.NumberTheory.EffectiveVojta.Coeff) (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatchOff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M k) (ec57440_2331_1_34.{ec_u} C M q) (ec57440_2331_1_32.{ec_u} C M p) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs)))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_34.{ec_u} C M q) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (k : OAI.NumberTheory.EffectiveVojta.Coeff) (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatchOff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M k) (ec57440_2331_1_34.{ec_u} C M q) (ec57440_2331_1_32.{ec_u} C M p) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs)))) (@OAI.NumberTheory.EffectiveVojta.Coeff.shadow.{ec_u} C F ec_h0) (ec57440_2331_1_159.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec57440_2331_1_161.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (k : OAI.NumberTheory.EffectiveVojta.Coeff) (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatchOff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M k) (ec57440_2331_1_34.{ec_u} C M q) (ec57440_2331_1_32.{ec_u} C M p) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatch.{ec_u} C M F ec_h0 (ec57440_2331_1_34.{ec_u} C M q) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.EqPatch.Holds q (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec57440_2331_1_32.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (k : OAI.NumberTheory.EffectiveVojta.Coeff) (q : OAI.NumberTheory.EffectiveVojta.EqPatch) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (X : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.eqPatchOff.{ec_u} C M F ec_h0 (ec57440_2331_1_26.{ec_u} C M k) (ec57440_2331_1_34.{ec_u} C M q) (ec57440_2331_1_32.{ec_u} C M p) β X) (@Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) fun (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ And (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec57440_2331_1_7.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) X) (@OAI.NumberTheory.EffectiveVojta.CutSolver.Off k q p (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) β xs))) (@OAI.NumberTheory.EffectiveVojta.EqPatch.shadow.{ec_u} C F ec_h0) (ec57440_2331_1_160.{ec_u} C F ec_h0)

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_CutSolver_Feasibility
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.abs_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.fold_sup_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.nsmul_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.sum_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.sup'_apply _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_add _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_smul _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_sup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_inv _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_one _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_nsmul _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_sum _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rejection of feasible exceptional equations

Suppose a patch contains a point outside the proposed zero locus over every
algebraically closed extension of ℚ. Transfer to the interpreted algebraic closure
then establishes validity of the equation internally. Rejection therefore yields
a counterexample with the required slack, uniformly in the input codes.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
open ManySortedModel

universe u
variable {C : Type u}

/-- Hypothesis ensuring shadows see this cut as valid. -/
def Feasible (k : Coeff) (q : EqPatch) (p : Poly) : Prop :=
  ∀ (T : Type) [Field T] [CharZero T] [IsAlgClosed T],
    ∃ β : T, ∃ xs, Off k q p β xs

variable {L G : Type} {F : Fam C} [∀ c, Field (F c)] (D : Ctx L G F)

/-- Interpretation over a standard context at a valid cut. -/
theorem reject_at (c : C) (k : Coeff) (rows : List (EqPatch × L)) (g : G)
    (j : ℕ) (q : EqPatch) (l : L) (p : Poly) (n : ℕ)
    (h : j < rows.length ∧ rows.getD j (q, l) = (q, l)) (hv : Valid k q p) :
    D.Reject c ((k, rows), g) ((j, p), n) ↔
    Off k q p (D.β c) (D.xs c) ∧ n ≤ D.slack c ∧ D.Bad c l g := by
  have e : rows[j]? = some (q, l) := by
    refine List.getElem?_eq_some_iff.mpr ⟨h.1, ?_⟩
    have hg := h.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1] at hg
    exact hg
  simp [Reject, e, hv]

variable [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G]

/-- Interpretation of rejection at feasible candidates. -/
def Reliable (M : ManySortedModel C) : Prop :=
  ∃ (_ : M.Basic) (_ : M.FieldLaws F),
  Function.Injective (M.list (A := F)) ∧
  ∀ (k : Coeff) (rows : List (EqPatch × L)) (g : G)
    (j : ℕ) (q : EqPatch) (l : L) (p : Poly) (n : ℕ),
    rows[j]? = some (q, l) → Feasible k q p →
    (M.test D.Reject ((k, rows), g) ((j, p), n) ↔
      (∃ xs, M.list xs = D.iXs M ∧ Off k q p (D.iBeta M) xs) ∧
      (n : M.N) ≤ D.iSlack M ∧ D.iBad M (M.quote l) (M.quote g))

variable [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G]

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_0 :
    Primcodable.{0} Nat :=
  @Primcodable.ofDenumerable.{0} Nat Denumerable.nat

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_1 :
    Nat → Nat :=
  @Nat.cast.{0} Nat instNatCastNat

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_2.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_3 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_4 :
    Nonempty.{1} Nat :=
  @instNonemptyOfInhabited.{1} Nat instInhabitedNat

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_5.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_6.{ec_u} :
    (C : Type ec_u) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.EqPatch → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.EqPatch → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.EqPatch

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_7 :
    Nonempty.{1} Int :=
  @instNonemptyOfInhabited.{1} Int Int.instInhabited

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_8 :
    (L : Type) → OAI.NumberTheory.EffectiveVojta.EqPatch → L → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L :=
  fun (L : Type) ↦ @Prod.mk.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_9.{ec_u} :
    (C : Type ec_u) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_10.{ec_u} :
    (C : Type ec_u) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Coeff → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Coeff → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_11 :
    Field.{0} (@AlgebraicClosure.{0} Rat Rat.instField) :=
  @AlgebraicClosure.instField.{0} Rat Rat.instField

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_12.{ec_u} :
    (C : Type ec_u) → (β : Type) → (inst : Primcodable.{0} Nat) → (inst_1 : Primcodable.{0} β) → (inst_2 : Nonempty.{1} Nat) → (inst_3 : Nonempty.{1} β) → (inst_4 : OAI.NumberTheory.EffectiveVojta.Named Nat) → (inst_5 : OAI.NumberTheory.EffectiveVojta.Named β) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C Nat inst inst_2 inst_4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C β inst_1 inst_3 inst_5 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (Prod.{0, 0} Nat β) (@Primcodable.prod.{0, 0} Nat β inst inst_1) (@instNonemptyProd.{0, 0} Nat β inst_2 inst_3) (@OAI.NumberTheory.EffectiveVojta.instNamedProd Nat β inst_4 inst_5) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C Nat

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_13.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_14 :
    Nat → OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly :=
  @Prod.mk.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_15 :
    Primcodable.{0} Int :=
  @Primcodable.ofDenumerable.{0} Int Denumerable.int

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_16.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_17 :
    (L : Type) → List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) → Nat :=
  fun (L : Type) ↦ @List.length.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_18.{ec_u} :
    (C : Type ec_u) → C → Field.{0} (@AlgebraicClosure.{0} Rat Rat.instField) :=
  fun (C : Type ec_u) (c : C) ↦ ec27823_3197_1_11

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_19 :
    (L : Type) → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L → Option.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) :=
  fun (L : Type) ↦ @Option.some.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_20.{ec_u} :
    (C : Type ec_u) → (G : Type) → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named G → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (G : Type) (ec_h2 : Nonempty.{1} G) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C G ec_h2 ec_h4

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_21.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C L ec_h1 ec_h3

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_22 :
    Primcodable.{0} (List.{0} Nat) :=
  @Primcodable.list.{0} Nat ec27823_3197_1_0

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_23 :
    Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly → Nat → Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat :=
  @Prod.mk.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_24 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Int Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_25.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_26 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 47447483829904575266484193) (instOfNatNat (nat_lit 47447483829904575266484193)))

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_27.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (L G : Type) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) ↦ @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.iXs.{ec_u} C L G F D

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_28.{ec_u} :
    (C : Type ec_u) → (L : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → Primcodable.{0} L → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → L → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C L ec_h1 ec_h3) :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h5 : Primcodable.{0} L) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C L ec_h5 ec_h1 ec_h3

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_29.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_16.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_30 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 386767332011054140219595653) (instOfNatNat (nat_lit 386767332011054140219595653)))

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_31.{ec_u} :
    (C : Type ec_u) → (G : Type) → (ec_h2 : Nonempty.{1} G) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → Primcodable.{0} G → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → G → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C G ec_h2 ec_h4) :=
  fun (C : Type ec_u) (G : Type) (ec_h2 : Nonempty.{1} G) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) (ec_h6 : Primcodable.{0} G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C G ec_h6 ec_h2 ec_h4

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_32 :
    (L : Type) → OAI.NumberTheory.EffectiveVojta.Coeff → List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) :=
  fun (L : Type) ↦ @Prod.mk.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_33 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 450130564837341039221557043) (instOfNatNat (nat_lit 450130564837341039221557043)))

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_34.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (L G : Type) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) ↦ @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.iBeta.{ec_u} C L G F D

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_35.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M :=
  fun (C : Type ec_u) (L G : Type) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (D : @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.{ec_u} C L G F) ↦ @OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.iSlack.{ec_u} C L G F D

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_36 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode ec27823_3197_1_24

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_37.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_13.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_38.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C Nat ec27823_3197_1_4 OAI.NumberTheory.EffectiveVojta.instNamedNat

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_39 :
    Nonempty.{1} (List.{0} Nat) :=
  @instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} ec27823_3197_1_4

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_40.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_41.{ec_u} :
    (C : Type ec_u) → (G : Type) → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named G → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (G : Type) (ec_h2 : Nonempty.{1} G) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_42 :
    (L G : Type) → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) → G → Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G :=
  fun (L G : Type) ↦ @Prod.mk.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_43.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_38.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_44 :
    Nonempty.{1} (Prod.{0, 0} Int Nat) :=
  @instNonemptyProd.{0, 0} Int Nat ec27823_3197_1_7 ec27823_3197_1_4

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_45.{ec_u} :
    (C : Type ec_u) → (G : Type) → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named G → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (G : Type) (ec_h2 : Nonempty.{1} G) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ ec27823_3197_1_41.{ec_u} C G ec_h2 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_46 :
    Primcodable.{0} (Prod.{0, 0} Int Nat) :=
  @Primcodable.prod.{0, 0} Int Nat ec27823_3197_1_15 ec27823_3197_1_0

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_47.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C Nat ec27823_3197_1_4 OAI.NumberTheory.EffectiveVojta.instNamedNat) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C Nat ec27823_3197_1_0 ec27823_3197_1_4 OAI.NumberTheory.EffectiveVojta.instNamedNat

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_48.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F (ec27823_3197_1_37.{ec_u} C F)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_49 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode ec27823_3197_1_46

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_50.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_10.{ec_u} C (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) from inferInstance) ec27823_3197_1_36

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_51.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_50.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_52 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} ec27823_3197_1_44

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_53 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec27823_3197_1_3 ec27823_3197_1_36

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_54 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec27823_3197_1_53

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_55 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @Primcodable.prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec27823_3197_1_22 ec27823_3197_1_49

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_56 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly ec27823_3197_1_54

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_57 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat OAI.NumberTheory.EffectiveVojta.Poly OAI.NumberTheory.EffectiveVojta.instNamedNat ec27823_3197_1_54

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_58.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_9.{ec_u} C (show Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) from inferInstance) ec27823_3197_1_54

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_59.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_10.{ec_u} C ec27823_3197_1_52 ec27823_3197_1_36

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_60 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec27823_3197_1_39 ec27823_3197_1_52

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_61.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_58.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_62 :
    Primcodable.{0} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @Primcodable.list.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec27823_3197_1_55

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_63.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.mk.{ec_u} C (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 309666120180224125453370141) (instOfNatNat (nat_lit 309666120180224125453370141)))) (fun (x : C) ↦ @AlgebraicClosure.{0} Rat Rat.instField) fun (x : C) ↦ @inferInstance.{0} (Nonempty.{1} (@AlgebraicClosure.{0} Rat Rat.instField)) (@instNonemptyOfInhabited.{1} (@AlgebraicClosure.{0} Rat Rat.instField) (@AlgebraicClosure.instInhabited.{0} Rat Rat.instField))

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_64 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) OAI.NumberTheory.EffectiveVojta.instNamedNat ec27823_3197_1_56

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_65 :
    (L : Type) → List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) → Nat → Option.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) :=
  fun (L : Type) ↦ @GetElem?.getElem?.{0, 0, 0} (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) Nat (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) (fun (as : List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) (i : Nat) ↦ @LT.lt.{0} Nat instLTNat i (ec27823_3197_1_17 L as)) (@List.instGetElem?NatLtLength.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_66.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec27823_3197_1_63.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_67 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Poly ec27823_3197_1_62

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_68 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat ec27823_3197_1_57 OAI.NumberTheory.EffectiveVojta.instNamedNat

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_69.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_2.{ec_u} C (ec27823_3197_1_59.{ec_u} C) (ec27823_3197_1_5.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_70.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_6.{ec_u} C (show Nonempty.{1} (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) from inferInstance) ec27823_3197_1_64

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_71 :
    (L : Type) → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) :=
  fun (L : Type) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.EqPatch L ec27823_3197_1_64 ec_h3

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_72 :
    Primcodable.{0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Primcodable.prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly ec27823_3197_1_0 ec27823_3197_1_62

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_73.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_66.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_74 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} ec27823_3197_1_60

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_75.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_70.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_76 :
    Primcodable.{0} (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @Primcodable.prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec27823_3197_1_0 ec27823_3197_1_67

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_77.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff ec27823_3197_1_52 ec27823_3197_1_36) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff ec27823_3197_1_49 ec27823_3197_1_52 ec27823_3197_1_36

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_78 :
    (L : Type) → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) :=
  fun (L : Type) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) (ec27823_3197_1_71 L ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_79 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} ec27823_3197_1_74

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_80.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec27823_3197_1_61.{ec_u} C (ec27823_3197_1_48.{ec_u} C F)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_81 :
    Nonempty.{1} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) :=
  @instNonemptyProd.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly ec27823_3197_1_4 ec27823_3197_1_74

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_82 :
    (L : Type) → Primcodable.{0} L → Primcodable.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) :=
  fun (L : Type) (ec_h5 : Primcodable.{0} L) ↦ @Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L ec27823_3197_1_76 ec_h5

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_83 :
    Primcodable.{0} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat) :=
  @Primcodable.prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat ec27823_3197_1_72 ec27823_3197_1_0

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_84 :
    Nonempty.{1} (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  @instNonemptyProd.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec27823_3197_1_4 ec27823_3197_1_79

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_85 :
    (L : Type) → Primcodable.{0} L → Primcodable.{0} (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) :=
  fun (L : Type) (ec_h5 : Primcodable.{0} L) ↦ @Primcodable.list.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) (ec27823_3197_1_82 L ec_h5)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_86 :
    Nonempty.{1} (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat) :=
  @instNonemptyProd.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat ec27823_3197_1_81 ec27823_3197_1_4

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_87 :
    ∀ (L : Type), Nonempty.{1} L → Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) :=
  fun (L : Type) (ec_h1 : Nonempty.{1} L) ↦ @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L ec27823_3197_1_84 ec_h1

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_88 :
    (L : Type) → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) :=
  fun (L : Type) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) ec27823_3197_1_36 (ec27823_3197_1_78 L ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_89.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode ec27823_3197_1_46) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} ec27823_3197_1_44) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode ec27823_3197_1_24) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C OAI.NumberTheory.EffectiveVojta.RatCode ec27823_3197_1_46 ec27823_3197_1_44 ec27823_3197_1_24 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C Int Nat ec27823_3197_1_15 ec27823_3197_1_0 ec27823_3197_1_7 ec27823_3197_1_4 OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeInt.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{ec_u} C))

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_90 :
    ∀ (L : Type), Nonempty.{1} L → Nonempty.{1} (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) :=
  fun (L : Type) (ec_h1 : Nonempty.{1} L) ↦ @instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) List.instMonad.{0} (ec27823_3197_1_87 L ec_h1)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_91.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_9.{ec_u} C ec27823_3197_1_74 ec27823_3197_1_54

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_92 :
    (L G : Type) → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named G → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G) :=
  fun (L G : Type) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.instNamedProd (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G (ec27823_3197_1_88 L ec_h3) ec_h4

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_93.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_63.{ec_u} C) (ec27823_3197_1_73.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_94 :
    (L : Type) → Primcodable.{0} L → Primcodable.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) :=
  fun (L : Type) (ec_h5 : Primcodable.{0} L) ↦ @Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) ec27823_3197_1_49 (ec27823_3197_1_85 L ec_h5)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_95.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec27823_3197_1_38.{ec_u} C) (ec27823_3197_1_91.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_96.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) ec27823_3197_1_81 ec27823_3197_1_57

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_97.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec27823_3197_1_75.{ec_u} C (ec27823_3197_1_80.{ec_u} C F)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_98 :
    (L G : Type) → Primcodable.{0} L → Primcodable.{0} G → Primcodable.{0} (Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G) :=
  fun (L G : Type) (ec_h5 : Primcodable.{0} L) (ec_h6 : Primcodable.{0} G) ↦ @Primcodable.prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G (ec27823_3197_1_94 L ec_h5) ec_h6

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_99.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_6.{ec_u} C ec27823_3197_1_84 ec27823_3197_1_64

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_100 :
    ∀ (L : Type), Nonempty.{1} L → Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) :=
  fun (L : Type) (ec_h1 : Nonempty.{1} L) ↦ @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) ec27823_3197_1_52 (ec27823_3197_1_90 L ec_h1)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_101.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec27823_3197_1_96.{ec_u} C) (ec27823_3197_1_38.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_102.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.CutSolver.Answer ec27823_3197_1_86 ec27823_3197_1_68

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_103.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec27823_3197_1_99.{ec_u} C) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_104.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec27823_3197_1_74 ec27823_3197_1_54) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec27823_3197_1_62 ec27823_3197_1_74 ec27823_3197_1_54

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
theorem ec27823_3197_1_105 :
    ∀ (L G : Type), Nonempty.{1} L → Nonempty.{1} G → Nonempty.{1} (Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G) :=
  fun (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) ↦ @instNonemptyProd.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G (ec27823_3197_1_100 L ec_h1) ec_h2

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_106.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) (ec27823_3197_1_87 L ec_h1) (ec27823_3197_1_71 L ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_107.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_102.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_108.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat) ec27823_3197_1_86 ec27823_3197_1_68

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_109.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_43.{ec_u} C (ec27823_3197_1_101.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_110.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec27823_3197_1_106.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_111.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_61.{ec_u} C (ec27823_3197_1_93.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_112.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ ec27823_3197_1_40.{ec_u} C L ec_h1 ec_h3 (ec27823_3197_1_103.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_113.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_110.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_114.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) (ec27823_3197_1_90 L ec_h1) (ec27823_3197_1_78 L ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_115.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) ec27823_3197_1_81 ec27823_3197_1_57) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) ec27823_3197_1_72 ec27823_3197_1_81 ec27823_3197_1_57

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_116.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_2.{ec_u} C (ec27823_3197_1_99.{ec_u} C) (ec27823_3197_1_69.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_117.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.EqPatch → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.EqPatch ec27823_3197_1_84 ec27823_3197_1_64) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.EqPatch ec27823_3197_1_76 ec27823_3197_1_84 ec27823_3197_1_64

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_118.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec27823_3197_1_116.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec27823_3197_1_116.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec27823_3197_1_116.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_119.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_75.{ec_u} C (ec27823_3197_1_111.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_120.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.CutSolver.Answer → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.CutSolver.Answer ec27823_3197_1_86 ec27823_3197_1_68) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.CutSolver.Answer ec27823_3197_1_83 ec27823_3197_1_86 ec27823_3197_1_68

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_121.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec27823_3197_1_59.{ec_u} C) (ec27823_3197_1_114.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_122.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_91.{ec_u} C) (ec27823_3197_1_95.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_123.{ec_u} :
    (C : Type ec_u) → (L : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → Primcodable.{0} L → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) (ec27823_3197_1_87 L ec_h1) (ec27823_3197_1_71 L ec_h3)) :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h5 : Primcodable.{0} L) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) (ec27823_3197_1_82 L ec_h5) (ec27823_3197_1_87 L ec_h1) (ec27823_3197_1_71 L ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_124.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat) ec27823_3197_1_86 ec27823_3197_1_68) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (Prod.{0, 0} (Prod.{0, 0} Nat OAI.NumberTheory.EffectiveVojta.Poly) Nat) ec27823_3197_1_83 ec27823_3197_1_86 ec27823_3197_1_68

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_125.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) (ec27823_3197_1_100 L ec_h1) (ec27823_3197_1_88 L ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_126.{ec_u} :
    (C : Type ec_u) → (L G : Type) → Nonempty.{1} L → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named G → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec27823_3197_1_125.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_127.{ec_u} :
    (C : Type ec_u) → (L : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → Primcodable.{0} L → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) (ec27823_3197_1_90 L ec_h1) (ec27823_3197_1_78 L ec_h3)) :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h5 : Primcodable.{0} L) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) (ec27823_3197_1_85 L ec_h5) (ec27823_3197_1_90 L ec_h1) (ec27823_3197_1_78 L ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_128.{ec_u} :
    (C : Type ec_u) → (L G : Type) → Nonempty.{1} L → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named G → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ ec27823_3197_1_41.{ec_u} C G ec_h2 ec_h4 (ec27823_3197_1_126.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_129.{ec_u} :
    (C : Type ec_u) → (L G : Type) → Nonempty.{1} L → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named G → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (OAI.NumberTheory.EffectiveVojta.CutSolver.Instance L G) (ec27823_3197_1_105 L G ec_h1 ec_h2) (ec27823_3197_1_92 L G ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_130.{ec_u} :
    (C : Type ec_u) → (L G : Type) → Nonempty.{1} L → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named G → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G) (ec27823_3197_1_105 L G ec_h1 ec_h2) (ec27823_3197_1_92 L G ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_131.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_2.{ec_u} C (ec27823_3197_1_91.{ec_u} C) (ec27823_3197_1_116.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_132.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec27823_3197_1_131.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec27823_3197_1_131.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec27823_3197_1_131.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_133.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_106.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_106.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_134.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_25.{ec_u} C (ec27823_3197_1_131.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_135.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec27823_3197_1_134.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec27823_3197_1_134.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec27823_3197_1_134.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_136.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ ec27823_3197_1_16.{ec_u} C (ec27823_3197_1_133.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_137.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) (@Primcodable.list.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec27823_3197_1_55) (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} ec27823_3197_1_60) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec27823_3197_1_53) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec27823_3197_1_55 ec27823_3197_1_60 ec27823_3197_1_53 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec27823_3197_1_22 ec27823_3197_1_49 ec27823_3197_1_39 ec27823_3197_1_52 ec27823_3197_1_3 ec27823_3197_1_36 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C Nat ec27823_3197_1_0 ec27823_3197_1_4 OAI.NumberTheory.EffectiveVojta.instNamedNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{ec_u} C)) (ec27823_3197_1_89.{ec_u} C))

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_138.{ec_u} :
    (C : Type ec_u) → (L : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → Primcodable.{0} L → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) (ec27823_3197_1_100 L ec_h1) (ec27823_3197_1_88 L ec_h3)) :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h5 : Primcodable.{0} L) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) (ec27823_3197_1_94 L ec_h5) (ec27823_3197_1_100 L ec_h1) (ec27823_3197_1_88 L ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_139.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_114.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_121.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_140.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → Primcodable.{0} L → Primcodable.{0} G → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G) (ec27823_3197_1_105 L G ec_h1 ec_h2) (ec27823_3197_1_92 L G ec_h3 ec_h4)) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) (ec_h5 : Primcodable.{0} L) (ec_h6 : Primcodable.{0} G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (Prod.{0, 0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Coeff (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L))) G) (ec27823_3197_1_98 L G ec_h5 ec_h6) (ec27823_3197_1_105 L G ec_h1 ec_h2) (ec27823_3197_1_92 L G ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_141.{ec_u} :
    (C : Type ec_u) → (L G : Type) → Nonempty.{1} L → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named G → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_129.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (ec27823_3197_1_107.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_142.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ ec27823_3197_1_2.{ec_u} C (ec27823_3197_1_114.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_134.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_143.{ec_u} :
    (C : Type ec_u) → (L : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec27823_3197_1_142.{ec_u} C L ec_h1 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec27823_3197_1_142.{ec_u} C L ec_h1 ec_h3)) A :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec27823_3197_1_142.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_144.{ec_u} :
    (C : Type ec_u) → (L : Type) → Nonempty.{1} L → OAI.NumberTheory.EffectiveVojta.Named L → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ ec27823_3197_1_2.{ec_u} C (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_142.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_145.{ec_u} :
    (C : Type ec_u) → (L : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec27823_3197_1_144.{ec_u} C L ec_h1 ec_h3) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec27823_3197_1_144.{ec_u} C L ec_h1 ec_h3)) A :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec27823_3197_1_144.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_146.{ec_u} :
    (C : Type ec_u) → (L G : Type) → Nonempty.{1} L → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named G → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ ec27823_3197_1_2.{ec_u} C (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4) (ec27823_3197_1_144.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_147.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec27823_3197_1_146.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec27823_3197_1_146.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)) A :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec27823_3197_1_146.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_148.{ec_u} :
    (C : Type ec_u) → (L G : Type) → Nonempty.{1} L → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named G → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ ec27823_3197_1_25.{ec_u} C (ec27823_3197_1_146.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_149.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_150.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_151.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_152.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)) A :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_153.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_154.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_155.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_156.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @ec27823_3197_1_154.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_157.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @ec27823_3197_1_150.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_158.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @ec27823_3197_1_156.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_159.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @ec27823_3197_1_154.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_160.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @ec27823_3197_1_154.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_161.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_38.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (ec27823_3197_1_38.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @ec27823_3197_1_154.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (ec27823_3197_1_38.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_162.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec27823_3197_1_29.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (ec27823_3197_1_29.{ec_u} C) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @ec27823_3197_1_156.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (ec27823_3197_1_29.{ec_u} C)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_163.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec27823_3197_1_16.{ec_u} C (ec27823_3197_1_29.{ec_u} C)) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (ec27823_3197_1_16.{ec_u} C (ec27823_3197_1_29.{ec_u} C)) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ ec27823_3197_1_151.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (ec27823_3197_1_16.{ec_u} C (ec27823_3197_1_29.{ec_u} C))

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_164.{ec_u} :
    (C : Type ec_u) → (L G : Type) → Nonempty.{1} L → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named G → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ ec27823_3197_1_2.{ec_u} C (ec27823_3197_1_63.{ec_u} C) (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_165.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec27823_3197_1_164.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec27823_3197_1_164.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)) A :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec27823_3197_1_164.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_166.{ec_u} :
    (C : Type ec_u) → (L G : Type) → Nonempty.{1} L → Nonempty.{1} G → OAI.NumberTheory.EffectiveVojta.Named L → OAI.NumberTheory.EffectiveVojta.Named G → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ ec27823_3197_1_2.{ec_u} C (ec27823_3197_1_66.{ec_u} C) (ec27823_3197_1_164.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_167.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_166.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_166.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_166.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec27823_3197_1_166.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_168.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec27823_3197_1_166.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_166.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) A :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec27823_3197_1_166.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_169.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (Prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) (@Primcodable.prod.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec27823_3197_1_0 ec27823_3197_1_67) (@instNonemptyProd.{0, 0} Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec27823_3197_1_4 ec27823_3197_1_79) (@OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) OAI.NumberTheory.EffectiveVojta.instNamedNat ec27823_3197_1_56) :=
  fun (C : Type ec_u) ↦ ec27823_3197_1_12.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec27823_3197_1_0 ec27823_3197_1_67 ec27823_3197_1_4 ec27823_3197_1_79 OAI.NumberTheory.EffectiveVojta.instNamedNat ec27823_3197_1_56 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec27823_3197_1_62 ec27823_3197_1_74 ec27823_3197_1_54 (ec27823_3197_1_137.{ec_u} C))

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_170.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec27823_3197_1_110.{ec_u} C L ec_h1 ec_h3) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (ec27823_3197_1_110.{ec_u} C L ec_h1 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) B :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @ec27823_3197_1_154.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (ec27823_3197_1_110.{ec_u} C L ec_h1 ec_h3)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_171.{ec_u} :
    (C : Type ec_u) → (L : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h5 : Primcodable.{0} L) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) (@Primcodable.prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L ec27823_3197_1_76 ec_h5) (@instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L ec27823_3197_1_84 ec_h1) (@OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.EqPatch L ec27823_3197_1_64 ec_h3) :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h5 : Primcodable.{0} L) (ec_h8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C OAI.NumberTheory.EffectiveVojta.EqPatch L ec27823_3197_1_76 ec_h5 ec27823_3197_1_84 ec_h1 ec27823_3197_1_64 ec_h3 (ec27823_3197_1_169.{ec_u} C) ec_h8

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_172.{ec_u} :
    (C : Type ec_u) → (L : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h5 : Primcodable.{0} L) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L)) (@Primcodable.list.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) (ec27823_3197_1_82 L ec_h5)) (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) List.instMonad.{0} (ec27823_3197_1_87 L ec_h1)) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) (ec27823_3197_1_71 L ec_h3)) :=
  fun (C : Type ec_u) (L : Type) (ec_h1 : Nonempty.{1} L) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h5 : Primcodable.{0} L) (ec_h8 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C L ec_h5 ec_h1 ec_h3) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.EqPatch L) (ec27823_3197_1_82 L ec_h5) (ec27823_3197_1_87 L ec_h1) (ec27823_3197_1_71 L ec_h3) (ec27823_3197_1_171.{ec_u} C L ec_h1 ec_h3 ec_h5 ec_h8)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_173.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @ec27823_3197_1_156.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec27823_3197_1_151.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (ec27823_3197_1_16.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 489419801062688034669203832) (instOfNatNat (nat_lit 489419801062688034669203832)))) fun (c : C) (n : Nat) ↦ @Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instNatCastNat n)

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_174.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @ec27823_3197_1_150.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4) (@ec27823_3197_1_147.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec27823_3197_1_144.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4)))

omit [∀ c, Field (F c)] [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G] [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G] in
@[reducible, expose] noncomputable def ec27823_3197_1_175.{ec_u} :
    (C : Type ec_u) → (L G : Type) → (ec_h1 : Nonempty.{1} L) → (ec_h2 : Nonempty.{1} G) → (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) → (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec27823_3197_1_148.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) :=
  fun (C : Type ec_u) (L G : Type) (ec_h1 : Nonempty.{1} L) (ec_h2 : Nonempty.{1} G) (ec_h3 : OAI.NumberTheory.EffectiveVojta.Named L) (ec_h4 : OAI.NumberTheory.EffectiveVojta.Named G) ↦ @ec27823_3197_1_150.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (@ec27823_3197_1_147.{ec_u} C L G ec_h1 ec_h2 ec_h3 ec_h4 (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec27823_3197_1_145.{ec_u} C L ec_h1 ec_h3 (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_20.{ec_u} C G ec_h2 ec_h4) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec27823_3197_1_142.{ec_u} C L ec_h1 ec_h3) (ec27823_3197_1_21.{ec_u} C L ec_h1 ec_h3))))

end OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
end
end
end

section
-- module Solutions.OAIQ844VE.NumberTheory_EffectiveVojta_CutSolver_Feasibility
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Auxiliary proofs of OAI.NumberTheory.EffectiveVojta.CutSolver.Feasibility's original definitions, named here because the de-meta'd
definitions no longer make them (oai-demeta auxfix.py). -/

section

theorem _root_.ecaux87800_1 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) ecaux87800_0)

end
end


