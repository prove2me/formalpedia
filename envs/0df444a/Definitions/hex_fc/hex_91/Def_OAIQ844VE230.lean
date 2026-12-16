-- Prove2me | Definitions.hex_fc.hex_91.Def_OAIQ844VE230
-- name    : OAIQ844VE230
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:51:15.157056+00:00
-- url     : https://prove2.me/theorems/fc9100ae-4f53-509a-8cfe-083cadc9af66
-- title:
--   Definitions bundle OAIQ844VE230 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1002 declarations of OpenAI's Lean: 998 definitions, 2 inductive types or structures and 2 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_0`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_1`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_10`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_101`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_103`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_104`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_107`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_11`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_111`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_113`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_114`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_12`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_120`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_121`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_122`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_123`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_125`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_127`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_13`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_130`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_131`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_133`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_135`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_138`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_14`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_141`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_142`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_143`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_144`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_147`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_15`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_150`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_152`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_154`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_17`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_170`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_171`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_172`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_174`, `OAI.NumberTheory.Transcendence.Effective.ec23793_13752_1_175` and 960 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Geometry_HeightCosts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Geometry/HeightCosts.lean), [`Transcendence_Eff_Arithmetic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/Arithmetic.lean), [`Transcendence_Eff_Finsupp`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/Finsupp.lean), [`Transcendence_RingSh_Restriction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/RingSh/Restriction.lean), [`Vojta_Geometry_Logarithmic_BundleCriterion`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Logarithmic/BundleCriterion.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE214` and `OAIQ844VE215` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE247`, `OAIQ844VE248` and `OAIQ844VE259`; the proof of `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_setBit_s844`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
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
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.QuasiAffine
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
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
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
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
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
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_05.hex_3e.Def_OAIQ844VE214
import Definitions.hex_3b.hex_dc.Def_OAIQ844VE215

section
-- module Solutions.OAIQ844VE.Transcendence_RingSh_Restriction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp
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

open TopSite

namespace RingSh.Realization

variable {R : RingSh.{0, v} (TopSite X)} {R' : Sheaf (Opens.grothendieckTopology X) RingCat}
variable (e : Realization R R')

def onSetFunctor (R : RingSh.{0, v} (TopSite X)) (U : Set X) :
    ModSh.{0, v, w} R ⥤ ModSh.{0, v, w} (R.onSet U) where
  obj M := M.onSet U
  map f := {
    stalk x := ModSh.Hom.stalk f x
    good := (TopSite.subtype U).pull_map (ModSh.Hom.good f) }
  map_id _ := rfl
  map_comp _ _ := rfl

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_HeightCosts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frame prices

If `x` is centered at `z`, then a nonvanishing section regular at `z.support` has
(trimmed) log size at most that of a local frame. This is enough to
identify `Price` for generating tuples. Prices for tensor quotients
follow, as does descent along a proper morphism.
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Geometry
open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
  {X Y : Scheme.{0}} {x : X.pt (M.ty F)} {v : M.Place F}

variable {z : X.pt v.O} {L : X.Line} {s : X.Raw} {u : X.Rawˣ}

lemma trim_eval_le_frame
    (hz : z.map (algebraMap v.O (M.ty F)) = x)
    (hs : L.RegAt z.support s) (hs' : x.eval s ≠ 0)
    (hu : L.RegAt z.support u.val) :
    v.trim (M.logAbs (x.eval s) v) ≤ v.trim (M.logAbs (x.eval u) v) := by
  let t := (u⁻¹).val * s
  have ht : X.RegAt z.support t := hu.frame_iff'.mp hs
  have ht' : x.eval t ≠ 0 := by
    unfold t; rw [map_mul]
    exact mul_ne_zero (eval_unit_ne_zero x _) hs'
  rw [← show u.val * t = s from u.mul_inv_cancel_left s, map_mul,
    M.logAbs_mul (eval_unit_ne_zero x _) ht', Cost.add_apply, map_add]
  refine add_le_of_nonpos_right (v.mem_O.mp ?_)
  rw [← hz, z.eval_map_of_reg _ _ ht]
  exact (z.eval t).property

lemma trim_eval_eq_frame
    (hz : z.map (algebraMap v.O (M.ty F)) = x)
    (hs : L.RegAt z.support s) (hs' : IsUnit (s z.support))
    (hu : L.RegAt z.support u.val) :
    x.eval s ≠ 0 ∧ v.trim (M.logAbs (x.eval s) v) = v.trim (M.logAbs (x.eval u) v) := by
  let t := (u⁻¹).val * s
  have ht : X.RegAt z.support t := hu.frame_iff'.mp hs
  obtain ⟨ht', h⟩ := trim_eval_unit hz ht
    ((Pi.isUnit_iff.mp (u⁻¹).isUnit z.support).mul hs')
  rw [← show u.val * t = s from u.mul_inv_cancel_left s, map_mul,
    M.logAbs_mul (eval_unit_ne_zero x _) ht', Cost.add_apply, map_add, h, add_zero]
  exact ⟨mul_ne_zero (eval_unit_ne_zero x _) ht', rfl⟩

open Vojta Vojta.Comparison

end OAI.NumberTheory.EffectiveVojta.Geometry
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Arithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective arithmetic

The usual arithmetic on naturals, integers, rationals; casts; rational
algebra map; integer powers; rounding.

As usual, natural numbers use `Eff`'s standard representation (partial
recursive programs producing them), integers are via positive/negative
parts and rationals via numerator and denominator.

Rational casts: `eff` knows rational casts to division rings and rational
algebra maps into division rings. See also `can_algebraMap_rat_enum`
(for enumerable ℚ-algebras; not automatic).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v

/-! ## Some more operations on naturals -/

/-! ## Integers -/

@[reducible] noncomputable def ec23793_2611_1_584 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_568 x y

@[reducible] noncomputable def ec23793_2611_1_585 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_578 x y

@[reducible] noncomputable def ec23793_2611_1_587 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_580 x y

@[reducible] noncomputable def ec23793_2611_1_588 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_577 x y

@[reducible] noncomputable def ec23793_2611_1_589 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_571 x y

@[reducible] noncomputable def ec23793_2611_1_590 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_574 x y

@[reducible] noncomputable def ec23793_2611_1_591 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_570 x y

@[reducible] noncomputable def ec23793_2611_1_592 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_576 x y

@[reducible] noncomputable def ec23793_2611_1_593 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_573 x y

@[reducible] noncomputable def ec23793_2611_1_594 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_572 x y

@[reducible] noncomputable def ec23793_2611_1_596 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_542 x y

@[reducible] noncomputable def ec23793_2611_1_597 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_546 x y

@[reducible] noncomputable def ec23793_2611_1_598 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_548 x y

@[reducible] noncomputable def ec23793_2611_1_599 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_559 x y

@[reducible] noncomputable def ec23793_2611_1_600 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_558 x y

@[reducible] noncomputable def ec23793_2611_1_601 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_550 x y

@[reducible] noncomputable def ec23793_2611_1_603 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_553 x y

@[reducible] noncomputable def ec23793_2611_1_604 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_541 x y

@[reducible] noncomputable def ec23793_2611_1_605 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_539 x y

@[reducible] noncomputable def ec23793_2611_1_609 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_604 x y

@[reducible] noncomputable def ec23793_2611_1_610 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_603 x y

@[reducible] noncomputable def ec23793_2611_1_611 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_601 x y

@[reducible] noncomputable def ec23793_2611_1_612 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_599 x y

@[reducible] noncomputable def ec23793_2611_1_613 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_600 x y

@[reducible] noncomputable def ec23793_2611_1_614 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_599 x y

@[reducible] noncomputable def ec23793_2611_1_615 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_605 x y

@[reducible] noncomputable def ec23793_2611_1_616 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_528 x y

@[reducible] noncomputable def ec23793_2611_1_617 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_535 x y

@[reducible] noncomputable def ec23793_2611_1_618 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_491 x y

@[reducible] noncomputable def ec23793_2611_1_619 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_493 x y

@[reducible] noncomputable def ec23793_2611_1_620 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_496 x y

@[reducible] noncomputable def ec23793_2611_1_623 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_532 x y

@[reducible] noncomputable def ec23793_2611_1_624 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_475 x y

@[reducible] noncomputable def ec23793_2611_1_626 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_501 x y

@[reducible] noncomputable def ec23793_2611_1_627 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_476 x y

@[reducible] noncomputable def ec23793_2611_1_629 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_511 x y

@[reducible] noncomputable def ec23793_2611_1_630 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_516 x y

@[reducible] noncomputable def ec23793_2611_1_632 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_517 x y

@[reducible] noncomputable def ec23793_2611_1_633 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_488 x y

@[reducible] noncomputable def ec23793_2611_1_634 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_480 x y

@[reducible] noncomputable def ec23793_2611_1_635 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_492 x y

@[reducible] noncomputable def ec23793_2611_1_636 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_508 x y

@[reducible] noncomputable def ec23793_2611_1_637 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_523 x y

@[reducible] noncomputable def ec23793_2611_1_638 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_527 x y

@[reducible] noncomputable def ec23793_2611_1_639 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_484 x y

@[reducible] noncomputable def ec23793_2611_1_640 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_522 x y

@[reducible] noncomputable def ec23793_2611_1_641 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_526 x y

@[reducible] noncomputable def ec23793_2611_1_645 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_640 x y

@[reducible] noncomputable def ec23793_2611_1_646 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_617 x y

@[reducible] noncomputable def ec23793_2611_1_647 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_641 x y

@[reducible] noncomputable def ec23793_2611_1_648 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_635 x y

@[reducible] noncomputable def ec23793_2611_1_649 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_636 x y

@[reducible] noncomputable def ec23793_2611_1_650 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_632 x y

@[reducible] noncomputable def ec23793_2611_1_651 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_629 x y

@[reducible] noncomputable def ec23793_2611_1_652 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_626 x y

@[reducible] noncomputable def ec23793_2611_1_654 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_619 x y

@[reducible] noncomputable def ec23793_2611_1_655 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_633 x y

@[reducible] noncomputable def ec23793_2611_1_656 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_618 x y

@[reducible] noncomputable def ec23793_2611_1_657 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_623 x y

@[reducible] noncomputable def ec23793_2611_1_658 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_656 x y

@[reducible] noncomputable def ec23793_2611_1_659 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_647 x y

@[reducible] noncomputable def ec23793_2611_1_660 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_645 x y

@[reducible] noncomputable def ec23793_2611_1_661 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_649 x y

@[reducible] noncomputable def ec23793_2611_1_662 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_650 x y

@[reducible] noncomputable def ec23793_2611_1_663 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_645 x y

@[reducible] noncomputable def ec23793_2611_1_664 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_655 x y

@[reducible] noncomputable def ec23793_2611_1_665 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_652 x y

@[reducible] noncomputable def ec23793_2611_1_666 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_657 x y

@[reducible] noncomputable def ec23793_2611_1_667 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_654 x y

@[reducible] noncomputable def ec23793_2611_1_668 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_651 x y

@[reducible] noncomputable def ec23793_2611_1_669 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_648 x y

@[reducible] noncomputable def ec23793_2611_1_670 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_646 x y

@[reducible] noncomputable def ec23793_2611_1_673 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_624 x y

@[reducible] noncomputable def ec23793_2611_1_674 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_640 x y

@[reducible] noncomputable def ec23793_2611_1_675 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_617 x y

@[reducible] noncomputable def ec23793_2611_1_676 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_641 x y

@[reducible] noncomputable def ec23793_2611_1_677 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_634 x y

@[reducible] noncomputable def ec23793_2611_1_678 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_627 x y

@[reducible] noncomputable def ec23793_2611_1_680 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_632 x y

@[reducible] noncomputable def ec23793_2611_1_681 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_619 x y

@[reducible] noncomputable def ec23793_2611_1_682 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_629 x y

@[reducible] noncomputable def ec23793_2611_1_684 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_618 x y

@[reducible] noncomputable def ec23793_2611_1_687 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_674 x y

@[reducible] noncomputable def ec23793_2611_1_688 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_684 x y

@[reducible] noncomputable def ec23793_2611_1_689 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_681 x y

@[reducible] noncomputable def ec23793_2611_1_690 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_678 x y

@[reducible] noncomputable def ec23793_2611_1_691 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_682 x y

@[reducible] noncomputable def ec23793_2611_1_692 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_674 x y

@[reducible] noncomputable def ec23793_2611_1_693 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_680 x y

@[reducible] noncomputable def ec23793_2611_1_694 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_675 x y

@[reducible] noncomputable def ec23793_2611_1_696 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_427 x y

@[reducible] noncomputable def ec23793_2611_1_697 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_432 x y

@[reducible] noncomputable def ec23793_2611_1_698 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_428 x y

@[reducible] noncomputable def ec23793_2611_1_699 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_422 x y

@[reducible] noncomputable def ec23793_2611_1_700 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_421 x y

@[reducible] noncomputable def ec23793_2611_1_702 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_315 x y

@[reducible] noncomputable def ec23793_2611_1_704 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_434 x y

@[reducible] noncomputable def ec23793_2611_1_705 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_438 x y

@[reducible] noncomputable def ec23793_2611_1_706 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_444 x y

@[reducible] noncomputable def ec23793_2611_1_707 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_415 x y

@[reducible] noncomputable def ec23793_2611_1_711 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_441 x y

@[reducible] noncomputable def ec23793_2611_1_712 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_439 x y

@[reducible] noncomputable def ec23793_2611_1_713 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_449 x y

@[reducible] noncomputable def ec23793_2611_1_717 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_429 x y

@[reducible] noncomputable def ec23793_2611_1_719 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_430 x y

@[reducible] noncomputable def ec23793_2611_1_722 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_407 x y

@[reducible] noncomputable def ec23793_2611_1_723 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_408 x y

@[reducible] noncomputable def ec23793_2611_1_725 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_433 x y

@[reducible] noncomputable def ec23793_2611_1_728 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_310 x y

@[reducible] noncomputable def ec23793_2611_1_729 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_426 x y

@[reducible] noncomputable def ec23793_2611_1_730 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_431 x y

@[reducible] noncomputable def ec23793_2611_1_731 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_440 x y

@[reducible] noncomputable def ec23793_2611_1_733 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_442 x y

@[reducible] noncomputable def ec23793_2611_1_734 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_445 x y

@[reducible] noncomputable def ec23793_2611_1_736 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_443 x y

@[reducible] noncomputable def ec23793_2611_1_737 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_406 x y

@[reducible] noncomputable def ec23793_2611_1_738 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_420 x y

@[reducible] noncomputable def ec23793_2611_1_739 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_447 x y

@[reducible] noncomputable def ec23793_2611_1_740 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_405 x y

@[reducible] noncomputable def ec23793_2611_1_741 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_410 x y

@[reducible] noncomputable def ec23793_2611_1_742 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_409 x y

@[reducible] noncomputable def ec23793_2611_1_743 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_450 x y

@[reducible] noncomputable def ec23793_2611_1_744 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_411 x y

@[reducible] noncomputable def ec23793_2611_1_749 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_738 x y

@[reducible] noncomputable def ec23793_2611_1_750 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_740 x y

@[reducible] noncomputable def ec23793_2611_1_751 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_737 x y

@[reducible] noncomputable def ec23793_2611_1_753 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_743 x y

@[reducible] noncomputable def ec23793_2611_1_754 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_722 x y

@[reducible] noncomputable def ec23793_2611_1_755 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_712 x y

@[reducible] noncomputable def ec23793_2611_1_756 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_725 x y

@[reducible] noncomputable def ec23793_2611_1_758 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_700 x y

@[reducible] noncomputable def ec23793_2611_1_759 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_731 x y

@[reducible] noncomputable def ec23793_2611_1_760 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_711 x y

@[reducible] noncomputable def ec23793_2611_1_761 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_702 x y

@[reducible] noncomputable def ec23793_2611_1_763 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_713 x y

@[reducible] noncomputable def ec23793_2611_1_765 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_705 x y

@[reducible] noncomputable def ec23793_2611_1_766 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_707 x y

@[reducible] noncomputable def ec23793_2611_1_767 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_723 x y

@[reducible] noncomputable def ec23793_2611_1_768 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_699 x y

@[reducible] noncomputable def ec23793_2611_1_770 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_697 x y

@[reducible] noncomputable def ec23793_2611_1_771 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_706 x y

@[reducible] noncomputable def ec23793_2611_1_773 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_729 x y

@[reducible] noncomputable def ec23793_2611_1_775 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_734 x y

@[reducible] noncomputable def ec23793_2611_1_776 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_730 x y

@[reducible] noncomputable def ec23793_2611_1_777 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_741 x y

@[reducible] noncomputable def ec23793_2611_1_781 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_766 x y

@[reducible] noncomputable def ec23793_2611_1_782 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_761 x y

@[reducible] noncomputable def ec23793_2611_1_783 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_775 x y

@[reducible] noncomputable def ec23793_2611_1_784 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_756 x y

@[reducible] noncomputable def ec23793_2611_1_785 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_755 x y

@[reducible] noncomputable def ec23793_2611_1_786 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_749 x y

@[reducible] noncomputable def ec23793_2611_1_787 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_767 x y

@[reducible] noncomputable def ec23793_2611_1_788 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_758 x y

@[reducible] noncomputable def ec23793_2611_1_789 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_751 x y

@[reducible] noncomputable def ec23793_2611_1_790 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_776 x y

@[reducible] noncomputable def ec23793_2611_1_791 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_753 x y

@[reducible] noncomputable def ec23793_2611_1_793 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_760 x y

@[reducible] noncomputable def ec23793_2611_1_794 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_759 x y

@[reducible] noncomputable def ec23793_2611_1_795 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_777 x y

@[reducible] noncomputable def ec23793_2611_1_796 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_754 x y

@[reducible] noncomputable def ec23793_2611_1_798 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_771 x y

@[reducible] noncomputable def ec23793_2611_1_799 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_750 x y

@[reducible] noncomputable def ec23793_2611_1_802 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_768 x y

@[reducible] noncomputable def ec23793_2611_1_803 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_765 x y

@[reducible] noncomputable def ec23793_2611_1_804 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_770 x y

@[reducible] noncomputable def ec23793_2611_1_806 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_796 x y

@[reducible] noncomputable def ec23793_2611_1_807 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_799 x y

@[reducible] noncomputable def ec23793_2611_1_808 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_793 x y

@[reducible] noncomputable def ec23793_2611_1_810 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_784 x y

@[reducible] noncomputable def ec23793_2611_1_812 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_786 x y

@[reducible] noncomputable def ec23793_2611_1_813 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_803 x y

@[reducible] noncomputable def ec23793_2611_1_815 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_783 x y

@[reducible] noncomputable def ec23793_2611_1_817 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_791 x y

@[reducible] noncomputable def ec23793_2611_1_818 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_790 x y

@[reducible] noncomputable def ec23793_2611_1_819 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_782 x y

@[reducible] noncomputable def ec23793_2611_1_820 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_794 x y

@[reducible] noncomputable def ec23793_2611_1_821 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_798 x y

@[reducible] noncomputable def ec23793_2611_1_822 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_802 x y

@[reducible] noncomputable def ec23793_2611_1_823 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_788 x y

@[reducible] noncomputable def ec23793_2611_1_825 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_796 x y

@[reducible] noncomputable def ec23793_2611_1_826 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_785 x y

@[reducible] noncomputable def ec23793_2611_1_827 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_781 x y

@[reducible] noncomputable def ec23793_2611_1_828 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_789 x y

@[reducible] noncomputable def ec23793_2611_1_829 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_787 x y

@[reducible] noncomputable def ec23793_2611_1_830 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_799 x y

@[reducible] noncomputable def ec23793_2611_1_831 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_795 x y

@[reducible] noncomputable def ec23793_2611_1_832 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_804 x y

@[reducible] noncomputable def ec23793_2611_1_834 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_825 x y

@[reducible] noncomputable def ec23793_2611_1_835 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_817 x y

@[reducible] noncomputable def ec23793_2611_1_836 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_827 x y

@[reducible] noncomputable def ec23793_2611_1_837 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_822 x y

@[reducible] noncomputable def ec23793_2611_1_838 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_830 x y

@[reducible] noncomputable def ec23793_2611_1_839 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_826 x y

@[reducible] noncomputable def ec23793_2611_1_840 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_823 x y

@[reducible] noncomputable def ec23793_2611_1_841 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_821 x y

@[reducible] noncomputable def ec23793_2611_1_842 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_830 x y

@[reducible] noncomputable def ec23793_2611_1_843 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_750 x y

@[reducible] noncomputable def ec23793_2611_1_844 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_768 x y

@[reducible] noncomputable def ec23793_2611_1_845 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_763 x y

@[reducible] noncomputable def ec23793_2611_1_846 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_749 x y

@[reducible] noncomputable def ec23793_2611_1_847 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_739 x y

@[reducible] noncomputable def ec23793_2611_1_848 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_738 x y

@[reducible] noncomputable def ec23793_2611_1_849 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_740 x y

@[reducible] noncomputable def ec23793_2611_1_852 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_704 x y

@[reducible] noncomputable def ec23793_2611_1_853 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_733 x y

@[reducible] noncomputable def ec23793_2611_1_854 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_744 x y

@[reducible] noncomputable def ec23793_2611_1_855 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_742 x y

@[reducible] noncomputable def ec23793_2611_1_856 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_696 x y

@[reducible] noncomputable def ec23793_2611_1_857 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_700 x y

@[reducible] noncomputable def ec23793_2611_1_858 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_728 x y

@[reducible] noncomputable def ec23793_2611_1_859 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_736 x y

@[reducible] noncomputable def ec23793_2611_1_860 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_719 x y

@[reducible] noncomputable def ec23793_2611_1_861 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_699 x y

@[reducible] noncomputable def ec23793_2611_1_862 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_698 x y

@[reducible] noncomputable def ec23793_2611_1_865 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_855 x y

@[reducible] noncomputable def ec23793_2611_1_866 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_861 x y

@[reducible] noncomputable def ec23793_2611_1_867 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_859 x y

@[reducible] noncomputable def ec23793_2611_1_868 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_849 x y

@[reducible] noncomputable def ec23793_2611_1_869 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ ec23793_2611_1_849 x y

@[reducible] noncomputable def ec23793_2611_1_870 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_853 x y

@[reducible] noncomputable def ec23793_2611_1_871 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_848 x y

@[reducible] noncomputable def ec23793_2611_1_876 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23793_2611_1_294 token token_1

@[reducible] noncomputable def ec23793_2611_1_877 :
    Int → Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x y : Int) ↦ ec23793_2611_1_318 x y

@[reducible] noncomputable def ec23793_2611_1_878 :
    Int → Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x y : Int) ↦ ec23793_2611_1_333 x y

@[reducible] noncomputable def ec23793_2611_1_879 :
    Int → Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x y : Int) ↦ ec23793_2611_1_319 x y

@[reducible] noncomputable def ec23793_3022_1_0 :
    Nat → Int :=
  @Nat.cast.{0} Int instNatCastInt

@[reducible] noncomputable def ec23793_3022_1_1 :
    Int → Int → Int :=
  @Max.max.{0} Int Int.instMax

@[reducible] noncomputable def ec23793_3022_1_2 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  @Neg.neg.{0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instNeg

@[reducible] noncomputable def ec23793_3022_1_3 :
    Int → Int :=
  @Neg.neg.{0} Int Int.instNegInt

@[reducible] noncomputable def ec23793_3022_1_4 :
    (Nat → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eInput.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23793_3022_1_5 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Int OAI.NumberTheory.Transcendence.Effective.repInt

@[reducible] noncomputable def ec23793_3022_1_6 :
    Lean.Omega.UpperBound → Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk (@Option.none.{0} Int)

@[reducible] noncomputable def ec23793_3022_1_7 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23793_3022_1_8 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23793_3022_1_10 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))

@[reducible] noncomputable def ec23793_3022_1_11 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec23793_3022_1_12 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))

@[reducible] noncomputable def ec23793_3022_1_13 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 2) (@instOfNat (nat_lit 2))

@[reducible] noncomputable def ec23793_3022_1_18 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec23793_3022_1_11

@[reducible] noncomputable def ec23793_3022_1_19 :
    Lean.Omega.Coeffs → Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk ec23793_3022_1_12

@[reducible] noncomputable def ec23793_3022_1_22 :
    Lean.Omega.Coeffs → Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk ec23793_3022_1_10

@[reducible] noncomputable def ec23793_3022_1_23 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec23793_3022_1_12

@[reducible] noncomputable def ec23793_3022_1_26 :
    Nat → Nat → Nat :=
  @HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat)

@[reducible] noncomputable def ec23793_3022_1_27 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec23793_3022_1_10

@[reducible] noncomputable def ec23793_3022_1_28 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  @HAdd.hAdd.{0, 0, 0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd.{0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)

@[reducible] noncomputable def ec23793_3022_1_29 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  @HSub.hSub.{0, 0, 0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub.{0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub)

@[reducible] noncomputable def ec23793_3022_1_30 :
    Int → Int → Int :=
  @HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub)

@[reducible] noncomputable def ec23793_3022_1_31 :
    Option.{0} Int :=
  @Option.some.{0} Int ec23793_3022_1_12

@[reducible] noncomputable def ec23793_3022_1_33 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Nat → Nat) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (y : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23793_3022_1_34 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate ec23793_3022_1_11)

@[reducible] noncomputable def ec23793_3022_1_35 :
    Int → Int → Int :=
  @HAdd.hAdd.{0, 0, 0} Int Int Int (@instHAdd.{0} Int Int.instAdd)

@[reducible] noncomputable def ec23793_3022_1_36 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))

@[reducible] noncomputable def ec23793_3022_1_37 :
    Int :=
  ec23793_3022_1_0 ec23793_3022_1_11

@[reducible] noncomputable def ec23793_3022_1_38 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_19 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_3022_1_39 :
    Int :=
  ec23793_3022_1_3 ec23793_3022_1_13

@[reducible] noncomputable def ec23793_3022_1_40 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec23793_3022_1_5 ec23793_3022_1_12

@[reducible] noncomputable def ec23793_3022_1_41 :
    Int :=
  ec23793_3022_1_3 ec23793_3022_1_10

@[reducible] noncomputable def ec23793_3022_1_42 :
    Lean.Omega.UpperBound → Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk (@Option.some.{0} Int ec23793_3022_1_10)

@[reducible] noncomputable def ec23793_3022_1_43 :
    Lean.Omega.UpperBound → Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk ec23793_3022_1_31

@[reducible] noncomputable def ec23793_3022_1_44 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_22 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_3022_1_46 :
    List.{0} Int :=
  ec23793_3022_1_27 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_3022_1_48 :
    List.{0} Int :=
  ec23793_3022_1_23 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_3022_1_49 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_3022_1_44

@[reducible] noncomputable def ec23793_3022_1_50 :
    Lean.Omega.Coeffs → Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk ec23793_3022_1_41

@[reducible] noncomputable def ec23793_3022_1_51 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_3022_1_38

@[reducible] noncomputable def ec23793_3022_1_53 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec23793_3022_1_41

@[reducible] noncomputable def ec23793_3022_1_54 :
    Option.{0} Int :=
  @Option.some.{0} Int ec23793_3022_1_41

@[reducible] noncomputable def ec23793_3022_1_55 :
    Lean.Omega.Constraint :=
  ec23793_3022_1_43 (@Option.none.{0} Int)

@[reducible] noncomputable def ec23793_3022_1_56 :
    Lean.Omega.Constraint :=
  ec23793_3022_1_42 (@Option.none.{0} Int)

@[reducible] noncomputable def ec23793_3022_1_59 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Int → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Int (fun (a : Int) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repInt fun (x : Int) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Int.toNat

@[reducible] noncomputable def ec23793_3022_1_61 :
    List.{0} Int :=
  ec23793_3022_1_53 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_3022_1_62 :
    Int → Int :=
  ec23793_3022_1_30 ec23793_3022_1_12

@[reducible] noncomputable def ec23793_3022_1_64 :
    Lean.Omega.Constraint :=
  ec23793_3022_1_6 ec23793_3022_1_54

@[reducible] noncomputable def ec23793_3022_1_67 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_19 ec23793_3022_1_46

@[reducible] noncomputable def ec23793_3022_1_68 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_3022_1_29 ec23793_3022_1_38

@[reducible] noncomputable def ec23793_3022_1_70 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_22 ec23793_3022_1_46

@[reducible] noncomputable def ec23793_3022_1_71 :
    Lean.Omega.Constraint :=
  ec23793_3022_1_43 ec23793_3022_1_31

@[reducible] noncomputable def ec23793_3022_1_72 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Int → Int) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Int (fun (x : Int) ↦ Int) OAI.NumberTheory.Transcendence.Effective.repInt fun (x : Int) ↦ OAI.NumberTheory.Transcendence.Effective.repInt) fun (x : Int) ↦ ec23793_3022_1_3 x

@[reducible] noncomputable def ec23793_3022_1_73 :
    Lean.Omega.Constraint :=
  ec23793_3022_1_42 ec23793_3022_1_31

@[reducible] noncomputable def ec23793_3022_1_74 :
    List.{0} Int :=
  ec23793_3022_1_27 ec23793_3022_1_46

@[reducible] noncomputable def ec23793_3022_1_75 :
    List.{0} Int :=
  ec23793_3022_1_23 ec23793_3022_1_48

@[reducible] noncomputable def ec23793_3022_1_77 :
    List.{0} Int :=
  ec23793_3022_1_23 ec23793_3022_1_46

@[reducible] noncomputable def ec23793_3022_1_78 :
    Bool :=
  Lean.Omega.Constraint.isImpossible ec23793_3022_1_73

@[reducible] noncomputable def ec23793_3022_1_81 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_3022_1_67

@[reducible] noncomputable def ec23793_3022_1_82 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_3022_1_70

@[reducible] noncomputable def ec23793_3022_1_86 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_19 ec23793_3022_1_61

@[reducible] noncomputable def ec23793_3022_1_87 :
    Lean.Omega.Constraint :=
  ec23793_3022_1_43 ec23793_3022_1_54

@[reducible] noncomputable def ec23793_3022_1_88 :
    Decidable (@Eq.{1} Bool ec23793_3022_1_78 Bool.true) :=
  instDecidableEqBool ec23793_3022_1_78 Bool.true

@[reducible] noncomputable def ec23793_3022_1_89 :
    List.{0} Int :=
  ec23793_3022_1_23 ec23793_3022_1_61

@[reducible] noncomputable def ec23793_3022_1_90 :
    List.{0} Int :=
  ec23793_3022_1_53 ec23793_3022_1_46

@[reducible] noncomputable def ec23793_3022_1_91 :
    Bool :=
  Lean.Omega.Constraint.isImpossible ec23793_3022_1_87

@[reducible] noncomputable def ec23793_3022_1_92 :
    List.{0} Int :=
  ec23793_3022_1_27 ec23793_3022_1_61

@[reducible] noncomputable def ec23793_3022_1_96 :
    Decidable (@Eq.{1} Bool ec23793_3022_1_91 Bool.true) :=
  instDecidableEqBool ec23793_3022_1_91 Bool.true

@[reducible] noncomputable def ec23793_3022_1_98 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_19 ec23793_3022_1_77

@[reducible] noncomputable def ec23793_3022_1_99 :
    List.{0} Int :=
  ec23793_3022_1_53 ec23793_3022_1_61

@[reducible] noncomputable def ec23793_3022_1_103 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_22 ec23793_3022_1_77

@[reducible] noncomputable def ec23793_3022_1_104 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_3022_1_29 ec23793_3022_1_67

@[reducible] noncomputable def ec23793_3022_1_106 :
    List.{0} Int :=
  ec23793_3022_1_27 ec23793_3022_1_77

@[reducible] noncomputable def ec23793_3022_1_107 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_3022_1_98

@[reducible] noncomputable def ec23793_3022_1_109 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_3022_1_103

@[reducible] noncomputable def ec23793_3022_1_110 :
    List.{0} Int :=
  ec23793_3022_1_23 ec23793_3022_1_77

@[reducible] noncomputable def ec23793_3022_1_114 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_19 ec23793_3022_1_89

@[reducible] noncomputable def ec23793_3022_1_115 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_3022_1_114

@[reducible] noncomputable def ec23793_3022_1_117 :
    List.{0} Int :=
  ec23793_3022_1_23 ec23793_3022_1_89

@[reducible] noncomputable def ec23793_3022_1_118 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_3022_1_2 ec23793_3022_1_103)

@[reducible] noncomputable def ec23793_3022_1_119 :
    List.{0} Int :=
  ec23793_3022_1_23 ec23793_3022_1_92

@[reducible] noncomputable def ec23793_3022_1_120 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_50 ec23793_3022_1_89

@[reducible] noncomputable def ec23793_3022_1_121 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (x : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ ec23793_3022_1_33) fun (x y : Nat) ↦ ec23793_3022_1_26 x y

@[reducible] noncomputable def ec23793_3022_1_122 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_3022_1_29 ec23793_3022_1_98

@[reducible] noncomputable def ec23793_3022_1_124 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_3022_1_120

@[reducible] noncomputable def ec23793_3022_1_125 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_19 ec23793_3022_1_110

@[reducible] noncomputable def ec23793_3022_1_126 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_22 ec23793_3022_1_110

@[reducible] noncomputable def ec23793_3022_1_128 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_3022_1_68 ec23793_3022_1_70)

@[reducible] noncomputable def ec23793_3022_1_130 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23793_3022_1_121 OAI.NumberTheory.Transcendence.Effective.eff_nat_sub

@[reducible] noncomputable def ec23793_3022_1_131 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_3022_1_28 ec23793_3022_1_67 ec23793_3022_1_44)

@[reducible] noncomputable def ec23793_3022_1_132 :
    Lean.Omega.LinearCombo :=
  ec23793_3022_1_50 ec23793_3022_1_110

@[reducible] noncomputable def ec23793_3022_1_134 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_3022_1_29 ec23793_3022_1_125

@[reducible] noncomputable def ec23793_3022_1_137 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_3022_1_28 ec23793_3022_1_98 ec23793_3022_1_44)

@[reducible] noncomputable def ec23793_3022_1_139 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_3022_1_28 ec23793_3022_1_120 ec23793_3022_1_44)

@[reducible] noncomputable def ec23793_3022_1_140 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_3022_1_104 ec23793_3022_1_114)

@[reducible] noncomputable def ec23793_3022_1_141 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eInput.{1} Int OAI.NumberTheory.Transcendence.Effective.repInt fun (x : Int) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} OAI.NumberTheory.Transcendence.Effective.ETask fun (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.eCase (ec23793_3022_1_4 fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@Eq.{1} Int x (ec23793_3022_1_0 n)) fun (x : @Eq.{1} Int x (ec23793_3022_1_0 n)) ↦ A)) (OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.eCase (ec23793_3022_1_4 fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@Eq.{1} Int x (Int.negSucc n)) fun (x : @Eq.{1} Int x (Int.negSucc n)) ↦ A)) (@OAI.NumberTheory.Transcendence.Effective.splitOnE.{1} Int x A))

@[reducible] noncomputable def ec23793_3022_1_151 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_0 (Int.toNat x)

@[reducible] noncomputable def ec23793_3022_1_153 :
    Int → Nat :=
  fun (x : Int) ↦ Int.toNat (ec23793_3022_1_3 x)

@[reducible] noncomputable def ec23793_3022_1_154 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) ↦ ec23793_3022_1_7 (Int.toNat x)

@[reducible] noncomputable def ec23793_3022_1_155 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_62 (ec23793_3022_1_3 x)

@[reducible] noncomputable def ec23793_3022_1_156 :
    Int → List.{0} Int → List.{0} Int :=
  fun (x : Int) ↦ @List.cons.{0} Int x

@[reducible] noncomputable def ec23793_3022_1_157 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) ↦ ec23793_3022_1_5 (ec23793_3022_1_3 x)

@[reducible] noncomputable def ec23793_3022_1_158 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) ↦ @OAI.NumberTheory.Transcendence.Effective.splitOnE.{1} Int x

@[reducible] noncomputable def ec23793_3022_1_159 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_35 x ec23793_3022_1_10

@[reducible] noncomputable def ec23793_3022_1_160 :
    (x : Int) → Decidable (@LE.le.{0} Int Int.instLEInt x ec23793_3022_1_12) :=
  fun (x : Int) ↦ Int.decLe x ec23793_3022_1_12

@[reducible] noncomputable def ec23793_3022_1_161 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_1 x ec23793_3022_1_12

@[reducible] noncomputable def ec23793_3022_1_162 :
    Int → Nat → Nat :=
  fun (x : Int) ↦ ec23793_3022_1_26 (ec23793_3022_1_153 x)

@[reducible] noncomputable def ec23793_3022_1_163 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) ↦ ec23793_3022_1_7 (ec23793_3022_1_153 x)

@[reducible] noncomputable def ec23793_3022_1_165 :
    (x : Int) → Decidable (@LE.le.{0} Int Int.instLEInt (ec23793_3022_1_3 x) ec23793_3022_1_12) :=
  fun (x : Int) ↦ Int.decLe (ec23793_3022_1_3 x) ec23793_3022_1_12

@[reducible] noncomputable def ec23793_3022_1_166 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_0 (ec23793_3022_1_153 x)

@[reducible] noncomputable def ec23793_3022_1_167 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_1 (ec23793_3022_1_3 x) ec23793_3022_1_12

@[reducible] noncomputable def ec23793_3022_1_168 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_62 (ec23793_3022_1_159 x)

@[reducible] noncomputable def ec23793_3022_1_169 :
    Int → Nat :=
  fun (x : Int) ↦ ec23793_3022_1_162 x ec23793_3022_1_11

@[reducible] noncomputable def ec23793_3022_1_170 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_35 (ec23793_3022_1_151 x) ec23793_3022_1_10

@[reducible] noncomputable def ec23793_3022_1_172 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) ↦ ec23793_3022_1_7 (ec23793_3022_1_169 x)

@[reducible] noncomputable def ec23793_3022_1_173 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_35 (ec23793_3022_1_166 x) ec23793_3022_1_10

@[reducible] noncomputable def ec23793_3022_1_174 :
    Int → Int :=
  fun (x : Int) ↦ Int.negSucc (ec23793_3022_1_169 x)

@[reducible] noncomputable def ec23793_3022_1_175 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_0 (ec23793_3022_1_169 x)

@[reducible] noncomputable def ec23793_3022_1_176 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_166 x) ec23793_3022_1_37

@[reducible] noncomputable def ec23793_3022_1_177 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_151 x) (ec23793_3022_1_159 x)

@[reducible] noncomputable def ec23793_3022_1_178 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 x (ec23793_3022_1_170 x)

@[reducible] noncomputable def ec23793_3022_1_180 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_35 (ec23793_3022_1_175 x) ec23793_3022_1_10

@[reducible] noncomputable def ec23793_3022_1_181 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 ec23793_3022_1_37 (ec23793_3022_1_173 x)

@[reducible] noncomputable def ec23793_3022_1_182 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_35 (ec23793_3022_1_174 x) ec23793_3022_1_10

@[reducible] noncomputable def ec23793_3022_1_183 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} Prop OAI.NumberTheory.Transcendence.Effective.repProp (@LE.le.{0} Int Int.instLEInt ec23793_3022_1_12 x)

@[reducible] noncomputable def ec23793_3022_1_184 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_3 (ec23793_3022_1_180 x)

@[reducible] noncomputable def ec23793_3022_1_185 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_174 x) (ec23793_3022_1_159 x)

@[reducible] noncomputable def ec23793_3022_1_186 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 x (ec23793_3022_1_182 x)

@[reducible] noncomputable def ec23793_3022_1_188 :
    Int → Int :=
  fun (x : Int) ↦ @ite.{1} Int (@LE.le.{0} Int Int.instLEInt x ec23793_3022_1_12) (ec23793_3022_1_160 x) ec23793_3022_1_12 x

@[reducible] noncomputable def ec23793_3022_1_189 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_175 x) (ec23793_3022_1_176 x)

@[reducible] noncomputable def ec23793_3022_1_190 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_188 x) x

@[reducible] noncomputable def ec23793_3022_1_191 :
    Int → Int :=
  fun (x : Int) ↦ @ite.{1} Int (@LE.le.{0} Int Int.instLEInt (ec23793_3022_1_3 x) ec23793_3022_1_12) (ec23793_3022_1_165 x) ec23793_3022_1_12 (ec23793_3022_1_3 x)

@[reducible] noncomputable def ec23793_3022_1_192 :
    Int → List.{0} Int :=
  fun (x : Int) ↦ @List.cons.{0} Int (ec23793_3022_1_188 x) (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_3022_1_193 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_191 x) (ec23793_3022_1_3 x)

@[reducible] noncomputable def ec23793_3022_1_194 :
    Int → List.{0} Int :=
  fun (x : Int) ↦ @List.cons.{0} Int (ec23793_3022_1_191 x) (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_3022_1_195 :
    Int → Lean.Omega.Coeffs :=
  fun (x : Int) ↦ Lean.Omega.Coeffs.ofList (ec23793_3022_1_156 x (ec23793_3022_1_192 x))

@[reducible] noncomputable def ec23793_3022_1_196 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_81 (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_197 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_36 (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_198 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_34 (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_199 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_137 (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_200 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_51 (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_201 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_49 (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_202 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_131 (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_203 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_107 (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_204 :
    Int → Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_203 x)

@[reducible] noncomputable def ec23793_3022_1_205 :
    Int → Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_200 x)

@[reducible] noncomputable def ec23793_3022_1_206 :
    Int → Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_198 x)

@[reducible] noncomputable def ec23793_3022_1_207 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_104 ec23793_3022_1_103) (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_208 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_122 ec23793_3022_1_67) (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_209 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_68 ec23793_3022_1_67) (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_210 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_122 ec23793_3022_1_70) (ec23793_3022_1_195 x)

@[reducible] noncomputable def ec23793_3022_1_211 :
    Int → List.{0} Int :=
  fun (x : Int) ↦ @List.cons.{0} Int (ec23793_3022_1_175 x) (ec23793_3022_1_194 x)

@[reducible] noncomputable def ec23793_3022_1_213 :
    Int → Lean.Omega.Coeffs :=
  fun (x : Int) ↦ Lean.Omega.Coeffs.ofList (ec23793_3022_1_156 x (ec23793_3022_1_211 x))

@[reducible] noncomputable def ec23793_3022_1_214 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_128 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_215 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_34 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_217 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_49 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_218 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_81 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_219 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_107 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_220 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_137 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_221 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_140 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_222 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_124 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_224 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_131 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_225 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_139 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_226 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_118 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_228 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_82 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_229 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_36 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_230 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_51 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_232 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval ec23793_3022_1_125 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_233 :
    Int → Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_230 x)

@[reducible] noncomputable def ec23793_3022_1_234 :
    Int → Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_217 x)

@[reducible] noncomputable def ec23793_3022_1_235 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval ec23793_3022_1_86 (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_236 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_68 ec23793_3022_1_86) (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_237 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_2 ec23793_3022_1_67) (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_238 :
    Int → Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_232 x)

@[reducible] noncomputable def ec23793_3022_1_239 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_134 ec23793_3022_1_44) (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_240 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_122 ec23793_3022_1_132) (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_241 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_134 ec23793_3022_1_86) (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_242 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_29 ec23793_3022_1_120 ec23793_3022_1_70) (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_243 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_28 ec23793_3022_1_125 ec23793_3022_1_44) (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_244 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_3022_1_29 ec23793_3022_1_44 ec23793_3022_1_126) (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_247 :
    Int → Int :=
  fun (x : Int) ↦ Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (ec23793_3022_1_213 x)

@[reducible] noncomputable def ec23793_3022_1_249 :
    Int → Int → Int :=
  fun (x : Int) ↦ ec23793_3022_1_30 (ec23793_3022_1_247 x)

@[reducible] noncomputable def ec23793_3022_1_266 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec23793_3022_1_158 x A

@[reducible] noncomputable def ec23793_3022_1_267 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec23793_3022_1_268 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23793_3022_1_267 token)

@[reducible] noncomputable def ec23793_3022_1_271 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ OAI.NumberTheory.Transcendence.Effective.eCase (ec23793_3022_1_4 fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@Eq.{1} Int x (Int.negSucc n)) fun (x : @Eq.{1} Int x (Int.negSucc n)) ↦ A)

@[reducible] noncomputable def ec23793_3022_1_272 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ OAI.NumberTheory.Transcendence.Effective.eCase (ec23793_3022_1_4 fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@Eq.{1} Int x (ec23793_3022_1_0 n)) fun (x : @Eq.{1} Int x (ec23793_3022_1_0 n)) ↦ A)

@[reducible] noncomputable def ec23793_3022_1_273 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec23793_3022_1_272 x A

@[reducible] noncomputable def ec23793_3022_1_274 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec23793_3022_1_266 x A

@[reducible] noncomputable def ec23793_3022_1_275 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec23793_3022_1_271 x A

@[reducible] noncomputable def ec23793_3022_1_276 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23793_3022_1_268 token token_1

@[reducible] noncomputable def ec23793_3022_1_277 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23793_3022_1_276 token token_1)

@[reducible] noncomputable def ec23793_3022_1_280 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec23793_3022_1_273 x A

@[reducible] noncomputable def ec23793_3022_1_281 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec23793_3022_1_274 x A

@[reducible] noncomputable def ec23793_3022_1_283 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23793_3022_1_277 token token_1 token_2

@[reducible] noncomputable def ec23793_3022_1_290 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec23793_3022_1_280 x A

@[reducible] noncomputable def ec23793_3022_1_297 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23793_3022_1_283 token token_1 token_2

/-! ## Integer powers, casts -/

/-! ## Rationals -/

/-! ## Rational actions and casts -/

/-! ## Rounding -/

@[reducible] noncomputable def ec23793_13752_1_0 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.decEqE.{0} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23793_13752_1_1 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.enumerate.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23793_13752_1_2 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23793_13752_1_3 :
    Nat → Int :=
  @Nat.cast.{0} Int instNatCastInt

@[reducible] noncomputable def ec23793_13752_1_5 :
    Prop → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Prop OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec23793_13752_1_6 :
    Lean.Omega.UpperBound → Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk (@Option.none.{0} Int)

@[reducible] noncomputable def ec23793_13752_1_7 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23793_13752_1_8 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec23793_13752_1_7

@[reducible] noncomputable def ec23793_13752_1_10 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23793_13752_1_7

@[reducible] noncomputable def ec23793_13752_1_11 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))

@[reducible] noncomputable def ec23793_13752_1_12 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec23793_13752_1_13 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec23793_13752_1_14 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec23793_13752_1_10 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec23793_13752_1_15 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23793_13752_1_0 OAI.NumberTheory.Transcendence.Effective.can_nat_eq

@[reducible] noncomputable def ec23793_13752_1_17 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))

@[reducible] noncomputable def ec23793_13752_1_18 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec23793_13752_1_13

@[reducible] noncomputable def ec23793_13752_1_20 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec23793_13752_1_12

@[reducible] noncomputable def ec23793_13752_1_21 :
    Lean.Omega.Coeffs → Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk ec23793_13752_1_11

@[reducible] noncomputable def ec23793_13752_1_23 :
    Lean.Omega.Coeffs → Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk ec23793_13752_1_17

@[reducible] noncomputable def ec23793_13752_1_24 :
    Int → Int → Int :=
  @HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub)

@[reducible] noncomputable def ec23793_13752_1_25 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec23793_13752_1_17

@[reducible] noncomputable def ec23793_13752_1_26 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate ec23793_13752_1_12)

@[reducible] noncomputable def ec23793_13752_1_27 :
    Option.{0} Int :=
  @Option.some.{0} Int ec23793_13752_1_17

@[reducible] noncomputable def ec23793_13752_1_28 :
    Int → Int → Int :=
  @HAdd.hAdd.{0, 0, 0} Int Int Int (@instHAdd.{0} Int Int.instAdd)

@[reducible] noncomputable def ec23793_13752_1_29 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))

@[reducible] noncomputable def ec23793_13752_1_30 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec23793_13752_1_11

@[reducible] noncomputable def ec23793_13752_1_33 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23793_13752_1_8 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23793_13752_1_34 :
    Nat → Nat → Nat :=
  @HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat)

@[reducible] noncomputable def ec23793_13752_1_35 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Nat → Nat) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (y : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23793_13752_1_36 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  @HAdd.hAdd.{0, 0, 0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd.{0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)

@[reducible] noncomputable def ec23793_13752_1_37 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23793_13752_1_15 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec23793_13752_1_38 :
    Option.{0} Int :=
  @Option.some.{0} Int ec23793_13752_1_11

@[reducible] noncomputable def ec23793_13752_1_39 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  @HSub.hSub.{0, 0, 0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub.{0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub)

@[reducible] noncomputable def ec23793_13752_1_40 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate ec23793_13752_1_13)

@[reducible] noncomputable def ec23793_13752_1_41 :
    Int :=
  ec23793_13752_1_3 ec23793_13752_1_12

@[reducible] noncomputable def ec23793_13752_1_42 :
    Int :=
  ec23793_13752_1_3 ec23793_13752_1_13

@[reducible] noncomputable def ec23793_13752_1_43 :
    Int :=
  @Neg.neg.{0} Int Int.instNegInt ec23793_13752_1_11

@[reducible] noncomputable def ec23793_13752_1_44 :
    Lean.Omega.LinearCombo :=
  ec23793_13752_1_23 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_13752_1_45 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23793_13752_1_33

@[reducible] noncomputable def ec23793_13752_1_46 :
    Lean.Omega.LinearCombo :=
  ec23793_13752_1_21 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_13752_1_47 :
    Lean.Omega.UpperBound → Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk ec23793_13752_1_38

@[reducible] noncomputable def ec23793_13752_1_48 :
    Lean.Omega.UpperBound → Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk ec23793_13752_1_27

@[reducible] noncomputable def ec23793_13752_1_50 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_13752_1_44

@[reducible] noncomputable def ec23793_13752_1_51 :
    List.{0} Int :=
  ec23793_13752_1_30 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_13752_1_52 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_13752_1_46

@[reducible] noncomputable def ec23793_13752_1_54 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec23793_13752_1_43

@[reducible] noncomputable def ec23793_13752_1_55 :
    Lean.Omega.Constraint :=
  ec23793_13752_1_6 ec23793_13752_1_27

@[reducible] noncomputable def ec23793_13752_1_57 :
    Option.{0} Int :=
  @Option.some.{0} Int ec23793_13752_1_43

@[reducible] noncomputable def ec23793_13752_1_58 :
    Lean.Omega.Constraint :=
  ec23793_13752_1_48 (@Option.none.{0} Int)

@[reducible] noncomputable def ec23793_13752_1_59 :
    Lean.Omega.Constraint :=
  ec23793_13752_1_47 (@Option.none.{0} Int)

@[reducible] noncomputable def ec23793_13752_1_60 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (p : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec23793_13752_1_5 p) (OAI.NumberTheory.Transcendence.Effective.semi p)

@[reducible] noncomputable def ec23793_13752_1_61 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Prop (fun (a : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) Not

@[reducible] noncomputable def ec23793_13752_1_66 :
    List.{0} Int :=
  ec23793_13752_1_54 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_13752_1_68 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec23793_13752_1_45 ec23793_13752_1_14

@[reducible] noncomputable def ec23793_13752_1_69 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23793_13752_1_61 OAI.NumberTheory.Transcendence.Effective.eff_not

@[reducible] noncomputable def ec23793_13752_1_70 :
    Lean.Omega.Constraint :=
  ec23793_13752_1_6 ec23793_13752_1_57

@[reducible] noncomputable def ec23793_13752_1_71 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23793_13752_1_37 ec23793_13752_1_18

@[reducible] noncomputable def ec23793_13752_1_72 :
    Lean.Omega.LinearCombo :=
  ec23793_13752_1_23 ec23793_13752_1_51

@[reducible] noncomputable def ec23793_13752_1_73 :
    Lean.Omega.Constraint :=
  ec23793_13752_1_47 ec23793_13752_1_27

@[reducible] noncomputable def ec23793_13752_1_74 :
    Lean.Omega.Constraint :=
  ec23793_13752_1_47 ec23793_13752_1_38

@[reducible] noncomputable def ec23793_13752_1_75 :
    Lean.Omega.LinearCombo :=
  ec23793_13752_1_21 ec23793_13752_1_51

@[reducible] noncomputable def ec23793_13752_1_76 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_13752_1_72

@[reducible] noncomputable def ec23793_13752_1_78 :
    Bool :=
  Lean.Omega.Constraint.isImpossible ec23793_13752_1_73

@[reducible] noncomputable def ec23793_13752_1_79 :
    List.{0} Int :=
  ec23793_13752_1_25 ec23793_13752_1_51

@[reducible] noncomputable def ec23793_13752_1_80 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_13752_1_75

@[reducible] noncomputable def ec23793_13752_1_82 :
    List.{0} Int :=
  ec23793_13752_1_25 (ec23793_13752_1_25 (@List.nil.{0} Int))

@[reducible] noncomputable def ec23793_13752_1_83 :
    Lean.Omega.Constraint :=
  ec23793_13752_1_48 ec23793_13752_1_57

@[reducible] noncomputable def ec23793_13752_1_84 :
    Decidable (@Eq.{1} Bool ec23793_13752_1_78 Bool.true) :=
  instDecidableEqBool ec23793_13752_1_78 Bool.true

@[reducible] noncomputable def ec23793_13752_1_85 :
    Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk ec23793_13752_1_43 ec23793_13752_1_51

@[reducible] noncomputable def ec23793_13752_1_86 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_13752_1_85

@[reducible] noncomputable def ec23793_13752_1_87 :
    List.{0} Int :=
  ec23793_13752_1_30 ec23793_13752_1_66

@[reducible] noncomputable def ec23793_13752_1_88 :
    List.{0} Int :=
  ec23793_13752_1_25 ec23793_13752_1_66

@[reducible] noncomputable def ec23793_13752_1_89 :
    List.{0} Int :=
  ec23793_13752_1_54 ec23793_13752_1_51

@[reducible] noncomputable def ec23793_13752_1_90 :
    Bool :=
  Lean.Omega.Constraint.isImpossible ec23793_13752_1_83

@[reducible] noncomputable def ec23793_13752_1_91 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (q : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.semi p) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eAll.{0} p fun (x : p) ↦ OAI.NumberTheory.Transcendence.Effective.semi q) (OAI.NumberTheory.Transcendence.Effective.semi (And p q)))

@[reducible] noncomputable def ec23793_13752_1_92 :
    Int :=
  ec23793_13752_1_28 ec23793_13752_1_42 ec23793_13752_1_11

@[reducible] noncomputable def ec23793_13752_1_93 :
    Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk ec23793_13752_1_57 ec23793_13752_1_57

@[reducible] noncomputable def ec23793_13752_1_94 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (q : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.semi p) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eAll.{0} (Not p) fun (x : Not p) ↦ OAI.NumberTheory.Transcendence.Effective.semi q) (OAI.NumberTheory.Transcendence.Effective.semi (Or p q)))

@[reducible] noncomputable def ec23793_13752_1_95 :
    Decidable (@Eq.{1} Bool ec23793_13752_1_90 Bool.true) :=
  instDecidableEqBool ec23793_13752_1_90 Bool.true

@[reducible] noncomputable def ec23793_13752_1_98 :
    Lean.Omega.LinearCombo :=
  ec23793_13752_1_21 ec23793_13752_1_79

@[reducible] noncomputable def ec23793_13752_1_99 :
    Lean.Omega.LinearCombo :=
  ec23793_13752_1_23 ec23793_13752_1_79

@[reducible] noncomputable def ec23793_13752_1_101 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_13752_1_39 ec23793_13752_1_72

@[reducible] noncomputable def ec23793_13752_1_103 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_13752_1_98

@[reducible] noncomputable def ec23793_13752_1_104 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_13752_1_99

@[reducible] noncomputable def ec23793_13752_1_107 :
    List.{0} Int :=
  ec23793_13752_1_25 ec23793_13752_1_79

@[reducible] noncomputable def ec23793_13752_1_111 :
    List.{0} Int :=
  ec23793_13752_1_25 ec23793_13752_1_87

@[reducible] noncomputable def ec23793_13752_1_113 :
    List.{0} Int :=
  ec23793_13752_1_25 ec23793_13752_1_89

@[reducible] noncomputable def ec23793_13752_1_114 :
    List.{0} Int :=
  ec23793_13752_1_54 ec23793_13752_1_79

@[reducible] noncomputable def ec23793_13752_1_120 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (x : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ ec23793_13752_1_35) fun (x y : Nat) ↦ ec23793_13752_1_34 x y

@[reducible] noncomputable def ec23793_13752_1_121 :
    Lean.Omega.LinearCombo :=
  ec23793_13752_1_21 ec23793_13752_1_107

@[reducible] noncomputable def ec23793_13752_1_122 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_13752_1_39 ec23793_13752_1_99

@[reducible] noncomputable def ec23793_13752_1_123 :
    Lean.Omega.LinearCombo :=
  ec23793_13752_1_23 ec23793_13752_1_107

@[reducible] noncomputable def ec23793_13752_1_125 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_13752_1_123

@[reducible] noncomputable def ec23793_13752_1_127 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_13752_1_36 ec23793_13752_1_72 ec23793_13752_1_46)

@[reducible] noncomputable def ec23793_13752_1_130 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_13752_1_101 ec23793_13752_1_46)

@[reducible] noncomputable def ec23793_13752_1_131 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23793_13752_1_120 OAI.NumberTheory.Transcendence.Effective.eff_nat_sub

@[reducible] noncomputable def ec23793_13752_1_133 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23793_13752_1_131 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec23793_13752_1_135 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_13752_1_39 ec23793_13752_1_123

@[reducible] noncomputable def ec23793_13752_1_138 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_13752_1_36 ec23793_13752_1_99 ec23793_13752_1_46)

@[reducible] noncomputable def ec23793_13752_1_141 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23793_13752_1_133 ec23793_13752_1_20

@[reducible] noncomputable def ec23793_13752_1_142 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec23793_13752_1_10 ec23793_13752_1_141

@[reducible] noncomputable def ec23793_13752_1_143 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_13752_1_101 ec23793_13752_1_99)

@[reducible] noncomputable def ec23793_13752_1_144 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_13752_1_101 ec23793_13752_1_98)

@[reducible] noncomputable def ec23793_13752_1_147 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (α → Prop) fun (p : α → Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (∀ (y : α), Iff (p y) (@Eq.{1} α y x)) fun (x_1 : ∀ (y : α), Iff (p y) (@Eq.{1} α y x)) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate.{1} α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} α inst fun (y : α) ↦ OAI.NumberTheory.Transcendence.Effective.semi (p y)) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} α inst x))

@[reducible] noncomputable def ec23793_13752_1_150 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec23793_13752_1_45 ec23793_13752_1_142

@[reducible] noncomputable def ec23793_13752_1_152 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_13752_1_135 ec23793_13752_1_85)

@[reducible] noncomputable def ec23793_13752_1_154 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23793_13752_1_69 ec23793_13752_1_150

@[reducible] noncomputable def ec23793_13752_1_170.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} R h

@[reducible] noncomputable def ec23793_13752_1_171.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) ↦ @Nat.ceil.{ec_u} R h h_1 h_2

@[reducible] noncomputable def ec23793_13752_1_172.{ec_u} :
    (R : Type ec_u) → PartialOrder.{ec_u} R → LE.{ec_u} R :=
  fun (R : Type ec_u) (h : PartialOrder.{ec_u} R) ↦ @Preorder.toLE.{ec_u} R (@PartialOrder.toPreorder.{ec_u} R h)

@[reducible] noncomputable def ec23793_13752_1_174.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → (R → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (R → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, 0} R (fun (a : R) ↦ Prop) h fun (x : R) ↦ OAI.NumberTheory.Transcendence.Effective.repProp)

@[reducible] noncomputable def ec23793_13752_1_175.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) ↦ @Nat.cast.{ec_u} R (@AddMonoidWithOne.toNatCast.{ec_u} R (@AddCommMonoidWithOne.toAddMonoidWithOne.{ec_u} R (@NonAssocSemiring.toAddCommMonoidWithOne.{ec_u} R (@Semiring.toNonAssocSemiring.{ec_u} R h))))

@[reducible] noncomputable def ec23793_13752_1_176.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) (h_2 : PartialOrder.{ec_u} R) (h_3 : @FloorSemiring.{ec_u} R h_1 h_2) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (R → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, 0} R (fun (x : R) ↦ Nat) h fun (x : R) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : R) ↦ ec23793_13752_1_171.{ec_u} R h_1 h_2 h_3 x

@[reducible] noncomputable def ec23793_13752_1_177.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → Semiring.{ec_u} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (Nat → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} Nat (fun (a : Nat) ↦ R) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ h) (ec23793_13752_1_175.{ec_u} R h_1)

@[reducible] noncomputable def ec23793_13752_1_178.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → (R → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) ↦ ec23793_13752_1_174.{ec_u} R h

@[reducible] noncomputable def ec23793_13752_1_179 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec23793_13752_1_180.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) ↦ ec23793_13752_1_170.{ec_u} R h

@[reducible] noncomputable def ec23793_13752_1_181.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) ↦ ec23793_13752_1_175.{ec_u} R h

@[reducible] noncomputable def ec23793_13752_1_182 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23793_13752_1_179 token)

@[reducible] noncomputable def ec23793_13752_1_184.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → Semiring.{ec_u} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) ↦ ec23793_13752_1_177.{ec_u} R h h_1

@[reducible] noncomputable def ec23793_13752_1_186.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) ↦ ec23793_13752_1_171.{ec_u} R h h_1 h_2

@[reducible] noncomputable def ec23793_13752_1_188 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23793_13752_1_182 token token_1

@[reducible] noncomputable def ec23793_13752_1_189.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) ↦ ec23793_13752_1_181.{ec_u} R h

@[reducible] noncomputable def ec23793_13752_1_190.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) ↦ ec23793_13752_1_180.{ec_u} R h

@[reducible] noncomputable def ec23793_13752_1_191 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23793_13752_1_188 token token_1)

@[reducible] noncomputable def ec23793_13752_1_193.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (x : R) ↦ ec23793_13752_1_190.{ec_u} R h x

@[reducible] noncomputable def ec23793_13752_1_195.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → Semiring.{ec_u} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) ↦ ec23793_13752_1_184.{ec_u} R h h_1

@[reducible] noncomputable def ec23793_13752_1_197.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_186.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_198.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_2 (ec23793_13752_1_197.{ec_u} R h h_1 h_2 x)

@[reducible] noncomputable def ec23793_13752_1_200.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → (h_2 : @FloorSemiring.{ec_u} R h h_1) → (x : R) → (m : Nat) → Decidable (@LE.le.{0} Nat instLENat (ec23793_13752_1_197.{ec_u} R h h_1 h_2 x) m) :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ Nat.decLe (ec23793_13752_1_197.{ec_u} R h h_1 h_2 x)

@[reducible] noncomputable def ec23793_13752_1_204.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_3 (ec23793_13752_1_197.{ec_u} R h h_1 h_2 x)

@[reducible] noncomputable def ec23793_13752_1_208.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_24 (ec23793_13752_1_204.{ec_u} R h h_1 h_2 x)

@[reducible] noncomputable def ec23793_13752_1_211.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → PartialOrder.{ec_u} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : PartialOrder.{ec_u} R) (x : R) ↦ ec23793_13752_1_178.{ec_u} R h (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x)

@[reducible] noncomputable def ec23793_13752_1_212.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_28 (ec23793_13752_1_204.{ec_u} R h h_1 h_2 x) ec23793_13752_1_11

@[reducible] noncomputable def ec23793_13752_1_213.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → List.{0} Int → List.{0} Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ @List.cons.{0} Int (ec23793_13752_1_204.{ec_u} R h h_1 h_2 x)

@[reducible] noncomputable def ec23793_13752_1_215.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → List.{0} Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_213.{ec_u} R h h_1 h_2 x (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_13752_1_218.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (y : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.semi (And (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_189.{ec_u} R h y)) (Or (@Eq.{1} Nat y ec23793_13752_1_13) (Not (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_189.{ec_u} R h (ec23793_13752_1_34 y ec23793_13752_1_12))))))

@[reducible] noncomputable def ec23793_13752_1_223.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) ↦ ec23793_13752_1_189.{ec_u} R h

@[reducible] noncomputable def ec23793_13752_1_224 :
    Nat → Nat :=
  fun (n : Nat) ↦ ec23793_13752_1_34 n ec23793_13752_1_12

@[reducible] noncomputable def ec23793_13752_1_225 :
    Nat → Int → Int :=
  fun (n : Nat) ↦ ec23793_13752_1_24 (ec23793_13752_1_3 n)

@[reducible] noncomputable def ec23793_13752_1_229 :
    Nat → Int :=
  fun (n : Nat) ↦ ec23793_13752_1_28 (ec23793_13752_1_3 n) ec23793_13752_1_11

@[reducible] noncomputable def ec23793_13752_1_230 :
    Nat → List.{0} Int → List.{0} Int :=
  fun (n : Nat) ↦ @List.cons.{0} Int (ec23793_13752_1_3 n)

@[reducible] noncomputable def ec23793_13752_1_231 :
    Nat → Int :=
  fun (n : Nat) ↦ ec23793_13752_1_3 (ec23793_13752_1_224 n)

@[reducible] noncomputable def ec23793_13752_1_232 :
    Nat → Int :=
  fun (n : Nat) ↦ ec23793_13752_1_225 n ec23793_13752_1_42

@[reducible] noncomputable def ec23793_13752_1_234 :
    Nat → Int :=
  fun (n : Nat) ↦ ec23793_13752_1_225 n ec23793_13752_1_92

@[reducible] noncomputable def ec23793_13752_1_235 :
    Nat → Int :=
  fun (n : Nat) ↦ ec23793_13752_1_225 n ec23793_13752_1_41

@[reducible] noncomputable def ec23793_13752_1_236 :
    Nat → Int → Int :=
  fun (n : Nat) ↦ ec23793_13752_1_24 (ec23793_13752_1_231 n)

@[reducible] noncomputable def ec23793_13752_1_239.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → List.{0} Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_215.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_240.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_212.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_243.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_204.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_247 :
    Nat → Int :=
  fun (n : Nat) ↦ ec23793_13752_1_28 (ec23793_13752_1_231 n) ec23793_13752_1_11

@[reducible] noncomputable def ec23793_13752_1_250.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_208.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_252.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → (h_2 : @FloorSemiring.{ec_u} R h h_1) → (x : R) → (m : Nat) → Decidable (@LE.le.{0} Nat instLENat (ec23793_13752_1_197.{ec_u} R h h_1 h_2 x) m) :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_200.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_253 :
    Nat → Int :=
  fun (n : Nat) ↦ ec23793_13752_1_24 ec23793_13752_1_41 (ec23793_13752_1_229 n)

@[reducible] noncomputable def ec23793_13752_1_254.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_197.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_256 :
    Nat → Int :=
  fun (n : Nat) ↦ ec23793_13752_1_24 ec23793_13752_1_42 (ec23793_13752_1_229 n)

@[reducible] noncomputable def ec23793_13752_1_260 :
    Nat → List.{0} Int :=
  fun (n : Nat) ↦ @List.cons.{0} Int (ec23793_13752_1_231 n) (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_13752_1_262.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_225 n (ec23793_13752_1_240.{ec_u} R h h_1 h_2 x)

@[reducible] noncomputable def ec23793_13752_1_267 :
    Nat → Int :=
  fun (n : Nat) ↦ ec23793_13752_1_236 n (ec23793_13752_1_235 n)

@[reducible] noncomputable def ec23793_13752_1_268.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_225 n (ec23793_13752_1_243.{ec_u} R h h_1 h_2 x)

@[reducible] noncomputable def ec23793_13752_1_270.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_250.{ec_u} R h h_1 h_2 x (ec23793_13752_1_229 n)

@[reducible] noncomputable def ec23793_13752_1_272.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ Lean.Omega.Coeffs.ofList (ec23793_13752_1_230 n (ec23793_13752_1_239.{ec_u} R h h_1 h_2 x))

@[reducible] noncomputable def ec23793_13752_1_273.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_236 n (ec23793_13752_1_243.{ec_u} R h h_1 h_2 x)

@[reducible] noncomputable def ec23793_13752_1_277.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_40 (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_278.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_144 (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_279.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_250.{ec_u} R h h_1 h_2 x (ec23793_13752_1_247 n)

@[reducible] noncomputable def ec23793_13752_1_280.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_52 (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_281.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_143 (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_282.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_138 (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_283.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_76 (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_284.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_50 (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_285.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_26 (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_286.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_127 (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_287.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_104 (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_288.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_24 (ec23793_13752_1_283.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_291.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_24 (ec23793_13752_1_277.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_292.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ Lean.Omega.LinearCombo.eval (ec23793_13752_1_101 ec23793_13752_1_44) (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_293.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ Lean.Omega.LinearCombo.eval (ec23793_13752_1_122 ec23793_13752_1_75) (ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_294.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → List.{0} Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_213.{ec_u} R h h_1 h_2 x (ec23793_13752_1_260 n)

@[reducible] noncomputable def ec23793_13752_1_297.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ Lean.Omega.Coeffs.ofList (ec23793_13752_1_230 n (ec23793_13752_1_294.{ec_u} R h h_1 h_2 x n))

@[reducible] noncomputable def ec23793_13752_1_298.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_144 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_299.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_40 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_300.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_143 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_301.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_76 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_303.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_125 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_304.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_29 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_305.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_127 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_306.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_130 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_307.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_52 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_309.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_138 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_310.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_152 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_311.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_26 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_312.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_80 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_313.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_50 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_314.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_104 (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_318.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_24 (ec23793_13752_1_299.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_319.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_24 (ec23793_13752_1_307.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_320.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_24 (ec23793_13752_1_301.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_322.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_24 (ec23793_13752_1_313.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_323.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_24 (ec23793_13752_1_303.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_324.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_24 (ec23793_13752_1_304.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_325.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ Lean.Omega.LinearCombo.eval (ec23793_13752_1_122 ec23793_13752_1_121) (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_326.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ Lean.Omega.LinearCombo.eval (ec23793_13752_1_135 ec23793_13752_1_99) (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_327.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ Lean.Omega.LinearCombo.eval (ec23793_13752_1_36 ec23793_13752_1_123 ec23793_13752_1_46) (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_328.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ Lean.Omega.LinearCombo.eval (ec23793_13752_1_39 ec23793_13752_1_44 ec23793_13752_1_75) (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_330.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ Lean.Omega.LinearCombo.eval (ec23793_13752_1_39 ec23793_13752_1_46 ec23793_13752_1_75) (ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_341.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_318.{ec_u} R h h_1 h_2 x n (ec23793_13752_1_307.{ec_u} R h h_1 h_2 x n)

@[reducible] noncomputable def ec23793_13752_1_351.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_254.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_355.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_243.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_357.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_240.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_362.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_297.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_368.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_272.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_369.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_279.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_370.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_280.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_374.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_298.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_380.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_291.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_381.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_306.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_384.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_314.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_387.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_341.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_390.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_327.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_392.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_324.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_393.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_322.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_394.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_325.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_395.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_313.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_396.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_310.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_398.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_273.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_399.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_278.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_400.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_305.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_401.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_323.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_405.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_311.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_410.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_281.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_411.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_328.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_412.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_288.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_413.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_282.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_416.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_304.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_417.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_307.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_418.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_268.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_419.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_292.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_420.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_285.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_423.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_309.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_425.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_284.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_426.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_326.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_429.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_357.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_430.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_351.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_431.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_355.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_438.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_362.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_439.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_425.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_440.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_368.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_442.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_413.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_444.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_416.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_445.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_405.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_446.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_394.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_448.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_420.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_449.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_396.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_450.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_380.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_452.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_390.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_454.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_374.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_456.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_399.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_458.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_381.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_459.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_412.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_460.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_417.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_461.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_370.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_463.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_423.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_464.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_384.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_465.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_369.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_466.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_419.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_469.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_440.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_472.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_430.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_473.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_429.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_476.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_466.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_478.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_440.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_479.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_438.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_481.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_452.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_483.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_448.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_484.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_464.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_485.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_460.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_486.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_459.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_487.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_449.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_488.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_444.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_490.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_465.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_491.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_454.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_493.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_461.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_496.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_445.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_497.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_456.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_498.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_439.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_499.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_458.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_501.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_442.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_503.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_450.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_504.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_446.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_505.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_463.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_509.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_497.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_510.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_501.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_511.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_493.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_512.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_503.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_513.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_498.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_515.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_483.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_517.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_476.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_519.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_478.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_520.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_486.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_521.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_479.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_522.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_481.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_523.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_499.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_524.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_487.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_526.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_504.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_527.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_490.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_528.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_496.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_529.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_485.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_530.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_488.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_533.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_530.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_534.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_527.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_535.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_524.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_537.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_522.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_538.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_521.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_539.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_528.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_540.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_526.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_541.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_523.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_542.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_529.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_543.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_521.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_544.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_355.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_545.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_351.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_546.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_393.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_547.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_368.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_548.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_387.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_549.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_411.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_551.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_398.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_552.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_362.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_555.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_401.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_556.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_392.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_559.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_381.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_560.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_410.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_561.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_405.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_562.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_396.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_564.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_400.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_565.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_426.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_566.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_417.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_567.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_395.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_571.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_560.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_572.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_547.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_573.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_544.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_574.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_551.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_576.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_549.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_578.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_555.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_579.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_565.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_581.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_559.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_582.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_548.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_583.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_556.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_584.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_562.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_587.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_546.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_588.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_567.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_590.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_552.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_592.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_564.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_593.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_561.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_594.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_566.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_597.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_573.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_598.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_579.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_600.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_578.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_602.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_593.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_603.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_581.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_604.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_574.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_605.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_583.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_606.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_590.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_607.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_584.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_608.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_576.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_609.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_594.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_611.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_587.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_612.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_592.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_613.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_581.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_615.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_590.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_616.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_588.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_619.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_616.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_620.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_612.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_621.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_611.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_622.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_608.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_623.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_615.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_624.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_609.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_625.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Int :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_613.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_626.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → Nat → Lean.Omega.Coeffs :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) (n : Nat) ↦ ec23793_13752_1_615.{ec_u} R h h_1 h_2 x n

@[reducible] noncomputable def ec23793_13752_1_630.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) ↦ ec23793_13752_1_189.{ec_u} R h

@[reducible] noncomputable def ec23793_13752_1_631.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) ↦ ec23793_13752_1_190.{ec_u} R h

@[reducible] noncomputable def ec23793_13752_1_632.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → Semiring.{ec_u} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) ↦ ec23793_13752_1_195.{ec_u} R h h_1

@[reducible] noncomputable def ec23793_13752_1_633 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23793_13752_1_191 token token_1 token_2

@[reducible] noncomputable def ec23793_13752_1_635.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (x : R) ↦ ec23793_13752_1_193.{ec_u} R h x

@[reducible] noncomputable def ec23793_13752_1_641.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → PartialOrder.{ec_u} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : PartialOrder.{ec_u} R) (x : R) ↦ ec23793_13752_1_211.{ec_u} R h h_1 x

@[reducible] noncomputable def ec23793_13752_1_642 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23793_13752_1_633 token token_1 token_2)

@[reducible] noncomputable def ec23793_13752_1_643.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) ↦ ec23793_13752_1_218.{ec_u} R h h_1 x

@[reducible] noncomputable def ec23793_13752_1_644.{ec_u} :
    (R : Type ec_u) → (h : Semiring.{ec_u} R) → (h_1 : PartialOrder.{ec_u} R) → @FloorSemiring.{ec_u} R h h_1 → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (h_2 : @FloorSemiring.{ec_u} R h h_1) (x : R) ↦ ec23793_13752_1_198.{ec_u} R h h_1 h_2 x

@[reducible] noncomputable def ec23793_13752_1_648.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) ↦ ec23793_13752_1_630.{ec_u} R h

@[reducible] noncomputable def ec23793_13752_1_649.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) ↦ ec23793_13752_1_630.{ec_u} R h

@[reducible] noncomputable def ec23793_13752_1_650.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) ↦ ec23793_13752_1_631.{ec_u} R h

@[reducible] noncomputable def ec23793_13752_1_651 :
    Nat → Nat :=
  fun (y : Nat) ↦ ec23793_13752_1_34 y ec23793_13752_1_12

@[reducible] noncomputable def ec23793_13752_1_652 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (y : Nat) ↦ ec23793_13752_1_2 (ec23793_13752_1_651 y)

@[reducible] noncomputable def ec23793_13752_1_654.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → Semiring.{ec_u} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) ↦ ec23793_13752_1_632.{ec_u} R h h_1

@[reducible] noncomputable def ec23793_13752_1_655 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23793_13752_1_642 token token_1 token_2

@[reducible] noncomputable def ec23793_13752_1_656.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (x : R) ↦ ec23793_13752_1_635.{ec_u} R h x

@[reducible] noncomputable def ec23793_13752_1_658.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_649.{ec_u} R h y

@[reducible] noncomputable def ec23793_13752_1_659.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → PartialOrder.{ec_u} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : PartialOrder.{ec_u} R) (x : R) ↦ ec23793_13752_1_641.{ec_u} R h h_1 x

@[reducible] noncomputable def ec23793_13752_1_660 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (y : Nat) ↦ ec23793_13752_1_5 (@Eq.{1} Nat y ec23793_13752_1_13)

@[reducible] noncomputable def ec23793_13752_1_661 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (y : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Eq.{1} Nat y ec23793_13752_1_13)

@[reducible] noncomputable def ec23793_13752_1_662.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_649.{ec_u} R h (ec23793_13752_1_651 y)

@[reducible] noncomputable def ec23793_13752_1_663.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → Semiring.{ec_u} R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_650.{ec_u} R h (ec23793_13752_1_658.{ec_u} R h_1 y)

@[reducible] noncomputable def ec23793_13752_1_667.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → Semiring.{ec_u} R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_650.{ec_u} R h (ec23793_13752_1_662.{ec_u} R h_1 y)

@[reducible] noncomputable def ec23793_13752_1_668.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_658.{ec_u} R h y))

@[reducible] noncomputable def ec23793_13752_1_669.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_5 (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_658.{ec_u} R h y))

@[reducible] noncomputable def ec23793_13752_1_670.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_5 (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_662.{ec_u} R h y))

@[reducible] noncomputable def ec23793_13752_1_671.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.semi (Not (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_662.{ec_u} R h y)))

@[reducible] noncomputable def ec23793_13752_1_672.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_5 (Not (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_662.{ec_u} R h y)))

@[reducible] noncomputable def ec23793_13752_1_673.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.semi (Or (@Eq.{1} Nat y ec23793_13752_1_13) (Not (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_662.{ec_u} R h y))))

@[reducible] noncomputable def ec23793_13752_1_674.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (Not (@Eq.{1} Nat y ec23793_13752_1_13)) fun (x_1 : Not (@Eq.{1} Nat y ec23793_13752_1_13)) ↦ ec23793_13752_1_671.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_675.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.semi (And (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_658.{ec_u} R h y)) (Or (@Eq.{1} Nat y ec23793_13752_1_13) (Not (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_662.{ec_u} R h y)))))

@[reducible] noncomputable def ec23793_13752_1_676.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_658.{ec_u} R h y)) fun (x_1 : @LE.le.{ec_u} R (ec23793_13752_1_172.{ec_u} R h_1) x (ec23793_13752_1_658.{ec_u} R h y)) ↦ ec23793_13752_1_673.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_677.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_658.{ec_u} R h y

@[reducible] noncomputable def ec23793_13752_1_678.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (x : R) ↦ ec23793_13752_1_656.{ec_u} R h x

@[reducible] noncomputable def ec23793_13752_1_679.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_662.{ec_u} R h y

@[reducible] noncomputable def ec23793_13752_1_680 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23793_13752_1_655 token token_1 token_2 token_3

@[reducible] noncomputable def ec23793_13752_1_681.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → Semiring.{ec_u} R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_667.{ec_u} R h h_1 y

@[reducible] noncomputable def ec23793_13752_1_682.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → Semiring.{ec_u} R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_663.{ec_u} R h h_1 y

@[reducible] noncomputable def ec23793_13752_1_684.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_669.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_686.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_673.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_687.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_670.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_688.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_674.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_690.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_672.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_691.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_675.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_693.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_676.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_694.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_668.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_701.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_679.{ec_u} R h y

@[reducible] noncomputable def ec23793_13752_1_704 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23793_13752_1_680 token token_1 token_2 token_3

@[reducible] noncomputable def ec23793_13752_1_705.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → Semiring.{ec_u} R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_681.{ec_u} R h h_1 y

@[reducible] noncomputable def ec23793_13752_1_708.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_686.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_709.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_687.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_710.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_690.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_711.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_688.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_713.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → Nat → R :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_701.{ec_u} R h y

@[reducible] noncomputable def ec23793_13752_1_714 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23793_13752_1_704 token token_1 token_2 token_3

@[reducible] noncomputable def ec23793_13752_1_715.{ec_u} :
    (R : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → Semiring.{ec_u} R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (h_1 : Semiring.{ec_u} R) (y : Nat) ↦ ec23793_13752_1_705.{ec_u} R h h_1 y

@[reducible] noncomputable def ec23793_13752_1_717.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_710.{ec_u} R h h_1 x y

@[reducible] noncomputable def ec23793_13752_1_718.{ec_u} :
    (R : Type ec_u) → Semiring.{ec_u} R → PartialOrder.{ec_u} R → R → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (h : Semiring.{ec_u} R) (h_1 : PartialOrder.{ec_u} R) (x : R) (y : Nat) ↦ ec23793_13752_1_709.{ec_u} R h h_1 x y

/-! ## Tests -/

@[reducible] noncomputable def ec23793_14720_1_0 :
    Rat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Rat OAI.NumberTheory.Transcendence.Effective.repRat

@[reducible] noncomputable def ec23793_14720_1_1 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first (OAI.NumberTheory.Transcendence.Effective.EProg.first OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23793_14720_1_2 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second (OAI.NumberTheory.Transcendence.Effective.EProg.first OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23793_14720_1_3 :
    (Nat → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eInput.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23793_14720_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23793_14720_1_5 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec23793_14720_1_4

@[reducible] noncomputable def ec23793_14720_1_6 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec23793_14720_1_1

@[reducible] noncomputable def ec23793_14720_1_7 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second ec23793_14720_1_1

@[reducible] noncomputable def ec23793_14720_1_8 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second ec23793_14720_1_7

@[reducible] noncomputable def ec23793_14720_1_9 :
    NonAssocSemiring.{0} Rat :=
  @Semiring.toNonAssocSemiring.{0} Rat (@CommSemiring.toSemiring.{0} Rat Rat.commSemiring)

@[reducible] noncomputable def ec23793_14720_1_10 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec23793_14720_1_5

@[reducible] noncomputable def ec23793_14720_1_11 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first ec23793_14720_1_7

@[reducible] noncomputable def ec23793_14720_1_12 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second ec23793_14720_1_10

@[reducible] noncomputable def ec23793_14720_1_13 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec23793_14720_1_8

@[reducible] noncomputable def ec23793_14720_1_15.{ec_u} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 2} (Type ec_u) fun (R : Type ec_u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (NatCast.{ec_u} R) fun [inst_1 : NatCast.{ec_u} R] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (Nat → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} Nat (fun (a : Nat) ↦ R) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ inst) (@Nat.cast.{ec_u} R inst_1)) (ec23793_14720_1_3 fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (Nat.AtLeastTwo n) fun [inst_2 : Nat.AtLeastTwo n] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} R inst (@OfNat.ofNat.{ec_u} R n (@instOfNatAtLeastTwo.{ec_u} R n inst_1 inst_2)))

@[reducible] noncomputable def ec23793_14720_1_20.{ec_u} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (R : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (NonAssocSemiring.{0} R) fun [inst : NonAssocSemiring.{0} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} R) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 2} (Type ec_u) fun (S : Type ec_u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (NonAssocSemiring.{ec_u} S) fun [inst_2 : NonAssocSemiring.{ec_u} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} S) fun [inst_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u + 1} (@RingHom.{0, ec_u} R S inst inst_2) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{0, ec_u} R S inst inst_2 inst_1 inst_3) fun (f : @RingHom.{0, ec_u} R S inst inst_2) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (R → S) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} R (fun (a : R) ↦ S) inst_1 fun (x : R) ↦ inst_3) (@DFunLike.coe.{ec_u + 1, 1, ec_u + 1} (@RingHom.{0, ec_u} R S inst inst_2) R (fun (x : R) ↦ S) (@RingHom.instFunLike.{0, ec_u} R S inst inst_2) f)

@[reducible] noncomputable def ec23793_14720_1_22.{ec_u} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 2} (Type ec_u) fun (R : Type ec_u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (AddGroupWithOne.{ec_u} R) fun [inst_1 : AddGroupWithOne.{ec_u} R] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (Nat → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} Nat (fun (a : Nat) ↦ R) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ inst) (@Nat.cast.{ec_u} R (@AddMonoidWithOne.toNatCast.{ec_u} R (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} R inst_1)))) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, ec_u} R (fun (x : R) ↦ R) inst fun (x : R) ↦ inst) fun (x : R) ↦ @Neg.neg.{ec_u} R (@NegZeroClass.toNeg.{ec_u} R (@SubNegZeroMonoid.toNegZeroClass.{ec_u} R (@SubtractionMonoid.toSubNegZeroMonoid.{ec_u} R (@AddGroup.toSubtractionMonoid.{ec_u} R (@AddGroupWithOne.toAddGroup.{ec_u} R inst_1))))) x) (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (Int → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} Int (fun (a : Int) ↦ R) OAI.NumberTheory.Transcendence.Effective.repInt fun (x : Int) ↦ inst) (@Int.cast.{ec_u} R (@AddGroupWithOne.toIntCast.{ec_u} R inst_1))))

@[reducible] noncomputable def ec23793_14720_1_25.{ec_u} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 2} (Type ec_u) fun (K : Type ec_u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (DivisionRing.{ec_u} K) fun [inst_1 : DivisionRing.{ec_u} K] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (@Algebra.{0, ec_u} Rat K Rat.commSemiring (@Ring.toSemiring.{ec_u} K (@DivisionRing.toRing.{ec_u} K inst_1))) fun [inst_2 : @Algebra.{0, ec_u} Rat K Rat.commSemiring (@Ring.toSemiring.{ec_u} K (@DivisionRing.toRing.{ec_u} K inst_1))] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (Rat → K) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} Rat (fun (a : Rat) ↦ K) OAI.NumberTheory.Transcendence.Effective.repRat fun (x : Rat) ↦ inst) (@Rat.cast.{ec_u} K (@DivisionRing.toRatCast.{ec_u} K inst_1))) (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (@RingHom.{0, ec_u} Rat K ec23793_14720_1_9 (@Semiring.toNonAssocSemiring.{ec_u} K (@Ring.toSemiring.{ec_u} K (@DivisionRing.toRing.{ec_u} K inst_1)))) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{0, ec_u} Rat K ec23793_14720_1_9 (@Semiring.toNonAssocSemiring.{ec_u} K (@Ring.toSemiring.{ec_u} K (@DivisionRing.toRing.{ec_u} K inst_1))) OAI.NumberTheory.Transcendence.Effective.repRat inst) (@Algebra.algebraMap.{0, ec_u} Rat K Rat.commSemiring (@Ring.toSemiring.{ec_u} K (@DivisionRing.toRing.{ec_u} K inst_1)) inst_2))

@[reducible] noncomputable def ec23793_14720_1_27.{ec_u} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 2} (Type ec_u) fun (R : Type ec_u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (DivInvMonoid.{ec_u} R) fun [inst_1 : DivInvMonoid.{ec_u} R] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (R → R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, ec_u} R (fun (x : R) ↦ R → R) inst fun (x : R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, ec_u} R (fun (y : R) ↦ R) inst fun (x : R) ↦ inst) fun (x y : R) ↦ @HMul.hMul.{ec_u, ec_u, ec_u} R R R (@instHMul.{ec_u} R (@MulOne.toMul.{ec_u} R (@MulOneClass.toMulOne.{ec_u} R (@Monoid.toMulOneClass.{ec_u} R (@DivInvMonoid.toMonoid.{ec_u} R inst_1))))) x y) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, ec_u} R (fun (x : R) ↦ R) inst fun (x : R) ↦ inst) fun (x : R) ↦ @Inv.inv.{ec_u} R (@DivInvMonoid.toInv.{ec_u} R inst_1) x) (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (R → R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, ec_u} R (fun (x : R) ↦ R → R) inst fun (x : R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, ec_u} R (fun (y : R) ↦ R) inst fun (x : R) ↦ inst) fun (x y : R) ↦ @HDiv.hDiv.{ec_u, ec_u, ec_u} R R R (@instHDiv.{ec_u} R (@DivInvMonoid.toDiv.{ec_u} R inst_1)) x y))

@[reducible] noncomputable def ec23793_14720_1_29.{ec_u} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 2} (Type ec_u) fun (K : Type ec_u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u + 1} (DivisionRing.{ec_u} K) fun [inst_1 : DivisionRing.{ec_u} K] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (Int → K) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} Int (fun (a : Int) ↦ K) OAI.NumberTheory.Transcendence.Effective.repInt fun (x : Int) ↦ inst) (@Int.cast.{ec_u} K (@AddGroupWithOne.toIntCast.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K inst_1))))) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (Nat → K) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} Nat (fun (a : Nat) ↦ K) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ inst) (@Nat.cast.{ec_u} K (@AddMonoidWithOne.toNatCast.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K inst_1)))))) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (K → K → K) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, ec_u} K (fun (x : K) ↦ K → K) inst fun (x : K) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, ec_u} K (fun (y : K) ↦ K) inst fun (x : K) ↦ inst) fun (x y : K) ↦ @HDiv.hDiv.{ec_u, ec_u, ec_u} K K K (@instHDiv.{ec_u} K (@DivInvMonoid.toDiv.{ec_u} K (@DivisionRing.toDivInvMonoid.{ec_u} K inst_1))) x y) (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (Rat → K) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} Rat (fun (a : Rat) ↦ K) OAI.NumberTheory.Transcendence.Effective.repRat fun (x : Rat) ↦ inst) (@Rat.cast.{ec_u} K (@DivisionRing.toRatCast.{ec_u} K inst_1)))))

@[reducible] noncomputable def ec23793_14720_1_59.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Semifield.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @Field.toSemifield.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_60.{ec_u} :
    (K : Type ec_u) → SMul.{0, ec_u} Rat K → HSMul.{0, ec_u, ec_u} Rat K K :=
  fun (K : Type ec_u) ↦ @instHSMul.{0, ec_u} Rat K

@[reducible] noncomputable def ec23793_14720_1_62.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → DivisionRing.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @Field.toDivisionRing.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_63.{ec_u} :
    (K : Type ec_u) → OfNat.{ec_u} K (nat_lit 2) → K :=
  fun (K : Type ec_u) ↦ @OfNat.ofNat.{ec_u} K (nat_lit 2)

@[reducible] noncomputable def ec23793_14720_1_64.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} K inst

@[reducible] noncomputable def ec23793_14720_1_65.{ec_u} :
    (K : Type ec_u) → HMul.{ec_u, ec_u, ec_u} K K K → K → K → K :=
  fun (K : Type ec_u) ↦ @HMul.hMul.{ec_u, ec_u, ec_u} K K K

@[reducible] noncomputable def ec23793_14720_1_66.{ec_u} :
    (K : Type ec_u) → HSMul.{0, ec_u, ec_u} Rat K K → Rat → K → K :=
  fun (K : Type ec_u) ↦ @HSMul.hSMul.{0, ec_u, ec_u} Rat K K

@[reducible] noncomputable def ec23793_14720_1_67.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → DivInvMonoid.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @DivisionRing.toDivInvMonoid.{ec_u} K (ec23793_14720_1_62.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_68.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Ring.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @DivisionRing.toRing.{ec_u} K (ec23793_14720_1_62.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_69.{ec_u} :
    (K : Type ec_u) → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → @Algebra.{0, ec_u} Rat K Rat.commSemiring (@Ring.toSemiring.{ec_u} K (@DivisionRing.toRing.{ec_u} K (ec23793_14720_1_62.{ec_u} K inst))) :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) (inst_1 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst))))) ↦ @DivisionRing.toRatAlgebra.{ec_u} K (ec23793_14720_1_62.{ec_u} K inst) inst_1

@[reducible] noncomputable def ec23793_14720_1_70.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Semiring.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @Ring.toSemiring.{ec_u} K (ec23793_14720_1_68.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_71.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} (K → K) :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, ec_u} K (fun (y : K) ↦ K) inst fun (x : K) ↦ inst

@[reducible] noncomputable def ec23793_14720_1_72.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Semiring.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @CommSemiring.toSemiring.{ec_u} K (@Semifield.toCommSemiring.{ec_u} K (ec23793_14720_1_59.{ec_u} K inst))

@[reducible] noncomputable def ec23793_14720_1_73.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → AddGroupWithOne.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @Ring.toAddGroupWithOne.{ec_u} K (ec23793_14720_1_68.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_74.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Distrib.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @instDistribOfSemiring.{ec_u} K (ec23793_14720_1_72.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_75.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → AddMonoidWithOne.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (ec23793_14720_1_73.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_76.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → NonAssocSemiring.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @Semiring.toNonAssocSemiring.{ec_u} K (ec23793_14720_1_70.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_77.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → (K → K) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (K → K) (ec23793_14720_1_71.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_78.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → (Rat → K) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (Rat → K) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} Rat (fun (a : Rat) ↦ K) OAI.NumberTheory.Transcendence.Effective.repRat fun (x : Rat) ↦ inst)

@[reducible] noncomputable def ec23793_14720_1_79.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Zero.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @MulZeroClass.toZero.{ec_u} K (@instMulZeroClassOfSemiring.{ec_u} K (ec23793_14720_1_72.{ec_u} K inst))

@[reducible] noncomputable def ec23793_14720_1_80.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Add.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @Distrib.toAdd.{ec_u} K (ec23793_14720_1_74.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_81.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → NatCast.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @AddMonoidWithOne.toNatCast.{ec_u} K (ec23793_14720_1_75.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_82.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Mul.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @Distrib.toMul.{ec_u} K (ec23793_14720_1_74.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_83.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → One.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @AddMonoidWithOne.toOne.{ec_u} K (ec23793_14720_1_75.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_84.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → AddMonoid.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @AddMonoidWithOne.toAddMonoid.{ec_u} K (ec23793_14720_1_75.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_85.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → K → K → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @HDiv.hDiv.{ec_u, ec_u, ec_u} K K K (@instHDiv.{ec_u} K (@DivInvMonoid.toDiv.{ec_u} K (ec23793_14720_1_67.{ec_u} K inst)))

@[reducible] noncomputable def ec23793_14720_1_86.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → AddZeroClass.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @AddMonoid.toAddZeroClass.{ec_u} K (ec23793_14720_1_84.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_87.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Nat.AtLeastTwo (nat_lit 2) → OfNat.{ec_u} K (nat_lit 2) :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @instOfNatAtLeastTwo.{ec_u} K (nat_lit 2) (ec23793_14720_1_81.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_88.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Inv.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @InvOneClass.toInv.{ec_u} K (@DivInvOneMonoid.toInvOneClass.{ec_u} K (@DivisionMonoid.toDivInvOneMonoid.{ec_u} K (@DivisionCommMonoid.toDivisionMonoid.{ec_u} K (@CommGroupWithZero.toDivisionCommMonoid.{ec_u} K (@Semifield.toCommGroupWithZero.{ec_u} K (ec23793_14720_1_59.{ec_u} K inst))))))

@[reducible] noncomputable def ec23793_14720_1_89.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @OfNat.ofNat.{ec_u} K (nat_lit 1) (@One.toOfNat1.{ec_u} K (ec23793_14720_1_83.{ec_u} K inst))

@[reducible] noncomputable def ec23793_14720_1_90.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → K → K → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @HAdd.hAdd.{ec_u, ec_u, ec_u} K K K (@instHAdd.{ec_u} K (ec23793_14720_1_80.{ec_u} K inst))

@[reducible] noncomputable def ec23793_14720_1_91.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Zero.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @AddZero.toZero.{ec_u} K (@AddZeroClass.toAddZero.{ec_u} K (ec23793_14720_1_86.{ec_u} K inst))

@[reducible] noncomputable def ec23793_14720_1_92.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_78.{ec_u} K inst (@Rat.cast.{ec_u} K (@DivisionRing.toRatCast.{ec_u} K (ec23793_14720_1_62.{ec_u} K inst_1)))

@[reducible] noncomputable def ec23793_14720_1_93.{ec_u} :
    (K : Type ec_u) → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → @RingHom.{0, ec_u} Rat K (@Semiring.toNonAssocSemiring.{0} Rat (@CommSemiring.toSemiring.{0} Rat Rat.commSemiring)) (@Semiring.toNonAssocSemiring.{ec_u} K (ec23793_14720_1_70.{ec_u} K inst)) :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) (inst_1 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst))))) ↦ @Algebra.algebraMap.{0, ec_u} Rat K Rat.commSemiring (ec23793_14720_1_70.{ec_u} K inst) (ec23793_14720_1_69.{ec_u} K inst inst_1)

@[reducible] noncomputable def ec23793_14720_1_94.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Neg.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @NegZeroClass.toNeg.{ec_u} K (@SubNegZeroMonoid.toNegZeroClass.{ec_u} K (@SubtractionMonoid.toSubNegZeroMonoid.{ec_u} K (@SubtractionCommMonoid.toSubtractionMonoid.{ec_u} K (@AddCommGroup.toDivisionAddCommMonoid.{ec_u} K (@Ring.toAddCommGroup.{ec_u} K (ec23793_14720_1_68.{ec_u} K inst))))))

@[reducible] noncomputable def ec23793_14720_1_95.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → (K → K → K) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (K → K → K) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u + 1, ec_u} K (fun (x : K) ↦ K → K) inst fun (x : K) ↦ ec23793_14720_1_71.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_97.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_64.{ec_u} K inst (ec23793_14720_1_89.{ec_u} K inst_1)

@[reducible] noncomputable def ec23793_14720_1_98.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (Int → K) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} Int (fun (a : Int) ↦ K) OAI.NumberTheory.Transcendence.Effective.repInt fun (x : Int) ↦ inst) (@Int.cast.{ec_u} K (@AddGroupWithOne.toIntCast.{ec_u} K (ec23793_14720_1_73.{ec_u} K inst_1)))

@[reducible] noncomputable def ec23793_14720_1_99.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_77.{ec_u} K inst fun (x : K) ↦ @Inv.inv.{ec_u} K (@DivInvMonoid.toInv.{ec_u} K (ec23793_14720_1_67.{ec_u} K inst_1)) x

@[reducible] noncomputable def ec23793_14720_1_100.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (Nat → K) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u} Nat (fun (a : Nat) ↦ K) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ inst) (@Nat.cast.{ec_u} K (ec23793_14720_1_81.{ec_u} K inst_1))

@[reducible] noncomputable def ec23793_14720_1_101.{ec_u} :
    (K : Type ec_u) → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → Rat → K → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) (inst_1 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst))))) ↦ ec23793_14720_1_66.{ec_u} K (ec23793_14720_1_60.{ec_u} K (@Algebra.toSMul.{0, ec_u} Rat K Rat.commSemiring (ec23793_14720_1_70.{ec_u} K inst) (ec23793_14720_1_69.{ec_u} K inst inst_1)))

@[reducible] noncomputable def ec23793_14720_1_104.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_77.{ec_u} K inst fun (x : K) ↦ @Inv.inv.{ec_u} K (ec23793_14720_1_88.{ec_u} K inst_1) x

@[reducible] noncomputable def ec23793_14720_1_105.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → K → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ ec23793_14720_1_85.{ec_u} K inst (ec23793_14720_1_89.{ec_u} K inst)

@[reducible] noncomputable def ec23793_14720_1_106.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_77.{ec_u} K inst fun (x : K) ↦ @Neg.neg.{ec_u} K (@NegZeroClass.toNeg.{ec_u} K (@SubNegZeroMonoid.toNegZeroClass.{ec_u} K (@SubtractionMonoid.toSubNegZeroMonoid.{ec_u} K (@AddGroup.toSubtractionMonoid.{ec_u} K (@AddGroupWithOne.toAddGroup.{ec_u} K (ec23793_14720_1_73.{ec_u} K inst_1)))))) x

@[reducible] noncomputable def ec23793_14720_1_107.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_77.{ec_u} K inst fun (x : K) ↦ @Neg.neg.{ec_u} K (ec23793_14720_1_94.{ec_u} K inst_1) x

@[reducible] noncomputable def ec23793_14720_1_108.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_95.{ec_u} K inst fun (x y : K) ↦ ec23793_14720_1_85.{ec_u} K inst_1 x y

@[reducible] noncomputable def ec23793_14720_1_109.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_95.{ec_u} K inst fun (x y : K) ↦ ec23793_14720_1_65.{ec_u} K (@instHMul.{ec_u} K (ec23793_14720_1_82.{ec_u} K inst_1)) x y

@[reducible] noncomputable def ec23793_14720_1_110.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_95.{ec_u} K inst fun (x y : K) ↦ ec23793_14720_1_65.{ec_u} K (@instHMul.{ec_u} K (@Distrib.toMul.{ec_u} K (@instDistribOfSemiring.{ec_u} K (ec23793_14720_1_70.{ec_u} K inst_1)))) x y

@[reducible] noncomputable def ec23793_14720_1_111.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → SMul.{0, ec_u} Rat K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ @SMulZeroClass.toSMul.{0, ec_u} Rat K (ec23793_14720_1_91.{ec_u} K inst) (@DistribSMul.toSMulZeroClass.{0, ec_u} Rat K (ec23793_14720_1_86.{ec_u} K inst) (@Rat.instDistribSMul.{ec_u} K (ec23793_14720_1_62.{ec_u} K inst)))

@[reducible] noncomputable def ec23793_14720_1_112.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) (inst_2 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst_1))))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u + 1} (@RingHom.{0, ec_u} Rat K ec23793_14720_1_9 (ec23793_14720_1_76.{ec_u} K inst_1)) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{0, ec_u} Rat K ec23793_14720_1_9 (ec23793_14720_1_76.{ec_u} K inst_1) OAI.NumberTheory.Transcendence.Effective.repRat inst) (ec23793_14720_1_93.{ec_u} K inst_1 inst_2)

@[reducible] noncomputable def ec23793_14720_1_116.{ec_u} :
    (K : Type ec_u) → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → Rat → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) (inst_1 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst))))) ↦ @DFunLike.coe.{ec_u + 1, 1, ec_u + 1} (@RingHom.{0, ec_u} Rat K ec23793_14720_1_9 (ec23793_14720_1_76.{ec_u} K inst)) Rat (fun (x : Rat) ↦ K) (@RingHom.instFunLike.{0, ec_u} Rat K ec23793_14720_1_9 (ec23793_14720_1_76.{ec_u} K inst)) (ec23793_14720_1_93.{ec_u} K inst inst_1)

@[reducible] noncomputable def ec23793_14720_1_117.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Rat → K → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ ec23793_14720_1_66.{ec_u} K (ec23793_14720_1_60.{ec_u} K (ec23793_14720_1_111.{ec_u} K inst))

@[reducible] noncomputable def ec23793_14720_1_119.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec23793_14720_1_108.{ec_u} K inst inst_1) (ec23793_14720_1_92.{ec_u} K inst inst_1)

@[reducible] noncomputable def ec23793_14720_1_122.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → NatCast.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ ec23793_14720_1_81.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_123.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → DivInvMonoid.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ ec23793_14720_1_67.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_124.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → (K → K) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) ↦ ec23793_14720_1_77.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_125.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → K → K → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ ec23793_14720_1_90.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_127.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → (K → K → K) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) ↦ ec23793_14720_1_95.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_128.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) ↦ ec23793_14720_1_64.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_129.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → DivisionRing.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ ec23793_14720_1_62.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_130 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec23793_14720_1_132.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_109.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_135 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23793_14720_1_130 token)

@[reducible] noncomputable def ec23793_14720_1_136.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_110.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_139.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_106.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_140.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_104.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_142.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_97.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_143.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_99.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_144.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_108.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_145.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_100.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_149.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_107.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_150.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_98.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_153.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_119.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_154.{ec_u} :
    (K : Type ec_u) → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → Rat → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) (inst_1 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst))))) ↦ ec23793_14720_1_116.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_155.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_92.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_156.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Rat → K → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) (x : Rat) ↦ ec23793_14720_1_117.{ec_u} K inst x

@[reducible] noncomputable def ec23793_14720_1_157.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) (inst_2 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst_1))))) ↦ ec23793_14720_1_112.{ec_u} K inst inst_1 inst_2

@[reducible] noncomputable def ec23793_14720_1_158.{ec_u} :
    (K : Type ec_u) → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → Rat → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) (inst_1 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst))))) (x : Rat) ↦ ec23793_14720_1_154.{ec_u} K inst inst_1 x

@[reducible] noncomputable def ec23793_14720_1_160.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → Rat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) (inst_2 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst_1))))) (x : Rat) ↦ ec23793_14720_1_128.{ec_u} K inst (ec23793_14720_1_158.{ec_u} K inst_1 inst_2 x)

@[reducible] noncomputable def ec23793_14720_1_161.{ec_u} :
    (K : Type ec_u) → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → Rat → K → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) (inst_1 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst))))) (x : Rat) ↦ ec23793_14720_1_125.{ec_u} K inst (ec23793_14720_1_158.{ec_u} K inst inst_1 x)

@[reducible] noncomputable def ec23793_14720_1_173.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) ↦ ec23793_14720_1_128.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_175.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → NatCast.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ ec23793_14720_1_122.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_176.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → DivisionRing.{ec_u} K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) ↦ ec23793_14720_1_129.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_177 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23793_14720_1_135 token token_1

@[reducible] noncomputable def ec23793_14720_1_178.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → (K → K) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) ↦ ec23793_14720_1_124.{ec_u} K inst

@[reducible] noncomputable def ec23793_14720_1_179.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_136.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_180.{ec_u} :
    (K : Type ec_u) → Field.{ec_u} K → Rat → K → K :=
  fun (K : Type ec_u) (inst : Field.{ec_u} K) (x : Rat) ↦ ec23793_14720_1_156.{ec_u} K inst x

@[reducible] noncomputable def ec23793_14720_1_181.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → Field.{ec_u} K → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) ↦ ec23793_14720_1_155.{ec_u} K inst inst_1

@[reducible] noncomputable def ec23793_14720_1_187.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) (inst_2 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst_1))))) ↦ ec23793_14720_1_157.{ec_u} K inst inst_1 inst_2

@[reducible] noncomputable def ec23793_14720_1_190.{ec_u} :
    (K : Type ec_u) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K → (inst : Field.{ec_u} K) → @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst)))) → Rat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (K : Type ec_u) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} K) (inst_1 : Field.{ec_u} K) (inst_2 : @CharZero.{ec_u} K (@AddGroupWithOne.toAddMonoidWithOne.{ec_u} K (@Ring.toAddGroupWithOne.{ec_u} K (@DivisionRing.toRing.{ec_u} K (@Field.toDivisionRing.{ec_u} K inst_1))))) (x : Rat) ↦ ec23793_14720_1_160.{ec_u} K inst inst_1 inst_2 x

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Finsupp
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective finitely supported functions

Builds on the sparse representation, including semidecidable equality
over semidecidable label and coefficient types.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open _root_.OAI.NumberTheory.Transcendence.Effective.Vector


variable {ι M : Type*} [AddCommMonoid M]

universe u_3 u_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_0.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 2} (Type (max ec_u_3 ec_u_4)) fun (α : Type (max ec_u_3 ec_u_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_3 ec_u_4) + 1} (List.{max ec_u_3 ec_u_4} α → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_3 ec_u_4) + 1, 0} (List.{max ec_u_3 ec_u_4} α) (fun (a : List.{max ec_u_3 ec_u_4} α) ↦ Nat) (@OAI.NumberTheory.Transcendence.Effective.repList.{max ec_u_3 ec_u_4} α inst) fun (x : List.{max ec_u_3 ec_u_4} α) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) (@List.length.{max ec_u_3 ec_u_4} α)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_1.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_1404_1_0.{ec_u_3, ec_u_4} OAI.NumberTheory.Transcendence.Effective.can_list_length.{max ec_u_3 ec_u_4}

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_2.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_1404_1_1.{ec_u_3, ec_u_4} OAI.NumberTheory.Transcendence.Effective.EProg.here

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_3.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (α : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 2} (Type ec_u_4) fun (β : Type ec_u_4) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_3 + 1) (ec_u_4 + 1)} (Prod.{ec_u_3, ec_u_4} α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_3 + 1) (ec_u_4 + 1), ec_u_4} (Prod.{ec_u_3, ec_u_4} α β) (fun (self : Prod.{ec_u_3, ec_u_4} α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_3, ec_u_4} α β inst inst_1) fun (x : Prod.{ec_u_3, ec_u_4} α β) ↦ inst_1) (@Prod.snd.{ec_u_3, ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_4.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (α : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 2} (Type ec_u_4) fun (β : Type ec_u_4) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_3 + 1) (ec_u_4 + 1)} (Prod.{ec_u_3, ec_u_4} α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_3 + 1) (ec_u_4 + 1), ec_u_3} (Prod.{ec_u_3, ec_u_4} α β) (fun (self : Prod.{ec_u_3, ec_u_4} α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_3, ec_u_4} α β inst inst_1) fun (x : Prod.{ec_u_3, ec_u_4} α β) ↦ inst) (@Prod.fst.{ec_u_3, ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_7.{ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 2} (Type ec_u_4) fun (α : Type ec_u_4) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_4 + 1} ((Fin n → α) → List.{ec_u_4} α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_4 + 1, ec_u_4} (Fin n → α) (fun (f : Fin n → α) ↦ List.{ec_u_4} α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_4} (Fin n) (fun (a : Fin n) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repFin n) fun (x : Fin n) ↦ inst) fun (x : Fin n → α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{ec_u_4} α inst) (@List.ofFn.{ec_u_4} α n)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_8.{ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 2} (Type ec_u_4) fun (β : Type ec_u_4) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_4 + 1} (α → β → Prod.{0, ec_u_4} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_4} α (fun (fst : α) ↦ β → Prod.{0, ec_u_4} α β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_4 + 1, ec_u_4} β (fun (snd : β) ↦ Prod.{0, ec_u_4} α β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repProd.{0, ec_u_4} α β inst inst_1) (@Prod.mk.{0, ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_9.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (α : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 2} (Type ec_u_4) fun (β : Type ec_u_4) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_3 + 1) (ec_u_4 + 1)} (α → β → Prod.{ec_u_3, ec_u_4} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_3 + 1, max ec_u_3 ec_u_4} α (fun (fst : α) ↦ β → Prod.{ec_u_3, ec_u_4} α β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_4 + 1, max ec_u_3 ec_u_4} β (fun (snd : β) ↦ Prod.{ec_u_3, ec_u_4} α β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_3, ec_u_4} α β inst inst_1) (@Prod.mk.{ec_u_3, ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_11.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_1404_1_9.{ec_u_3, ec_u_4} OAI.NumberTheory.Transcendence.Effective.can_pair.{ec_u_3, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_12.{ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_1404_1_8.{ec_u_4} OAI.NumberTheory.Transcendence.Effective.can_pair.{0, ec_u_4}

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_13.{ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_1404_1_12.{ec_u_4} OAI.NumberTheory.Transcendence.Effective.EProg.here

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_14.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 2} (Type (max ec_u_3 ec_u_4)) fun (α : Type (max ec_u_3 ec_u_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_3 ec_u_4) + 1} ((as : List.{max ec_u_3 ec_u_4} α) → Fin (@List.length.{max ec_u_3 ec_u_4} α as) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_3 ec_u_4) + 1, max ec_u_3 ec_u_4} (List.{max ec_u_3 ec_u_4} α) (fun (as : List.{max ec_u_3 ec_u_4} α) ↦ Fin (@List.length.{max ec_u_3 ec_u_4} α as) → α) (@OAI.NumberTheory.Transcendence.Effective.repList.{max ec_u_3 ec_u_4} α inst) fun (x : List.{max ec_u_3 ec_u_4} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, max ec_u_3 ec_u_4} (Fin (@List.length.{max ec_u_3 ec_u_4} α x)) (fun (a : Fin (@List.length.{max ec_u_3 ec_u_4} α x)) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repFin (@List.length.{max ec_u_3 ec_u_4} α x)) fun (x : Fin (@List.length.{max ec_u_3 ec_u_4} α x)) ↦ inst) (@List.get.{max ec_u_3 ec_u_4} α)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_15.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec91050_1404_1_14.{ec_u_3, ec_u_4} OAI.NumberTheory.Transcendence.Effective.can_list_get.{max ec_u_3 ec_u_4}

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_16.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_1404_1_15.{ec_u_3, ec_u_4} (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_17.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 2} (α → Type (max ec_u_3 ec_u_4)) fun (β : α → Type (max ec_u_3 ec_u_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 1} ((x : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} (β x)) fun [inst_1 : (x : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} (β x)] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_3 ec_u_4) + 1} ((fst : α) → β fst → @Sigma.{0, max ec_u_3 ec_u_4} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, max ec_u_3 ec_u_4} α (fun (fst : α) ↦ β fst → @Sigma.{0, max ec_u_3 ec_u_4} α β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_3 ec_u_4) + 1, max ec_u_3 ec_u_4} (β x) (fun (snd : β x) ↦ @Sigma.{0, max ec_u_3 ec_u_4} α β) (inst_1 x) fun (x : β x) ↦ @OAI.NumberTheory.Transcendence.Effective.repSigma.{0, max ec_u_3 ec_u_4} α β inst inst_1) (@Sigma.mk.{0, max ec_u_3 ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_18.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec91050_1404_1_16.{ec_u_3, ec_u_4} OAI.NumberTheory.Transcendence.Effective.EProg.here

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_41.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → Prod.{ec_u_3, ec_u_4} ι M → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ @Prod.fst.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_42.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → ι → M → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ @Prod.mk.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_43.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → Prod.{ec_u_3, ec_u_4} ι M → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ @Prod.snd.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_44.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_3 + 1} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_45.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (as : List.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (@List.length.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) as) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ @List.get.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_46.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → List.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ @List.length.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_48.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_4 + 1) (ec_u_3 + 1)} (Prod.{ec_u_3, ec_u_4} ι M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ @OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_3, ec_u_4} ι M h h_1

universe u_5

universe u_6

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_BundleCriterion
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Semantic certificate: boundaries and canonical bundles

For brevity we package for smooth proper integral varieties over
characteristic zero fields, as needed in statements A, B and C.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry
namespace BoundaryProperties

variable {X : Scheme.{0}}

/-- Standard realization of a line as an invertible sheaf. -/
abbrev sheaf (L : X.Line) : X.Modules := X.modFunctor.obj L.toMod

/-- Free locally, rank n: local sections forming stalkwise bases. -/
def LocFree (M : X.Modules) (n : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Fin n → Γ(M, U),
    ∀ y (hy : y ∈ U), ∃ b : Module.Basis (Fin n) (X.Os y) (M.presheaf.stalk y),
      ∀ i, b i = M.presheaf.germ U y hy (s i)

/-- Exterior product: alternating map of module sheaves. -/
@[ext]
structure Alt (M P : X.Modules) (n : ℕ) where
  app (U : X.Opens) : Γ(M, U) [⋀^Fin n]→ₗ[Γ(X, U)] Γ(P, U)
  natural {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M, U)) :
    P.presheaf.map i.op (app U v) =
      app V (fun j => M.presheaf.map i.op (v j))

/-- P is exterior power sheaf via universal property. -/
def IsExterior (M P : X.Modules) (n : ℕ) : Prop :=
  ∃ a : Alt M P n, ∀ (N : X.Modules) (b : Alt M N n),
    ∃! h : P ⟶ N, ∀ U v, h.app U (a.app U v) = b.app U v

/-- Kähler differential sheaf via universal property
(Mathlib derivations into module sheaves). -/
def IsKaehler {S : Scheme.{0}} (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ d : PresheafOfModules.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c,
    ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val)

/-- For a line L: I is an effective Cartier divisor with corresponding line L, i.e.,
L has a section whose zero scheme is I and whose germ is
a nonzerodivisor everywhere in a stalk frame. -/
def IsDivisorLine (I : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ s : Γ(L, ⊤), ∀ x, ∃ e : L.presheaf.stalk x ≃ₗ[X.Os x] X.Os x,
    let a := e (L.presheaf.germ ⊤ x trivial s)
    I.stalk x = Ideal.span {a} ∧ a ∈ nonZeroDivisors (X.Os x)

variable {k : Type} [Field k]

/-- Conclusions over integral schemes proper over a field of characteristic zero. -/
structure Facts (π : X ⟶ Sp k) : Prop where
  snc (D : Set X) : SNC π D ↔ Smooth π ∧ IsClosed D ∧ ParameterSNC (boundaryIdeal D)
  nc [Smooth π] (D : Set X) : NC π D ↔ IsClosed D ∧ ParameterNC (boundaryIdeal D)
  sncIdeal [Smooth π] (I : X.IdealSheafData) :
    ParameterSNC I ↔ SNC π I.support ∧ I = boundaryIdeal I.support
  ncIdeal [Smooth π] (I : X.IdealSheafData) :
    ParameterNC I ↔ NC π I.support ∧ I = boundaryIdeal I.support
  coordinates (D : Set X) :
    (NC π D ↔ EtaleLocallyCrossing π D) ∧
      (SNC π D ↔ ZariskiLocallyCrossing π D)
  geometric [Smooth π] {K : Type} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
      {X' : Scheme.{0}} {p : X' ⟶ X} {π' : X' ⟶ Sp K} :
    IsPullback p π' π (Sp.map (algebraMap k K)) →
    (∀ D, NC π D ↔ NC π' (p ⁻¹' D)) ∧
      ∀ I : X.IdealSheafData, ParameterNC I ↔ ParameterNC (I.comap p)
  subset (D : Set X) : SNC π D → NC π D
  empty [Smooth π] : SNC π ∅ ∧ (logCanonical π ∅).Isomorphic (canonical π)
  divisor (D : Set X) : NC π D →
    ((boundaryIdeal D).support : Set X) = D ∧
    IsReduced (boundaryIdeal D).subscheme ∧
    IsDivisorLine (boundaryIdeal D) (sheaf (boundaryLine D))
  canonical [Smooth π] :
    ∃ (n : ℕ) (M : X.Modules), topologicalKrullDim X = n ∧ IsKaehler π M ∧ LocFree M n ∧
      IsExterior M (sheaf (canonical π)) n

end BoundaryProperties

def LogMeaning : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ Sp k) [IsProper π], BoundaryProperties.Facts π

end OAI.NumberTheory.Vojta.Geometry
end
end
end


