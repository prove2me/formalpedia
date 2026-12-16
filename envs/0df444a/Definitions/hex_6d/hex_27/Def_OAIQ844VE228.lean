-- Prove2me | Definitions.hex_6d.hex_27.Def_OAIQ844VE228
-- name    : OAIQ844VE228
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:52:39.256194+00:00
-- url     : https://prove2.me/theorems/6d2765c2-6031-529e-aef0-533fde0bddf4
-- title:
--   Definitions bundle OAIQ844VE228 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 199 declarations of OpenAI's Lean: 182 definitions and 17 theorems. The definitions and types are `AlgebraicGeometry.Scheme.ODer`, `AlgebraicGeometry.Scheme.dApp`, `AlgebraicGeometry.Scheme.modUnitIso`, `AlgebraicGeometry.Scheme.onApp`, `AlgebraicGeometry.Scheme.relativeDx`, `AlgebraicGeometry.Scheme.toRel`, `OAI.NumberTheory.EffectiveVojta.Coeff.shadow`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_1814_1_173`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_1814_1_174`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_1814_1_175`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_1814_1_176`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_1814_1_177`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_0`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_10`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_100`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_101`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_102`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_103`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_104`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_105`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_106`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_107`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_108`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_109`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_11`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_110`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_111`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_112`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_113`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_114`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_115`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_116`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_117`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_118`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_119`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_12`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_120`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_121`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_122`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_123` and 142 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_FinitePresentations`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/FinitePresentations.lean), `NumberTheory_EffectiveVojta_Algorithm_Violation`, [`Transcendence_LogFam_DifferentialSheaf`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/LogFam/DifferentialSheaf.lean), [`Transcendence_ModSh_Comparison`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/ModSh/Comparison.lean), [`Transcendence_RingSh_SchemeModules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/RingSh/SchemeModules.lean), [`Transcendence_Sheets_Stalks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Sheets/Stalks.lean), [`Vojta_Geometry_Comparison_LineBundles`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Comparison/LineBundles.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE214`, `OAIQ844VE215` and `OAIQ844VE216` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE246` and `OAIQ844VE247`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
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
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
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
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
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
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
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
import Mathlib.Data.Fintype.Basic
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
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheaf
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_05.hex_3e.Def_OAIQ844VE214
import Definitions.hex_3b.hex_dc.Def_OAIQ844VE215
import Definitions.hex_56.hex_fa.Def_OAIQ844VE216

section
-- module Solutions.OAIQ844VE.EffectiveVojta_FinitePresentations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpreting finite presentations

Evaluation of a quoted polynomial agrees with evaluation in the interpreted field.
For recipes, the fixed arities force the internal lists of witnesses and outputs
to have standard length. These compatibility results are uniform in the codes.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open ManySortedModel
universe u

variable {C : Type u} (F : Fam C) [∀ c, Field (F c)]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def Coeff.shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (q : Coeff) (β : M.ty F),
        M.evalCoeff (M.quote q) β = q.eval β := by
  exact (by rename_i ec_h0; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (ec46982_880_1_70 C F ec_h0)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff C M F ec_h0 (ec46982_880_1_50 C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (ec46982_880_1_70 C F ec_h0) fun (c : C) (arg : Int) (arg_1 : Nat) (Q : List OAI.NumberTheory.EffectiveVojta.RatCode) (β : @OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) ↦ @OAI.NumberTheory.EffectiveVojta.Coeff.eval_cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c) (ec46982_880_1_7 arg (@Nat.cast Nat instNatCastNat arg_1)) Q β) (ec46982_880_1_184 C F ec_h0)))

namespace Poly

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_1814_1_173.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → Nat → List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) (arg : Nat) (arg_1 : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_1814_1_168.{ec_u} C F c (ec46982_1814_1_170.{ec_u} C F c arg_1 arg) (ec46982_1814_1_169.{ec_u} C F ec_h0 c)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_1814_1_174.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) → Nat → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) (arg : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (i : Nat) ↦ ec46982_1814_1_168.{ec_u} C F c (ec46982_1814_1_170.{ec_u} C F c arg i) (ec46982_1814_1_169.{ec_u} C F ec_h0 c)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_1814_1_175.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) → List.{0} Nat → List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) (arg : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @List.map.{0, 0} Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec46982_1814_1_174.{ec_u} C F ec_h0 c arg)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_1814_1_176.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → List.{0} Nat → List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) → List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) (arg : List.{0} Nat) (arg_1 : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_1814_1_175.{ec_u} C F ec_h0 c arg_1 arg

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_1814_1_177.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → Nat → List.{0} Nat → List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) (arg : Nat) (arg_1 : List.{0} Nat) (arg_2 : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec46982_1814_1_145.{ec_u} C F ec_h0 c)) (ec46982_1814_1_173.{ec_u} C F ec_h0 c arg arg_2) (ec46982_1814_1_171.{ec_u} C F ec_h0 c (ec46982_1814_1_176.{ec_u} C F ec_h0 c arg_1 arg_2))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def vars_shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (l : List ℕ) (xs : List (M.ty F)),
        M.fn (Fam.quote (List ℕ) ⟶ₛ F.list ⟶ₛ F) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 143102769718304341311220775) (instOfNatNat (nat_lit 143102769718304341311220775)))))
          (fun c => varsEval (K := F c)) (M.quote l) (M.list xs) = varsEval l xs := by
  exact (by rename_i ec_h0; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred C (ec46982_1814_1_47 C F ec_h0)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws C M F ec_h0] (l : List Nat) (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@ec46982_1814_1_123 C M (ec46982_1814_1_3 C F) F (@ec46982_1814_1_123 C M (ec46982_1814_1_25 C) (ec46982_1814_1_13 C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn C M (ec46982_1814_1_28 C F) ec46982_1814_1_12 (ec46982_1814_1_18 C F ec_h0)) (ec46982_1814_1_26 C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer C (ec46982_1814_1_47 C F ec_h0) (@of_eq_true (∀ (a : C) (a_1 : Nat) (a_2 : List Nat) (a_3 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)), @Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a) (@List.cons Nat (@Nat.cast Nat instNatCastNat a_1) a_2) a_3) (@HMul.hMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@instHMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a))))))) (@Option.getD (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@GetElem?.getElem? (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (fun (as : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) as)) (@List.instGetElem?NatLtLength (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) a_3 a_1) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a))))))))) (@List.prod (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a)))))) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a)))))) (@List.map Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (fun (i : Nat) ↦ @Option.getD (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@GetElem?.getElem? (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (fun (as : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) as)) (@List.instGetElem?NatLtLength (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) a_3 i) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a))))))))) a_2)))) (@Eq.trans Prop (∀ (a : C) (a_1 : Nat) (a_2 : List Nat) (a_3 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)), @Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a) (@List.cons Nat (@Nat.cast Nat instNatCastNat a_1) a_2) a_3) (@HMul.hMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@instHMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a))))))) (@Option.getD (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@GetElem?.getElem? (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (fun (as : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) as)) (@List.instGetElem?NatLtLength (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) a_3 a_1) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a))))))))) (@List.prod (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Distrib.toMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@instDistribOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a)))))) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a)))))) (@List.map Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (fun (i : Nat) ↦ @Option.getD (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@GetElem?.getElem? (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (fun (as : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) (i : Nat) ↦ @LT.lt Nat instLTNat i (@List.length (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) as)) (@List.instGetElem?NatLtLength (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)) a_3 i) (@OfNat.ofNat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@MulZeroClass.toZero (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@instMulZeroClassOfSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@CommSemiring.toSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Semifield.toCommSemiring (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Field.toSemifield (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a))))))))) a_2)))) (∀ (a : C), True) True (@forall_congr C (fun (a : C) ↦ ∀ (a_1 : Nat) (a_2 : List Nat) (a_3 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a)), @Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a) (@List.cons Nat (@Nat.cast Nat instNatCastNat a_1) a_2) a_3) (@HMul.hMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@instHMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec46982_1814_1_140 C F ec_h0 a)) (ec46982_1814_1_138 C F a (ec46982_1814_1_141 C F a a_3 a_1) (ec46982_1814_1_142 C F ec_h0 a)) (@List.prod (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec46982_1814_1_140 C F ec_h0 a) (@AddMonoidWithOne.toOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@AddGroupWithOne.toAddMonoidWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@DivisionRing.toRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (@Field.toDivisionRing (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (ec_h0 a)))))) (@List.map Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F a) (fun (i : Nat) ↦ ec46982_1814_1_138 C F a (ec46982_1814_1_141 C F a a_3 i) (ec46982_1814_1_142 C F ec_h0 a)) a_2)))) (fun (a : C) ↦ True) fun (c : C) ↦ @Eq.trans Prop (∀ (a : Nat) (a_1 : List Nat) (a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)), @Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c) (@List.cons Nat (@Nat.cast Nat instNatCastNat a) a_1) a_2) (@HMul.hMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instHMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_145 C F ec_h0 c)) (ec46982_1814_1_143 C F c (ec46982_1814_1_146 C F c a_2 a) (ec46982_1814_1_147 C F ec_h0 c)) (ec46982_1814_1_148 C F ec_h0 c (@List.map Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (fun (i : Nat) ↦ ec46982_1814_1_143 C F c (ec46982_1814_1_146 C F c a_2 i) (ec46982_1814_1_147 C F ec_h0 c)) a_1)))) (∀ (a : Nat), True) True (@forall_congr Nat (fun (a : Nat) ↦ ∀ (a_1 : List Nat) (a_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)), @Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c) (@List.cons Nat (@Nat.cast Nat instNatCastNat a) a_1) a_2) (@HMul.hMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instHMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_145 C F ec_h0 c)) (ec46982_1814_1_149 C F c (ec46982_1814_1_150 C F c a_2 a) (ec46982_1814_1_151 C F ec_h0 c)) (ec46982_1814_1_148 C F ec_h0 c (@List.map Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (fun (i : Nat) ↦ ec46982_1814_1_149 C F c (ec46982_1814_1_150 C F c a_2 i) (ec46982_1814_1_151 C F ec_h0 c)) a_1)))) (fun (a : Nat) ↦ True) fun (arg : Nat) ↦ @Eq.trans Prop (∀ (a : List Nat) (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)), @Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c) (@List.cons Nat (@Nat.cast Nat instNatCastNat arg) a) a_1) (@HMul.hMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instHMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_145 C F ec_h0 c)) (ec46982_1814_1_153 C F c (ec46982_1814_1_152 C F c a_1 arg) (ec46982_1814_1_155 C F ec_h0 c)) (ec46982_1814_1_154 C F ec_h0 c (@List.map Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (fun (i : Nat) ↦ ec46982_1814_1_153 C F c (ec46982_1814_1_152 C F c a_1 i) (ec46982_1814_1_155 C F ec_h0 c)) a)))) (∀ (a : List Nat), True) True (@forall_congr (List Nat) (fun (a : List Nat) ↦ ∀ (a_1 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)), @Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c) (@List.cons Nat (@Nat.cast Nat instNatCastNat arg) a) a_1) (@HMul.hMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instHMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_145 C F ec_h0 c)) (ec46982_1814_1_157 C F c (ec46982_1814_1_156 C F c a_1 arg) (ec46982_1814_1_158 C F ec_h0 c)) (ec46982_1814_1_154 C F ec_h0 c (@List.map Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (fun (i : Nat) ↦ ec46982_1814_1_157 C F c (ec46982_1814_1_156 C F c a_1 i) (ec46982_1814_1_158 C F ec_h0 c)) a)))) (fun (a : List Nat) ↦ True) fun (arg_1 : List Nat) ↦ @Eq.trans Prop (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)), @Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c) (ec46982_1814_1_163 arg arg_1) a) (@HMul.hMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instHMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_145 C F ec_h0 c)) (ec46982_1814_1_160 C F c (ec46982_1814_1_159 C F c a arg) (ec46982_1814_1_161 C F ec_h0 c)) (ec46982_1814_1_162 C F ec_h0 c (@List.map Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (fun (i : Nat) ↦ ec46982_1814_1_160 C F c (ec46982_1814_1_159 C F c a i) (ec46982_1814_1_161 C F ec_h0 c)) arg_1)))) (∀ (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)), True) True (@forall_congr (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec_h0 c) (ec46982_1814_1_163 arg arg_1) a) (@HMul.hMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@instHMul (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_145 C F ec_h0 c)) (ec46982_1814_1_164 C F c (ec46982_1814_1_166 C F c a arg) (ec46982_1814_1_165 C F ec_h0 c)) (ec46982_1814_1_162 C F ec_h0 c (@List.map Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (fun (i : Nat) ↦ ec46982_1814_1_164 C F c (ec46982_1814_1_166 C F c a i) (ec46982_1814_1_165 C F ec_h0 c)) arg_1)))) (fun (a : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)) ↦ True) fun (arg_2 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)) ↦ @Eq.trans Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_172 C F ec_h0 c arg arg_1 arg_2) (ec46982_1814_1_177 C F ec_h0 c arg arg_1 arg_2)) (@Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_177 C F ec_h0 c arg arg_1 arg_2) (ec46982_1814_1_177 C F ec_h0 c arg arg_1 arg_2)) True (@congrFun' (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) Prop (@Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_172 C F ec_h0 c arg arg_1 arg_2)) (@Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_177 C F ec_h0 c arg arg_1 arg_2)) (@congrArg (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c → Prop) (ec46982_1814_1_172 C F ec_h0 c arg arg_1 arg_2) (ec46982_1814_1_177 C F ec_h0 c arg arg_1 arg_2) (@Eq (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)) (@congrArg (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)) (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_175 C F ec_h0 c arg_2 (ec46982_1814_1_167 arg arg_1)) (@List.cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_173 C F ec_h0 c arg arg_2) (ec46982_1814_1_176 C F ec_h0 c arg_1 arg_2)) (ec46982_1814_1_171 C F ec_h0 c) (@List.map_cons Nat (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_174 C F ec_h0 c arg_2) arg arg_1))) (ec46982_1814_1_177 C F ec_h0 c arg arg_1 arg_2)) (@eq_self (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c) (ec46982_1814_1_177 C F ec_h0 c arg arg_1 arg_2))) (implies_true (List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F c)))) (implies_true (List Nat))) (implies_true Nat)) (implies_true C)))) (ec46982_1814_1_137 C F ec_h0)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_0.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_1 :
    Nonempty.{1} Nat :=
  @instNonemptyOfInhabited.{1} Nat instInhabitedNat

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_2.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_3 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_4.{ec_u} :
    (C : Type ec_u) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Coeff → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Coeff → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_5 :
    Primcodable.{0} Nat :=
  @Primcodable.ofDenumerable.{0} Nat Denumerable.nat

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_6 :
    Primcodable.{0} Int :=
  @Primcodable.ofDenumerable.{0} Int Denumerable.int

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_7 :
    Nonempty.{1} Int :=
  @instNonemptyOfInhabited.{1} Int Int.instInhabited

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_8.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_9.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_10 :
    Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff → List.{0} Nat :=
  @Prod.fst.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_11.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_2456_1_9.{ec_u} C F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_12 :
    List.{0} Nat → OAI.NumberTheory.EffectiveVojta.Coeff → Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff :=
  @Prod.mk.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_13 :
    Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff → OAI.NumberTheory.EffectiveVojta.Coeff :=
  @Prod.snd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_14.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_2456_1_2.{ec_u} C F F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_15 :
    List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @List.nil.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_16.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec46982_2456_1_8.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec46982_2456_1_8.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_2456_1_8.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_17.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec46982_2456_1_8.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_2456_1_8.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_18 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Int Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_19 :
    Primcodable.{0} (List.{0} Nat) :=
  @Primcodable.list.{0} Nat ec46982_2456_1_5

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_20 :
    Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @List.cons.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_21 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 610393006326847924285333219) (instOfNatNat (nat_lit 610393006326847924285333219)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_22.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_2456_1_0.{ec_u} C F) F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_23 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 143102769718304341311220775) (instOfNatNat (nat_lit 143102769718304341311220775)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_24.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_2456_1_9.{ec_u} C (ec46982_2456_1_0.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_25.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_2456_1_11.{ec_u} C F (ec46982_2456_1_8.{ec_u} C)

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_26 :
    Nonempty.{1} (List.{0} Nat) :=
  @instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} ec46982_2456_1_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_27 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode ec46982_2456_1_18

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_28.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → List.{0} Nat → List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_29.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (x : C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x → List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_30 :
    Primcodable.{0} (Prod.{0, 0} Int Nat) :=
  @Primcodable.prod.{0, 0} Int Nat ec46982_2456_1_6 ec46982_2456_1_5

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_31.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_2456_1_2.{ec_u} C F (ec46982_2456_1_22.{ec_u} C F)

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_32 :
    Nonempty.{1} (Prod.{0, 0} Int Nat) :=
  @instNonemptyProd.{0, 0} Int Nat ec46982_2456_1_7 ec46982_2456_1_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_33.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec46982_2456_1_4.{ec_u} C (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) from inferInstance) ec46982_2456_1_27

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_34 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode ec46982_2456_1_30

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_35.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (List.{0} Nat) (@Primcodable.list.{0} Nat ec46982_2456_1_5) (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} ec46982_2456_1_1) (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C Nat ec46982_2456_1_5 ec46982_2456_1_1 OAI.NumberTheory.EffectiveVojta.instNamedNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{ec_u} C)

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_36 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} ec46982_2456_1_32

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_37.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_2456_1_24.{ec_u} C F (ec46982_2456_1_25.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_38.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} Nat) ec46982_2456_1_26 ec46982_2456_1_3

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_39 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_3 ec46982_2456_1_27

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_40.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_37.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_37.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_37.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec46982_2456_1_37.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_41.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_2456_1_37.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_37.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec46982_2456_1_37.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_42.{ec_u} :
    (C : Type ec_u) → (F A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_37.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec46982_2456_1_37.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_43.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_2456_1_38.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_44 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_2456_1_39

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_45.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} Nat) ec46982_2456_1_26 ec46982_2456_1_3) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (List.{0} Nat) ec46982_2456_1_19 ec46982_2456_1_26 ec46982_2456_1_3

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_46.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec46982_2456_1_9.{ec_u} C (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_8.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_47 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @Primcodable.prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_19 ec46982_2456_1_34

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_48.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_2456_1_43.{ec_u} C (ec46982_2456_1_22.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_49.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec46982_2456_1_4.{ec_u} C ec46982_2456_1_36 ec46982_2456_1_27

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_50.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly (show Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) from inferInstance) ec46982_2456_1_44

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_51 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_26 ec46982_2456_1_36

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_52 :
    Primcodable.{0} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @Primcodable.list.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_2456_1_47

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_53.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → Add.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_54.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_55 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} ec46982_2456_1_51

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_56.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_2456_1_50.{ec_u} C) (ec46982_2456_1_31.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_57.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_36 ec46982_2456_1_27) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_34 ec46982_2456_1_36 ec46982_2456_1_27

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_58.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_59.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_2456_1_51 ec46982_2456_1_39

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_60.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_2456_1_59.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_61.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec46982_2456_1_9.{ec_u} C (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_46.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_62.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode ec46982_2456_1_30) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} ec46982_2456_1_32) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode ec46982_2456_1_18) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C OAI.NumberTheory.EffectiveVojta.RatCode ec46982_2456_1_30 ec46982_2456_1_32 ec46982_2456_1_18 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C Int Nat ec46982_2456_1_6 ec46982_2456_1_5 ec46982_2456_1_7 ec46982_2456_1_1 OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeInt.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{ec_u} C))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_63.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_2456_1_61.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec46982_2456_1_61.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_2456_1_61.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_64.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ec46982_2456_1_55 ec46982_2456_1_44

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_65.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_58.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_66.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_2456_1_51 ec46982_2456_1_39) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_2456_1_47 ec46982_2456_1_51 ec46982_2456_1_39

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_67.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_2456_1_55 ec46982_2456_1_44) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_2456_1_52 ec46982_2456_1_55 ec46982_2456_1_44

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_68.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ec46982_2456_1_55 ec46982_2456_1_44) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ec46982_2456_1_52 ec46982_2456_1_55 ec46982_2456_1_44

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_69.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_2456_1_60.{ec_u} C) (ec46982_2456_1_60.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_70.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec46982_2456_1_9.{ec_u} C (ec46982_2456_1_64.{ec_u} C) (ec46982_2456_1_61.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_71.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_2456_1_70.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec46982_2456_1_70.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_2456_1_70.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_72.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_2456_1_11.{ec_u} C F (ec46982_2456_1_70.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_73.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@Primcodable.prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_19 ec46982_2456_1_34) (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_26 ec46982_2456_1_36) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_3 ec46982_2456_1_27) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_19 ec46982_2456_1_34 ec46982_2456_1_26 ec46982_2456_1_36 ec46982_2456_1_3 ec46982_2456_1_27 (ec46982_2456_1_35.{ec_u} C) (ec46982_2456_1_62.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_74.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_2456_1_72.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec46982_2456_1_72.{ec_u} C F)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_2456_1_72.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_75.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_2456_1_24.{ec_u} C F (ec46982_2456_1_72.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_76.{ec_u} :
    (C : Type ec_u) → (F A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec46982_2456_1_75.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_77.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec46982_2456_1_75.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_78.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec46982_2456_1_75.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_79.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_2456_1_78.{ec_u} C F F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_80.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_2456_1_79.{ec_u} C F F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_81.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_2456_1_0.{ec_u} C F) F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (ec46982_2456_1_0.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_2456_1_78.{ec_u} C F (ec46982_2456_1_0.{ec_u} C F) F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_82.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F (ec46982_2456_1_14.{ec_u} C F)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (ec46982_2456_1_14.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_2456_1_79.{ec_u} C F (ec46982_2456_1_14.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_83.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F (ec46982_2456_1_22.{ec_u} C F)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (ec46982_2456_1_22.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_2456_1_79.{ec_u} C F (ec46982_2456_1_22.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_84.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_2456_1_2.{ec_u} C F (ec46982_2456_1_14.{ec_u} C F)) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (ec46982_2456_1_2.{ec_u} C F (ec46982_2456_1_14.{ec_u} C F)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_2456_1_76.{ec_u} C F (ec46982_2456_1_2.{ec_u} C F (ec46982_2456_1_14.{ec_u} C F))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_85.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_2456_1_38.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (ec46982_2456_1_38.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_2456_1_78.{ec_u} C F (ec46982_2456_1_38.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_86.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (ec46982_2456_1_0.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_2456_1_77.{ec_u} C F (ec46982_2456_1_0.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_2456_1_72.{ec_u} C F) (ec46982_2456_1_0.{ec_u} C F))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_87.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (ec46982_2456_1_50.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (ec46982_2456_1_31.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @ec46982_2456_1_78.{ec_u} C F (ec46982_2456_1_50.{ec_u} C) (ec46982_2456_1_31.{ec_u} C F) (ec46982_2456_1_76.{ec_u} C F (ec46982_2456_1_56.{ec_u} C F) ec46982_2456_1_21 (ec46982_2456_1_29.{ec_u} C F ec_h0))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_88.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_2456_1_77.{ec_u} C F F (@ec46982_2456_1_74.{ec_u} C F F (ec46982_2456_1_0.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_2456_1_70.{ec_u} C) F))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_89.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec46982_2456_1_8.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @ec46982_2456_1_16.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_2456_1_25.{ec_u} C F) (ec46982_2456_1_0.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec46982_2456_1_37.{ec_u} C F) F (@ec46982_2456_1_40.{ec_u} C F (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_40.{ec_u} C F F (ec46982_2456_1_22.{ec_u} C F) (@ec46982_2456_1_40.{ec_u} C F (ec46982_2456_1_50.{ec_u} C) (ec46982_2456_1_31.{ec_u} C F) (ec46982_2456_1_42.{ec_u} C F (ec46982_2456_1_56.{ec_u} C F) ec46982_2456_1_21 (ec46982_2456_1_29.{ec_u} C F ec_h0)) (ec46982_2456_1_42.{ec_u} C F (ec46982_2456_1_60.{ec_u} C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))) fun (x : C) ↦ @List.nil.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_2456_1_59.{ec_u} C) x))) (@ec46982_2456_1_41.{ec_u} C F F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_2456_1_25.{ec_u} C F) F (ec46982_2456_1_0.{ec_u} C F) (@ec46982_2456_1_17.{ec_u} C F)))) (@ec46982_2456_1_41.{ec_u} C F (ec46982_2456_1_0.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_2456_1_25.{ec_u} C F) (ec46982_2456_1_0.{ec_u} C F)))) (ec46982_2456_1_42.{ec_u} C F F (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c))))))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_90.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (ec46982_2456_1_38.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_2456_1_77.{ec_u} C F (ec46982_2456_1_38.{ec_u} C) (@ec46982_2456_1_74.{ec_u} C F (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_0.{ec_u} C F) (@ec46982_2456_1_71.{ec_u} C (ec46982_2456_1_38.{ec_u} C) F (@ec46982_2456_1_63.{ec_u} C (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_64.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_2456_1_46.{ec_u} C) (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (@ec46982_2456_1_17.{ec_u} C (ec46982_2456_1_38.{ec_u} C))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_91.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (ec46982_2456_1_49.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_2456_1_77.{ec_u} C F (ec46982_2456_1_49.{ec_u} C) (@ec46982_2456_1_74.{ec_u} C F (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_0.{ec_u} C F) (@ec46982_2456_1_71.{ec_u} C (ec46982_2456_1_49.{ec_u} C) F (@ec46982_2456_1_63.{ec_u} C (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_64.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_2456_1_46.{ec_u} C) (ec46982_2456_1_49.{ec_u} C)))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_92.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) (ec46982_2456_1_64.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_2456_1_77.{ec_u} C F (ec46982_2456_1_64.{ec_u} C) (@ec46982_2456_1_74.{ec_u} C F (ec46982_2456_1_64.{ec_u} C) (ec46982_2456_1_0.{ec_u} C F) (@ec46982_2456_1_71.{ec_u} C (ec46982_2456_1_64.{ec_u} C) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_2456_1_61.{ec_u} C) (ec46982_2456_1_64.{ec_u} C))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_93.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec46982_2456_1_46.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_2456_1_46.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_2456_1_61.{ec_u} C) (ec46982_2456_1_64.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_2456_1_70.{ec_u} C) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_2456_1_72.{ec_u} C F) (ec46982_2456_1_0.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec46982_2456_1_75.{ec_u} C F) F (ec46982_2456_1_81.{ec_u} C F (ec46982_2456_1_83.{ec_u} C F (ec46982_2456_1_87.{ec_u} C F ec_h0 (@ec46982_2456_1_78.{ec_u} C F (ec46982_2456_1_60.{ec_u} C) (ec46982_2456_1_60.{ec_u} C) (@ec46982_2456_1_78.{ec_u} C F (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_69.{ec_u} C) (ec46982_2456_1_76.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_69.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))) fun (x : C) ↦ @List.cons.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_2456_1_59.{ec_u} C) x)) (@ec46982_2456_1_78.{ec_u} C F (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_58.{ec_u} C) (@ec46982_2456_1_85.{ec_u} C F (ec46982_2456_1_65.{ec_u} C) (ec46982_2456_1_76.{ec_u} C F (ec46982_2456_1_43.{ec_u} C (ec46982_2456_1_65.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 386767332011054140219595653) (instOfNatNat (nat_lit 386767332011054140219595653)))) fun (x : C) ↦ @Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_2456_1_38.{ec_u} C) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_2456_1_49.{ec_u} C) x)) (ec46982_2456_1_90.{ec_u} C F)) (ec46982_2456_1_91.{ec_u} C F))) (ec46982_2456_1_92.{ec_u} C F))) (ec46982_2456_1_88.{ec_u} C F)) (ec46982_2456_1_86.{ec_u} C F)) (ec46982_2456_1_80.{ec_u} C F (ec46982_2456_1_82.{ec_u} C F (ec46982_2456_1_84.{ec_u} C F (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c))))))) a b) (ec46982_2456_1_80.{ec_u} C F (ec46982_2456_1_82.{ec_u} C F (ec46982_2456_1_84.{ec_u} C F (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c))))))) a b) (ec46982_2456_1_80.{ec_u} C F (@ec46982_2456_1_78.{ec_u} C F (ec46982_2456_1_33.{ec_u} C) (ec46982_2456_1_14.{ec_u} C F) (ec46982_2456_1_76.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_2456_1_33.{ec_u} C) (ec46982_2456_1_14.{ec_u} C F)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 15515150595834768732484380) (instOfNatNat (nat_lit 15515150595834768732484380)))) fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x)) (ec46982_2456_1_91.{ec_u} C F)) (ec46982_2456_1_88.{ec_u} C F))) (ec46982_2456_1_81.{ec_u} C F (@ec46982_2456_1_85.{ec_u} C F (ec46982_2456_1_22.{ec_u} C F) (ec46982_2456_1_76.{ec_u} C F (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_90.{ec_u} C F)) (ec46982_2456_1_86.{ec_u} C F)))) (ec46982_2456_1_81.{ec_u} C F (ec46982_2456_1_83.{ec_u} C F (ec46982_2456_1_87.{ec_u} C F ec_h0 (ec46982_2456_1_92.{ec_u} C F)) (ec46982_2456_1_88.{ec_u} C F)) (ec46982_2456_1_86.{ec_u} C F)))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_94.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec46982_2456_1_8.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @ec46982_2456_1_16.{ec_u} C (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_93.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_95.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.std.{ec_u} C c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_96.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → {Q : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C → Prop} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0) M → Q M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C Q :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_97.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_95.{ec_u} C F ec_h0 fun (c : C) (arg : List.{0} Nat) (arg_1 : OAI.NumberTheory.EffectiveVojta.Coeff) (P : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) (β : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (arg_2 : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.eval_cons (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) (ec46982_2456_1_12 arg arg_1) P β arg_2

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_98.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0) M → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @ec46982_2456_1_96.{ec_u} C F ec_h0 fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_99.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M B :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.app.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_100.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_101.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_100.{ec_u} C F ec_h0 (@OAI.NumberTheory.EffectiveVojta.Poly.vars_shadow.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_102.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_103.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_102.{ec_u} C F ec_h0 (@OAI.NumberTheory.EffectiveVojta.Coeff.shadow.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_104.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_105.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_104.{ec_u} C F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote_prod.{ec_u} C (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_19 ec46982_2456_1_34 ec46982_2456_1_26 ec46982_2456_1_36 ec46982_2456_1_3 ec46982_2456_1_27 (ec46982_2456_1_35.{ec_u} C) (ec46982_2456_1_62.{ec_u} C))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_106.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ec46982_2456_1_55 ec46982_2456_1_44) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_68.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_107.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_108.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_107.{ec_u} C F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote_cons.{ec_u} C (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_2456_1_47 ec46982_2456_1_51 ec46982_2456_1_39 (ec46982_2456_1_73.{ec_u} C))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_109.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_110.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M ec46982_2456_1_15) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_2456_1_59.{ec_u} C))) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M ec46982_2456_1_15) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M ec46982_2456_1_15) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_2456_1_59.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_111.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M ec46982_2456_1_15) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_2456_1_59.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M ec46982_2456_1_15) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_2456_1_59.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M ec46982_2456_1_15) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_2456_1_59.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_112.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M ec46982_2456_1_15) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_110.{ec_u} C F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote_nil.{ec_u} C (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_2456_1_47 ec46982_2456_1_51 ec46982_2456_1_39 (ec46982_2456_1_73.{ec_u} C))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_113.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_109.{ec_u} C F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0) fun (c : C) (β : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (arg : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.eval_nil (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) β arg)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_114.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0) M → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_98.{ec_u} C F ec_h0 (ec46982_2456_1_97.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_115.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_36 ec46982_2456_1_27) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_57.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_116.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ec46982_2456_1_55 ec46982_2456_1_44) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_68.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_117.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} Nat) ec46982_2456_1_26 ec46982_2456_1_3) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_45.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_118.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M B :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.app.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_119.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_2456_1_55 ec46982_2456_1_44) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_67.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_120.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat))) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_121.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_2456_1_59.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_122.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_123.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Add.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → HAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_125.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → HMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_126.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_2456_1_59.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_2456_1_59.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_127.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_128.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) Prop

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_129.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_130.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C) → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) Prop

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_131.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_49.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_132.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} Nat → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_129.{ec_u} C F ec_h0 M inst inst_1)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_133.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_129.{ec_u} C F ec_h0 M inst inst_1)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_134.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_129.{ec_u} C F ec_h0 M inst inst_1)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_135.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → HMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_136.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → HAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_137.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_2456_1_134.{ec_u} C F ec_h0 M inst inst_1 ec46982_2456_1_15 β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_138.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_129.{ec_u} C F ec_h0 M inst inst_1)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_139.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_136.{ec_u} C F M (ec46982_2456_1_123.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy.{ec_u} C M F (ec46982_2456_1_53.{ec_u} C F ec_h0)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_140.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_135.{ec_u} C F M (ec46982_2456_1_125.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy.{ec_u} C M F (ec46982_2456_1_54.{ec_u} C F ec_h0)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_141.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Distrib.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_138.{ec_u} C F ec_h0 M inst inst_1)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_142.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_141.{ec_u} C F ec_h0 M inst inst_1)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_143.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_138.{ec_u} C F ec_h0 M inst inst_1))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_144.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_2456_1_135.{ec_u} C F M (ec46982_2456_1_125.{ec_u} C F M (ec46982_2456_1_142.{ec_u} C F ec_h0 M inst inst_1))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_145.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_2456_1_136.{ec_u} C F M (ec46982_2456_1_123.{ec_u} C F M (@Distrib.toAdd.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_141.{ec_u} C F ec_h0 M inst inst_1)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_146.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @List.prod.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_142.{ec_u} C F ec_h0 M inst inst_1) (@AddMonoidWithOne.toOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_129.{ec_u} C F ec_h0 M inst inst_1))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_147.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} Nat → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ @List.map.{0, 0} Nat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) fun (i : Nat) ↦ @Option.getD.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@GetElem?.getElem?.{0, 0, 0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) Nat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (fun (as : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (i : Nat) ↦ @LT.lt.{0} Nat instLTNat i (@List.length.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) as)) (@List.instGetElem?NatLtLength.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) xs i) (ec46982_2456_1_143.{ec_u} C F ec_h0 M inst inst_1)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_148.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} Nat) ec46982_2456_1_26 ec46982_2456_1_3) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_117.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_149.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M B :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_2456_1_118.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_150.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_36 ec46982_2456_1_27) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_115.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_151.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_2456_1_59.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_2456_1_59.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_126.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_152.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ec46982_2456_1_55 ec46982_2456_1_44) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_116.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_153.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_2456_1_55 ec46982_2456_1_44) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_119.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_154.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_49.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_131.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_157.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ec46982_2456_1_55 ec46982_2456_1_44) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ↦ ec46982_2456_1_152.{ec_u} C M p

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_158.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat))) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_120.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_159.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_140.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_160.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_2456_1_127.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_161.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_139.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_162.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_122.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_163.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_2456_1_145.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_164.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} Nat → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_2456_1_132.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_165.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_2456_1_146.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_166.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_2456_1_133.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_167.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_2456_1_144.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_168.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_2456_1_134.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_169.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} Nat → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_2456_1_147.{ec_u} C F ec_h0 M inst inst_1 xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_170.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ↦ ec46982_2456_1_168.{ec_u} C F ec_h0 M inst inst_1 p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_171.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ↦ ec46982_2456_1_162.{ec_u} C F ec_h0 M (ec46982_2456_1_153.{ec_u} C M p) β (ec46982_2456_1_160.{ec_u} C F M xs)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_172 :
    List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  fun (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_20 x p

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_173.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M B :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_2456_1_149.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_174.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_2456_1_59.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_2456_1_59.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_151.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_175 :
    List.{0} Nat → OAI.NumberTheory.EffectiveVojta.Coeff → Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff :=
  fun (l : List.{0} Nat) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_12 l q

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_178.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} Nat) ec46982_2456_1_26 ec46982_2456_1_3) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (l : List.{0} Nat) ↦ ec46982_2456_1_148.{ec_u} C M l

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_179.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff ec46982_2456_1_36 ec46982_2456_1_27) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_150.{ec_u} C M q

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_180.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ec46982_2456_1_55 ec46982_2456_1_44) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ↦ ec46982_2456_1_157.{ec_u} C M p

end Poly

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.NumberTheory_EffectiveVojta_Algorithm_Violation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Auxiliary proofs of OAI.NumberTheory.EffectiveVojta.Algorithm.Violation's original definitions, named here because the de-meta'd
definitions no longer make them (oai-demeta auxfix.py). -/

section

theorem _root_.ecaux87365_2 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) ecaux87365_0)

end
end

section
-- module Solutions.OAIQ844VE.Transcendence_ModSh_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp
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

namespace RingSh

namespace Realization

variable {R : RingSh S} {R' : Sheaf J RingCat}
variable (e : Realization R R')

open scoped ToposInterop

variable {R : RingSh.{u, v} S} {R' : Sheaf J RingCat.{max u v}}
variable (e : Realization R R')

def unitIso : e.modFunctor.obj R.self ≅ SheafOfModules.unit R' :=
  (isoMk (fun U => (e.app U).toAddEquiv)
    (fun _ _ i x => e.naturality i x) (fun U r x => map_mul (e.app U) r x)).symm

end Realization

/-! ## Ring sheaves -/

open Limits

open scoped Realization

end RingSh

/-! ## Isomorphisms -/

open scoped RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Sheets_Stalks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Limits TopologicalSpace Opposite
open scoped ToposInterop RingSh.Realization

variable {X : TopCat.{0}}

namespace Sheets

variable {C : Type*} [Category.{0} C] {CC : C → Type} {FC : C → C → Type*}
  [∀ M N, FunLike (FC M N) (CC M) (CC N)] [ConcreteCategory C FC]

namespace TopRealization

variable {A : X → Type*} {a : TopSheets A} {F : X.Presheaf C}
variable (e : TopRealization a F)

variable [HasColimits.{0} C]

variable [PreservesFilteredColimits (forget C)]

lemma stalk_map {B : X → Type*} {b : TopSheets B} {G : X.Presheaf C}
    (d : TopRealization b G) (f : F ⟶ G) (x : X) (g : A x → B x)
    (h : ∀ U hx s, d.app U (f.app (op U) s) x hx = g (e.app U s x hx))
    (s : ToType (F.stalk x)) :
    d.stalk x ((TopCat.Presheaf.stalkFunctor C x).map f s) = g (e.stalk x s) := by
  obtain ⟨U, hx, s, rfl⟩ := F.exists_germ_eq s
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, stalk_germ, stalk_germ, h]

end TopRealization

end Sheets

namespace AbSh

variable (A : AbSh.{0, 0} (TopSite X))

variable {A} {B : AbSh.{0, 0} (TopSite X)}

lemma topStalk_map (f : A.Hom B) (x : X) (s : A.topPresheaf.stalk x) :
    B.topStalk x ((TopCat.Presheaf.stalkFunctor _ x).map
      (f.onPresheaf) s) = f.app x (A.topStalk x s) :=
  A.topRealization.stalk_map B.topRealization (f.onPresheaf)
    x (f.app x) (fun _ _ _ => rfl) s

end AbSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_RingSh_SchemeModules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

variable {X Y Z : Scheme.{0}}


namespace AlgebraicGeometry.Scheme

local instance instIsRightAdjointSheafOfModulesOpensCarrierCarrierCommRingCatRingCatSheafPushforwardToRingCatSheafHom_solutions_r20e4f7_1 (f : X ⟶ Y) : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
variable (X)

def modUnitIso :
    X.modFunctor.obj X.𝒪.self ≅ .unit X.ringCatSheaf :=
  X.ringRealization.unitIso

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

local instance instIsRightAdjointSheafOfModulesOpensCarrierCarrierCommRingCatRingCatSheafPushforwardToRingCatSheafHom_solutions_r20e4f7_2 (f : X ⟶ Y) : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
variable (X) (M : ModSh.{0, 0, 0} X.𝒪)

lemma modStalk_germ (U : X.Opens) (x : X) (hx : x ∈ U) s :
    X.modStalk M x ((X.modFunctor.obj M).presheaf.germ U x hx s) =
      X.modSec M U s x ⟨hx⟩ :=
  X.ringRealization.topModStalk_germ M U x hx s

variable {M} {N : ModSh.{0, 0, 0} X.𝒪}

lemma modStalk_map (f : M.Hom N) (x : X) s :
    X.modStalk N x ((TopCat.Presheaf.stalkFunctor _ x).map
      (X.modFunctor.map f).mapPresheaf s) = f x (X.modStalk M x s) :=
  AbSh.topStalk_map f.toAbSh x s

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_LogFam_DifferentialSheaf
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Identification of our Kähler differential sheaf

After the established equivalence `Scheme.modEquivalence`, a Mathlib
presheaf derivation universal for maps to sheaves. (Not asserting
universality for presheaves.) Thus actual relative Kähler differentials.
-/

section
noncomputable section

namespace AlgebraicGeometry.Scheme

open OAI.NumberTheory.Transcendence CategoryTheory
open scoped RingSh.Realization

variable {X S : Scheme.{0}} (f : X ⟶ S)

variable {f} {M N : ModSh.{0,0,0} X.𝒪} {P : PrelogSh X.𝒪} {Q : PrelogSh S.𝒪}
  {φ : Q.Map P f.map𝒪}

abbrev ODer (φ : Q.Map P f.map𝒪) (N : ModSh X.𝒪) :=
  (DiffSh.rel φ).OrdinaryDerivation N

abbrev dApp (δ : ODer φ N) (U : X.Opens) (a : Γ(X,U)) : N.Sec U :=
  δ.dx.comp (X.secEquiv U a)

def toRel (δ : ODer φ N) : RelDerivation f (X.modFunctor.obj N) where
  d {U} := AddMonoidHom.mk' (dApp δ U.unop) (by
    intro a b
    unfold dApp
    refine (congrArg δ.dx.comp (map_add (X.secEquiv U.unop) a b)).trans ?_
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).add _ _))
  d_mul {U} a b := by
    change dApp δ U.unop (a*b) =
      (X.secEquiv U.unop a) • (dApp δ U.unop b) + (X.secEquiv U.unop b) • (dApp δ U.unop a)
    unfold dApp
    refine (congrArg δ.dx.comp (map_mul (X.secEquiv U.unop) a b)).trans ?_
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).mul _ _)
  d_map i x := congrArg δ.dx.comp (X.secEquiv_res i.unop x)
  d_app {V} a := by
    change δ.dx.comp (X.secEquiv (f ⁻¹ᵁ V.unop) (f.app V.unop a)) = 0
    rw [f.secEquiv_app]
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).const ⟨_,rfl⟩)

open Opposite

def onApp (d : RelDerivation f (X.modFunctor.obj N)) (U : X.Opens) :
    Γ(X,U) →+ N.Sec U :=
  d.d (X := op U)

lemma onApp_map (d : RelDerivation f (X.modFunctor.obj N)) {U V : X.Opens}
    (i : V ⟶ U) (a) :
    onApp d V (X.presheaf.map i.op a) = Sheets.Hom.res (onApp d U a) i :=
  d.d_map i.op a

lemma toRel_bijective (φ : Q.Map P f.map𝒪) :
    Function.Bijective (fun δ : ODer φ N => toRel δ) := by
  constructor
  · intro δ ε e
    ext p a
    obtain ⟨U,x,s,rfl⟩ := X.𝒪.sheets.exists_sec a
    obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
    exact congrArg (fun d => (onApp d U a).app p x) e
  · intro d
    let g : X.𝒪.sheets.Hom N.sheets :=
      Sheets.ofCharts (fun U s => onApp d U ((X.secEquiv U).symm s)) (by
        intro U V i s
        exact (congrArg (onApp d V) ((X.secEquiv V).symm_apply_eq.mpr (by
          rw [X.secEquiv_res, RingEquiv.apply_symm_apply]))).trans (onApp_map d i _))
    have h (U : X.Opens) (a) :
        g.comp (X.secEquiv U a) = onApp d U a :=
      (Sheets.ofCharts_comp _ _ _).trans (congrArg (onApp d U) ((X.secEquiv U).symm_apply_apply a))
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro p
      constructor
      · intro x y
        obtain ⟨U,v,s,t,rfl,rfl⟩ := Sheets.exists_sec₂ X.𝒪.sheets X.𝒪.sheets x y
        obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
        obtain ⟨b,rfl⟩ := (X.secEquiv U).surjective t
        have e := h U (a + b)
        rw [map_add, map_add, ← h, ← h] at e
        exact congrArg (fun s => s.app p v) e
      · intro x y
        obtain ⟨U,v,s,t,rfl,rfl⟩ := Sheets.exists_sec₂ X.𝒪.sheets X.𝒪.sheets x y
        obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
        obtain ⟨b,rfl⟩ := (X.secEquiv U).surjective t
        have e : g.comp (X.secEquiv U (a*b)) = (X.secEquiv U a) • onApp d U b +
            (X.secEquiv U b) • onApp d U a :=
          (h U (a*b)).trans (d.d_mul (X := op U) a b)
        rw [map_mul, ← h, ← h] at e
        exact congrArg (fun s => s.app p v) e
      · rintro _ ⟨x,rfl⟩
        obtain ⟨V,v,s,rfl⟩ := S.𝒪.sheets.exists_sec x
        obtain ⟨a,rfl⟩ := (S.secEquiv V).surjective s
        have e : g.comp (X.secEquiv (f ⁻¹ᵁ V) (f.app V a)) = 0 :=
          (h _ _).trans (d.d_app (X := op V) a)
        rw [f.secEquiv_app] at e
        exact congrArg (fun s => s.app p v) e
      · exact False.elim
    · ext U a; exact h _ _

@[no_expose] def relativeDx (φ : Q.Map P f.map𝒪) :
    RelDerivation f (X.modFunctor.obj (DiffSh.rel φ).omega) :=
  toRel (DiffSh.rel φ).derivation.ordinary

theorem relativeDx_universal (h : φ.IsStrict) : (relativeDx φ).Universal := by
  refine (relativeDx φ).universal_of_realized (fun N => ?_)
  have hb : Function.Bijective
      (fun u : (DiffSh.rel φ).omega.Hom N => (relativeDx φ).post (X.modFunctor.map u)) :=
    (toRel_bijective φ).comp (DiffSh.ordinary_universal h _)
  exact (Function.Bijective.of_comp_iff _
    ⟨X.modFunctor.map_injective, X.modFunctor.map_surjective⟩).mp hb

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Comparison_LineBundles
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

abbrev sheaf (L : X.Line) : X.Modules := X.modFunctor.obj L.toMod

end Bridge

open Bridge

end OAI.NumberTheory.Vojta.Geometry
end
end
end


