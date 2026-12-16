-- Prove2me | Definitions.hex_02.hex_ee.Def_OAIQ844VE103
-- name    : OAIQ844VE103
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:25:19.663503+00:00
-- url     : https://prove2.me/theorems/02eefbb4-142a-50ee-a794-89fe87e5e155
-- title:
--   Definitions bundle OAIQ844VE103 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 392 declarations of OpenAI's Lean: 366 definitions, 1 inductive type or structure and 25 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_0`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_1`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_10`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_101`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_102`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_103`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_104`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_105`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_106`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_107`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_108`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_109`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_11`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_110`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_111`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_112`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_113`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_114`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_115`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_116`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_117`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_118`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_119`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_12`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_120`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_121`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_122`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_123`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_124`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_125`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_126`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_127`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_128`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_129`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_13`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_130`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_131`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_132`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec12662_1503_1_133` and 327 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_ManySortedModel_AlgebraicClosure`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/AlgebraicClosure.lean), [`EffectiveVojta_Transfer_JetTransfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/JetTransfer.lean), [`EffectiveVojta_Transfer_TransferOfAuxiliaries`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/TransferOfAuxiliaries.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE073` and `OAIQ844VE075` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE124`, `OAIQ844VE125` and `OAIQ844VE140`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c0.hex_b2.Def_OAIQ844VE073
import Definitions.hex_49.hex_fa.Def_OAIQ844VE075

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_AlgebraicClosure
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebraic closedness of the interpreted field

A polynomial of positive degree has an internal representative with the same
evaluation. Transfer then gives a root.
-/

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open Polynomial
universe u

theorem ec72554_752_1_250.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F} (inst : Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)) {x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Polynomial.eval.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst x (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Semiring.toNonAssocSemiring.{0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Polynomial.semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) ↦ @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@RingHom.instFunLike.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Semiring.toNonAssocSemiring.{0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Polynomial.semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst))) (@Polynomial.C.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) a)) a :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @Polynomial.eval_C.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

theorem ec72554_752_1_255.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {p q : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → Prop}, (∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), @Eq.{1} Prop (p a) (q a)) → @Eq.{1} Prop (∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), p a) (∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), q a) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @forall_congr.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

theorem ec72554_752_1_256.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a b c : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) a b → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) b c → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) a c :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @Eq.trans.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

theorem ec72554_752_1_260.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {β : Type} {f g : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → β}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → β) f g → ∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), @Eq.{1} β (f a) (g a) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @congrFun'.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

theorem ec72554_752_1_261.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_251.{ec_u} D F M Prop

theorem ec72554_752_1_264.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop} {motive : @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)) p → Prop} (t : @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)) p), (∀ (w : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)) (h : p w), motive (@Exists.intro.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)) p w h)) → motive t :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @Exists.casesOn.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0))

theorem ec72554_752_1_265.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (f a₁) (f a₂) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_251.{ec_u} D F M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

theorem ec72554_752_1_266.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {f g : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) f g → ∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (f a) (g a) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_260.{ec_u} D F M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

theorem ec72554_752_1_267.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop} (f : (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop) → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop) Prop

theorem ec72554_752_1_271.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (f a₁) (f a₂) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_251.{ec_u} D F M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)

theorem ec72554_752_1_272.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {f g : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop}, (∀ (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)), @Eq.{1} Prop (f x) (g x)) → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop) f g :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @_root_.funext.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)) ↦ Prop

theorem ec72554_752_1_279.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) {p q : @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))} {x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Polynomial.eval.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1)) x (@HMul.hMul.{0, 0, 0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))) (@instHMul.{0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))) (@Polynomial.instMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1)))) p q)) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))))) (@Polynomial.eval.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1)) x p) (@Polynomial.eval.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1)) x q)) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @Polynomial.eval_mul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1)

theorem ec72554_752_1_290.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_261.{ec_u} D F M

theorem ec72554_752_1_291.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (f a₁) (f a₂) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_265.{ec_u} D F M

theorem ec72554_752_1_292.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {f g : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) f g → ∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (f a) (g a) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_266.{ec_u} D F M

theorem ec72554_752_1_293.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (f a₁) (f a₂) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_271.{ec_u} D F M

theorem ec72554_752_1_294.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {p q : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F → Prop}, (∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), @Eq.{1} Prop (p a) (q a)) → @Eq.{1} Prop (∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), p a) (∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F), q a) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_255.{ec_u} D F M

theorem ec72554_752_1_295.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a b c : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) a b → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) b c → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) a c :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_256.{ec_u} D F M

theorem ec72554_752_1_296.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F} (inst : Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F)) {x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Polynomial.eval.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst x (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Semiring.toNonAssocSemiring.{0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Polynomial.semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) ↦ @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@RingHom.instFunLike.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Semiring.toNonAssocSemiring.{0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) (@Polynomial.semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst))) (@Polynomial.C.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) inst) a)) a :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_250.{ec_u} D F M

theorem ec72554_752_1_297.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop} {motive : @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)) p → Prop} (t : @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)) p), (∀ (w : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)) (h : p w), motive (@Exists.intro.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)) p w h)) → motive t :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_264.{ec_u} D F ec_h0 M

theorem ec72554_752_1_299.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop} (f : (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop) → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_267.{ec_u} D F ec_h0 M

theorem ec72554_752_1_301.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) {f g : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop}, (∀ (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0)), @Eq.{1} Prop (f x) (g x)) → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M (ec72554_752_1_247.{ec_u} D F ec_h0) → Prop) f g :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) ↦ @ec72554_752_1_272.{ec_u} D F ec_h0 M

theorem ec72554_752_1_305.{ec_u} :
    ∀ (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) {p q : @Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))} {x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Polynomial.eval.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1)) x (@HMul.hMul.{0, 0, 0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))) (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))) (@instHMul.{0} (@Polynomial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))) (@Polynomial.instMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1)))) p q)) (@HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1))))) (@Polynomial.eval.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1)) x p) (@Polynomial.eval.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} D M F) (ec72554_752_1_275.{ec_u} D F ec_h0 M inst inst_1)) x q)) :=
  fun (D : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} D) (ec_h0 : (d : D) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} D F d)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} D) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} D M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} D M F ec_h0) ↦ @ec72554_752_1_279.{ec_u} D F ec_h0 M inst inst_1

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JetTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring the jet estimate

Here we simply transfer the estimate itself to a model. The body is formally
first order; the main work (to come) is in showing this raw transfer gives the right
results about *external* notions of finite tuples, smallness, independence etc.
We also transfer some elementary rules for jets and for `Pair`.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u}

open ManySortedModel

variable {M : ManySortedModel C}

variable (M)

/-- A finite list of rules we'll use for jets and avoidance. -/
class Rules : Prop where
  pair_zero {d : M.N} {x y L a b} :
    Pair d x y L 0 a b → a = b ∧ M.height a ≤ L
  pair_succ {d : M.N} {x y L n a b} :
    Pair d x y L (n + 1) a b →
      Pair d x y L n a b ∨
      (∃ u v s t, Pair d x y L n u v ∧ Pair d x y L n s t ∧ a = u + s ∧ b = v + t) ∨
      (∃ u v i, Pair d x y L n u v ∧ i < d ∧ a = u * x i ∧ b = v * y i)
  mono {d : M.N} {x ξ D D' L L' v t} :
    Jet d x ξ D L v t → D ≤ D' → L ≤ L' → Jet d x ξ D' L' v t
  const {d : M.N} {x ξ v} {t : Vec M} :
    Whole v → (∀ j < d, t j = 0) → Jet d x ξ 0 (M.height v) v t
  coord {d : M.N} {x : Vec M} {ξ : Mat M} {t : Vec M} {i} :
    i < d → (∀ j < d, t j = ξ j i) → Jet d x ξ 1 0 (x i) t
  neg {d : M.N} {x ξ D L v t₁} {t : Vec M} :
    Jet d x ξ D L v t₁ → (∀ j < d, t j = -t₁ j) → Jet d x ξ D L (-v) t
  add {d : M.N} {x ξ D D' L L' v w t₁ t₂} {t : Vec M} :
    Jet d x ξ D L v t₁ → Jet d x ξ D' L' w t₂ →
    (∀ j < d, t j = t₁ j + t₂ j) →
      Jet d x ξ (max D D') (1 + max L L') (v + w) t
  mul {d : M.N} {x ξ D D' L L' v w t₁ t₂} {t : Vec M} :
    Jet d x ξ D L v t₁ → Jet d x ξ D' L' w t₂ →
    (∀ j < d, t j = v * t₂ j + w * t₁ j) →
      Jet d x ξ (D + D') (L + L') (v * w) t

@[reducible, expose] noncomputable def ec85159_4372_1_357.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_332.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_344.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_358.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_332.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_344.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_359.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_172.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_98.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_360.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_345.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_361.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_79.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_85.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85159_4372_1_72.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_54.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_362.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_352.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_363.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_352.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_352.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_364.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_78.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_83.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_4372_1_72.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_54.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_365.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_352.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_366.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_141.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_155.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_99.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_367.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_365.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_368.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_363.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_369.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_363.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_370.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_365.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_371.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_363.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_372.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_25.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (ec85159_4372_1_25.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_348.{ec_u} C (ec85159_4372_1_25.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_373.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_18.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (ec85159_4372_1_18.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_345.{ec_u} C (ec85159_4372_1_18.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_374.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_28.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (ec85159_4372_1_28.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_348.{ec_u} C (ec85159_4372_1_28.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_375.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_367.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_376.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_370.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_377.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85159_4372_1_38.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (ec85159_4372_1_38.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_342.{ec_u} C (ec85159_4372_1_38.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_378.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85159_4372_1_4.{ec_u} C (ec85159_4372_1_18.{ec_u} C)) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (ec85159_4372_1_4.{ec_u} C (ec85159_4372_1_18.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_342.{ec_u} C (ec85159_4372_1_4.{ec_u} C (ec85159_4372_1_18.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_379.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_37.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (ec85159_4372_1_37.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_345.{ec_u} C (ec85159_4372_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_380.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_28.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (ec85159_4372_1_28.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_367.{ec_u} C (ec85159_4372_1_28.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_381.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_201.{ec_u} C (ec85159_4372_1_169.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_382.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85159_4372_1_38.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (ec85159_4372_1_38.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_362.{ec_u} C (ec85159_4372_1_38.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_383.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_175.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_212.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_384.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_177.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_208.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_143.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_385.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_119.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_84.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_65.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_386.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_78.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_83.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_4372_1_74.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_123.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_387.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_247.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_388.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_79.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_85.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85159_4372_1_70.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_187.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_389.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_78.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_83.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_4372_1_70.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_187.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_390.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_76.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_84.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_70.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_187.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_391.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_172.{ec_u} C (@ec85159_4372_1_109.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_81.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_392.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_269.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_393.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_270.{ec_u} C (@ec85159_4372_1_217.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_394.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_141.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_180.{ec_u} C (ec85159_4372_1_148.{ec_u} C (@ec85159_4372_1_81.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_395.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_302.{ec_u} C (@ec85159_4372_1_259.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_396.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_201.{ec_u} C (ec85159_4372_1_366.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_397.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_175.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_212.{ec_u} C (ec85159_4372_1_179.{ec_u} C (@ec85159_4372_1_122.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_398.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_126.{ec_u} C (ec85159_4372_1_103.{ec_u} C (@ec85159_4372_1_74.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_123.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_399.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_326.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_274.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_400.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_305.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_334.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_276.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_401.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_159.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_4372_1_109.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_94.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_73.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_402.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_141.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_155.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_114.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_94.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_73.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_403.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_125.{ec_u} C (ec85159_4372_1_388.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_404.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_351.{ec_u} C (ec85159_4372_1_327.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_405.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_247.{ec_u} C (ec85159_4372_1_207.{ec_u} C (ec85159_4372_1_169.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_406.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_371.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_407.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_194.{ec_u} C (ec85159_4372_1_394.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_408.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_253.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_230.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_199.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_409.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_141.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_182.{ec_u} C (ec85159_4372_1_147.{ec_u} C (ec85159_4372_1_101.{ec_u} C (ec85159_4372_1_192.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_410.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_175.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_212.{ec_u} C (ec85159_4372_1_179.{ec_u} C (ec85159_4372_1_146.{ec_u} C (ec85159_4372_1_91.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_411.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (ec85159_4372_1_31.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_271.{ec_u} C (ec85159_4372_1_31.{ec_u} C) (ec85159_4372_1_256.{ec_u} C (ec85159_4372_1_39.{ec_u} C) ec85159_4372_1_16 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b)

@[reducible, expose] noncomputable def ec85159_4372_1_412.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_141.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_182.{ec_u} C (ec85159_4372_1_147.{ec_u} C (ec85159_4372_1_101.{ec_u} C (ec85159_4372_1_288.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_413.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_299.{ec_u} C (ec85159_4372_1_283.{ec_u} C (ec85159_4372_1_229.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_414.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_214.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_184.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_152.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_122.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_4372_1_415.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_247.{ec_u} C (ec85159_4372_1_207.{ec_u} C (ec85159_4372_1_366.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_416.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_141.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_180.{ec_u} C (ec85159_4372_1_148.{ec_u} C (@ec85159_4372_1_92.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_338.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_417.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_175.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_212.{ec_u} C (ec85159_4372_1_179.{ec_u} C (ec85159_4372_1_146.{ec_u} C (ec85159_4372_1_260.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_418.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (ec85159_4372_1_28.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_301.{ec_u} C (ec85159_4372_1_28.{ec_u} C) (ec85159_4372_1_291.{ec_u} C (ec85159_4372_1_38.{ec_u} C) ec85159_4372_1_17 (ec85159_4372_1_162.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_419.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_326.{ec_u} C (ec85159_4372_1_312.{ec_u} C (@ec85159_4372_1_259.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_420.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (ec85159_4372_1_18.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_373.{ec_u} C (ec85159_4372_1_378.{ec_u} C (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000778001419) (instOfNatNat (nat_lit 1000118000778001419)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @Max.max.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instMax a b)

@[reducible, expose] noncomputable def ec85159_4372_1_421.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_305.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_334.{ec_u} C (ec85159_4372_1_310.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_239.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_422.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (ec85159_4372_1_28.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_329.{ec_u} C (ec85159_4372_1_28.{ec_u} C) (ec85159_4372_1_320.{ec_u} C (ec85159_4372_1_38.{ec_u} C) ec85159_4372_1_15 (ec85159_4372_1_161.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_423.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_265.{ec_u} C (ec85159_4372_1_246.{ec_u} C (ec85159_4372_1_383.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_424.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_175.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_191.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_153.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_4372_1_131.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_364.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_425.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (ec85159_4372_1_18.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_373.{ec_u} C (ec85159_4372_1_378.{ec_u} C ec85159_4372_1_15 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instAdd) a b)

@[reducible, expose] noncomputable def ec85159_4372_1_426.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_245.{ec_u} C (ec85159_4372_1_211.{ec_u} C (ec85159_4372_1_394.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_427.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (ec85159_4372_1_28.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_380.{ec_u} C (ec85159_4372_1_382.{ec_u} C ec85159_4372_1_15 (ec85159_4372_1_161.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_428.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (ec85159_4372_1_28.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_380.{ec_u} C (ec85159_4372_1_382.{ec_u} C ec85159_4372_1_17 (ec85159_4372_1_162.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_429.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_175.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_191.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_153.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_4372_1_128.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_386.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_430.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_299.{ec_u} C (ec85159_4372_1_283.{ec_u} C (ec85159_4372_1_387.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_431.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_177.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_184.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_152.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_124.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_389.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_432.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_175.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_191.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_153.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_4372_1_124.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_389.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_433.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_265.{ec_u} C (ec85159_4372_1_246.{ec_u} C (ec85159_4372_1_397.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_434.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_216.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_183.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_402.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_435.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_326.{ec_u} C (ec85159_4372_1_312.{ec_u} C (ec85159_4372_1_281.{ec_u} C (ec85159_4372_1_229.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_436.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_305.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_333.{ec_u} C (ec85159_4372_1_308.{ec_u} C (ec85159_4372_1_287.{ec_u} C (@ec85159_4372_1_217.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_4372_1_437.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_241.{ec_u} C (ec85159_4372_1_210.{ec_u} C (ec85159_4372_1_409.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_438.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_265.{ec_u} C (ec85159_4372_1_246.{ec_u} C (ec85159_4372_1_410.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_439.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_241.{ec_u} C (ec85159_4372_1_210.{ec_u} C (ec85159_4372_1_412.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_440.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_245.{ec_u} C (ec85159_4372_1_211.{ec_u} C (ec85159_4372_1_416.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_441.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_326.{ec_u} C (ec85159_4372_1_312.{ec_u} C (ec85159_4372_1_281.{ec_u} C (ec85159_4372_1_387.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_442.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_305.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_333.{ec_u} C (ec85159_4372_1_308.{ec_u} C (ec85159_4372_1_287.{ec_u} C (@ec85159_4372_1_230.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_199.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_4372_1_443.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_265.{ec_u} C (ec85159_4372_1_246.{ec_u} C (ec85159_4372_1_417.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_444.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_350.{ec_u} C (ec85159_4372_1_436.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_445.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_350.{ec_u} C (ec85159_4372_1_442.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_446.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_300.{ec_u} C (ec85159_4372_1_284.{ec_u} C (ec85159_4372_1_437.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_447.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_300.{ec_u} C (ec85159_4372_1_284.{ec_u} C (ec85159_4372_1_439.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_448.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_302.{ec_u} C (ec85159_4372_1_278.{ec_u} C (ec85159_4372_1_440.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_449.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_347.{ec_u} C (ec85159_4372_1_336.{ec_u} C (ec85159_4372_1_315.{ec_u} C (ec85159_4372_1_280.{ec_u} C (ec85159_4372_1_242.{ec_u} C (ec85159_4372_1_383.{ec_u} C)))))

@[reducible, expose] noncomputable def ec85159_4372_1_450.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_347.{ec_u} C (ec85159_4372_1_336.{ec_u} C (ec85159_4372_1_315.{ec_u} C (ec85159_4372_1_280.{ec_u} C (ec85159_4372_1_242.{ec_u} C (ec85159_4372_1_397.{ec_u} C)))))

@[reducible, expose] noncomputable def ec85159_4372_1_451.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_305.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_319.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_290.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_254.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_233.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_432.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_4372_1_452.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_347.{ec_u} C (ec85159_4372_1_336.{ec_u} C (ec85159_4372_1_315.{ec_u} C (ec85159_4372_1_280.{ec_u} C (ec85159_4372_1_242.{ec_u} C (ec85159_4372_1_410.{ec_u} C)))))

@[reducible, expose] noncomputable def ec85159_4372_1_453.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_347.{ec_u} C (ec85159_4372_1_336.{ec_u} C (ec85159_4372_1_315.{ec_u} C (ec85159_4372_1_280.{ec_u} C (ec85159_4372_1_242.{ec_u} C (ec85159_4372_1_417.{ec_u} C)))))

@[reducible, expose] noncomputable def ec85159_4372_1_454.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_376.{ec_u} C (ec85159_4372_1_369.{ec_u} C (ec85159_4372_1_357.{ec_u} C (ec85159_4372_1_400.{ec_u} C))) (ec85159_4372_1_406.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_455.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_352.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_376.{ec_u} C (ec85159_4372_1_369.{ec_u} C (ec85159_4372_1_357.{ec_u} C (ec85159_4372_1_327.{ec_u} C))) (ec85159_4372_1_406.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_456.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_376.{ec_u} C (ec85159_4372_1_369.{ec_u} C (ec85159_4372_1_357.{ec_u} C (ec85159_4372_1_421.{ec_u} C))) (ec85159_4372_1_406.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_457.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_352.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_352.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_352.{ec_u} C) (@ec85159_4372_1_370.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_4372_1_370.{ec_u} C (ec85159_4372_1_29.{ec_u} C) (ec85159_4372_1_362.{ec_u} C (ec85159_4372_1_40.{ec_u} C) ec85159_4372_1_30 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_4372_1_406.{ec_u} C)) (ec85159_4372_1_371.{ec_u} C (@ec85159_4372_1_344.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_451.{ec_u} C)))))

@[reducible, expose] noncomputable def ec85159_4372_1_458.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (ec85159_4372_1_41.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_198.{ec_u} C (ec85159_4372_1_41.{ec_u} C) (@ec85159_4372_1_190.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_45.{ec_u} C) (@ec85159_4372_1_200.{ec_u} C (ec85159_4372_1_61.{ec_u} C) (@ec85159_4372_1_200.{ec_u} C (ec85159_4372_1_71.{ec_u} C) (@ec85159_4372_1_198.{ec_u} C (ec85159_4372_1_88.{ec_u} C) (ec85159_4372_1_186.{ec_u} C (ec85159_4372_1_113.{ec_u} C) ec85159_4372_1_24 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair) (ec85159_4372_1_194.{ec_u} C (ec85159_4372_1_416.{ec_u} C))) (ec85159_4372_1_196.{ec_u} C (ec85159_4372_1_412.{ec_u} C))) (ec85159_4372_1_196.{ec_u} C (ec85159_4372_1_409.{ec_u} C))) (@ec85159_4372_1_189.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_402.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_4372_1_459.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (ec85159_4372_1_46.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_271.{ec_u} C (ec85159_4372_1_46.{ec_u} C) (@ec85159_4372_1_255.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_62.{ec_u} C) (@ec85159_4372_1_264.{ec_u} C (ec85159_4372_1_69.{ec_u} C) (@ec85159_4372_1_255.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_87.{ec_u} C) (ec85159_4372_1_256.{ec_u} C (ec85159_4372_1_115.{ec_u} C) ec85159_4372_1_26 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet) (@ec85159_4372_1_253.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85159_4372_1_233.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_432.{ec_u} C)))) (ec85159_4372_1_270.{ec_u} C (@ec85159_4372_1_234.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_429.{ec_u} C)))) (@ec85159_4372_1_253.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec85159_4372_1_223.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_424.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_4372_1_460.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (ec85159_4372_1_25.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_235.{ec_u} C (ec85159_4372_1_25.{ec_u} C) (@ec85159_4372_1_226.{ec_u} C (ec85159_4372_1_37.{ec_u} C) (@ec85159_4372_1_226.{ec_u} C (ec85159_4372_1_46.{ec_u} C) (@ec85159_4372_1_220.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_62.{ec_u} C) (@ec85159_4372_1_224.{ec_u} C (ec85159_4372_1_69.{ec_u} C) (@ec85159_4372_1_220.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_87.{ec_u} C) (ec85159_4372_1_222.{ec_u} C (ec85159_4372_1_115.{ec_u} C) ec85159_4372_1_26 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet) (@ec85159_4372_1_214.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_431.{ec_u} C))) (ec85159_4372_1_228.{ec_u} C (ec85159_4372_1_208.{ec_u} C (@ec85159_4372_1_152.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_128.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_386.{ec_u} C)))))) (@ec85159_4372_1_214.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec85159_4372_1_184.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_152.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_131.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_364.{ec_u} C)))))) (ec85159_4372_1_227.{ec_u} C (ec85159_4372_1_206.{ec_u} C (ec85159_4372_1_181.{ec_u} C (ec85159_4372_1_149.{ec_u} C (ec85159_4372_1_260.{ec_u} C)))))) (ec85159_4372_1_227.{ec_u} C (ec85159_4372_1_206.{ec_u} C (ec85159_4372_1_181.{ec_u} C (ec85159_4372_1_149.{ec_u} C (ec85159_4372_1_91.{ec_u} C))))))

@[reducible, expose] noncomputable def ec85159_4372_1_461.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (ec85159_4372_1_46.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_345.{ec_u} C (ec85159_4372_1_46.{ec_u} C) (@ec85159_4372_1_343.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_62.{ec_u} C) (@ec85159_4372_1_349.{ec_u} C (ec85159_4372_1_69.{ec_u} C) (@ec85159_4372_1_343.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_87.{ec_u} C) (ec85159_4372_1_342.{ec_u} C (ec85159_4372_1_115.{ec_u} C) ec85159_4372_1_26 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet) (@ec85159_4372_1_339.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_451.{ec_u} C))) (ec85159_4372_1_351.{ec_u} C (ec85159_4372_1_334.{ec_u} C (ec85159_4372_1_310.{ec_u} C (@ec85159_4372_1_254.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_234.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_429.{ec_u} C))))))) (@ec85159_4372_1_339.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec85159_4372_1_319.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_290.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_254.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_223.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_424.{ec_u} C)))))))

@[reducible, expose] noncomputable def ec85159_4372_1_462.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_32.{ec_u} C (ec85159_4372_1_42.{ec_u} C (ec85159_4372_1_56.{ec_u} C (ec85159_4372_1_68.{ec_u} C (@ec85159_4372_1_82.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_98.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (ec85159_4372_1_160.{ec_u} C (@ec85159_4372_1_170.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_4372_1_170.{ec_u} C (ec85159_4372_1_20.{ec_u} C) (@ec85159_4372_1_174.{ec_u} C (ec85159_4372_1_41.{ec_u} C) (@ec85159_4372_1_171.{ec_u} C (ec85159_4372_1_45.{ec_u} C) (@ec85159_4372_1_165.{ec_u} C (ec85159_4372_1_61.{ec_u} C) (@ec85159_4372_1_165.{ec_u} C (ec85159_4372_1_71.{ec_u} C) (@ec85159_4372_1_174.{ec_u} C (ec85159_4372_1_88.{ec_u} C) (ec85159_4372_1_151.{ec_u} C (ec85159_4372_1_113.{ec_u} C) ec85159_4372_1_24 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair) (@ec85159_4372_1_159.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85159_4372_1_109.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_92.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_338.{ec_u} C))))) (ec85159_4372_1_167.{ec_u} C (ec85159_4372_1_145.{ec_u} C (ec85159_4372_1_102.{ec_u} C (ec85159_4372_1_288.{ec_u} C))))) (ec85159_4372_1_167.{ec_u} C (ec85159_4372_1_145.{ec_u} C (ec85159_4372_1_102.{ec_u} C (ec85159_4372_1_192.{ec_u} C))))) (ec85159_4372_1_401.{ec_u} C)) (ec85159_4372_1_151.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) ec85159_4372_1_22 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) Nat.instMulZeroClass)))) (ec85159_4372_1_391.{ec_u} C)) (ec85159_4372_1_359.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_391.{ec_u} C) (ec85159_4372_1_359.{ec_u} C)) (ec85159_4372_1_160.{ec_u} C (@ec85159_4372_1_171.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_4372_1_171.{ec_u} C (ec85159_4372_1_31.{ec_u} C) (ec85159_4372_1_151.{ec_u} C (ec85159_4372_1_39.{ec_u} C) ec85159_4372_1_16 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (@ec85159_4372_1_170.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_151.{ec_u} C (ec85159_4372_1_13.{ec_u} C) ec85159_4372_1_21 (ec85159_4372_1_53.{ec_u} C)) (ec85159_4372_1_391.{ec_u} C))) (ec85159_4372_1_401.{ec_u} C))))))))))

@[reducible, expose] noncomputable def ec85159_4372_1_463.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_32.{ec_u} C (ec85159_4372_1_42.{ec_u} C (ec85159_4372_1_55.{ec_u} C (@ec85159_4372_1_63.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_76.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_116.{ec_u} C (ec85159_4372_1_110.{ec_u} C (@ec85159_4372_1_137.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec85159_4372_1_117.{ec_u} C (ec85159_4372_1_20.{ec_u} C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 384034051398762755478996687) (instOfNatNat (nat_lit 384034051398762755478996687)))) fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole) (ec85159_4372_1_385.{ec_u} C))) (ec85159_4372_1_116.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_4372_1_142.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_142.{ec_u} C) (@ec85159_4372_1_164.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_4372_1_164.{ec_u} C (ec85159_4372_1_29.{ec_u} C) (ec85159_4372_1_154.{ec_u} C (ec85159_4372_1_40.{ec_u} C) ec85159_4372_1_30 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_4372_1_355.{ec_u} C)) (ec85159_4372_1_173.{ec_u} C (@ec85159_4372_1_108.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_390.{ec_u} C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_4372_1_142.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_164.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_156.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_108.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_95.{ec_u} C))) (ec85159_4372_1_355.{ec_u} C)) (ec85159_4372_1_154.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) ec85159_4372_1_22 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.semiring))))))) (ec85159_4372_1_110.{ec_u} C (@ec85159_4372_1_136.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_4372_1_137.{ec_u} C (ec85159_4372_1_25.{ec_u} C) (@ec85159_4372_1_130.{ec_u} C (ec85159_4372_1_37.{ec_u} C) (@ec85159_4372_1_130.{ec_u} C (ec85159_4372_1_46.{ec_u} C) (@ec85159_4372_1_104.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_62.{ec_u} C) (@ec85159_4372_1_136.{ec_u} C (ec85159_4372_1_69.{ec_u} C) (@ec85159_4372_1_104.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_87.{ec_u} C) (ec85159_4372_1_117.{ec_u} C (ec85159_4372_1_115.{ec_u} C) ec85159_4372_1_26 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet) (@ec85159_4372_1_119.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_390.{ec_u} C))) (ec85159_4372_1_135.{ec_u} C (@ec85159_4372_1_84.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_74.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_123.{ec_u} C))))) (@ec85159_4372_1_119.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec85159_4372_1_84.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_72.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_54.{ec_u} C))))) (ec85159_4372_1_117.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec85159_4372_1_22 (ec85159_4372_1_48.{ec_u} C))) (@ec85159_4372_1_137.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_117.{ec_u} C (ec85159_4372_1_13.{ec_u} C) ec85159_4372_1_21 (ec85159_4372_1_53.{ec_u} C)) (ec85159_4372_1_385.{ec_u} C))) (ec85159_4372_1_385.{ec_u} C)) (ec85159_4372_1_135.{ec_u} C (ec85159_4372_1_95.{ec_u} C))))))))))

@[reducible, expose] noncomputable def ec85159_4372_1_464.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (ec85159_4372_1_20.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_329.{ec_u} C (ec85159_4372_1_20.{ec_u} C) (@ec85159_4372_1_331.{ec_u} C (ec85159_4372_1_41.{ec_u} C) (@ec85159_4372_1_317.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_45.{ec_u} C) (@ec85159_4372_1_323.{ec_u} C (ec85159_4372_1_61.{ec_u} C) (@ec85159_4372_1_323.{ec_u} C (ec85159_4372_1_71.{ec_u} C) (@ec85159_4372_1_331.{ec_u} C (ec85159_4372_1_88.{ec_u} C) (ec85159_4372_1_320.{ec_u} C (ec85159_4372_1_113.{ec_u} C) ec85159_4372_1_24 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair) (ec85159_4372_1_328.{ec_u} C (ec85159_4372_1_313.{ec_u} C (ec85159_4372_1_279.{ec_u} C (ec85159_4372_1_440.{ec_u} C))))) (ec85159_4372_1_322.{ec_u} C (ec85159_4372_1_314.{ec_u} C (ec85159_4372_1_277.{ec_u} C (ec85159_4372_1_439.{ec_u} C))))) (ec85159_4372_1_322.{ec_u} C (ec85159_4372_1_314.{ec_u} C (ec85159_4372_1_277.{ec_u} C (ec85159_4372_1_437.{ec_u} C))))) (@ec85159_4372_1_318.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_4372_1_294.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_4372_1_273.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_434.{ec_u} C))))) (ec85159_4372_1_328.{ec_u} C (ec85159_4372_1_313.{ec_u} C (ec85159_4372_1_279.{ec_u} C (ec85159_4372_1_426.{ec_u} C)))))

@[reducible, expose] noncomputable def ec85159_4372_1_465.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_32.{ec_u} C (ec85159_4372_1_42.{ec_u} C (ec85159_4372_1_55.{ec_u} C (@ec85159_4372_1_63.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_79.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_121.{ec_u} C (ec85159_4372_1_118.{ec_u} C (@ec85159_4372_1_132.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_4372_1_132.{ec_u} C (ec85159_4372_1_29.{ec_u} C) (ec85159_4372_1_112.{ec_u} C (ec85159_4372_1_40.{ec_u} C) ec85159_4372_1_30 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_4372_1_309.{ec_u} C)) (ec85159_4372_1_403.{ec_u} C))) (ec85159_4372_1_121.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@ec85159_4372_1_166.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_4372_1_166.{ec_u} C (ec85159_4372_1_29.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (ec85159_4372_1_40.{ec_u} C) ec85159_4372_1_30 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_4372_1_356.{ec_u} C)) (ec85159_4372_1_163.{ec_u} C (ec85159_4372_1_150.{ec_u} C (ec85159_4372_1_388.{ec_u} C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_178.{ec_u} C (@ec85159_4372_1_157.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_105.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_261.{ec_u} C))) (ec85159_4372_1_356.{ec_u} C)) (ec85159_4372_1_178.{ec_u} C (@ec85159_4372_1_166.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_4372_1_157.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec85159_4372_1_105.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_361.{ec_u} C))) (ec85159_4372_1_356.{ec_u} C)) (ec85159_4372_1_163.{ec_u} C (ec85159_4372_1_150.{ec_u} C (ec85159_4372_1_93.{ec_u} C))))))) (ec85159_4372_1_118.{ec_u} C (@ec85159_4372_1_129.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_4372_1_106.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_25.{ec_u} C) (@ec85159_4372_1_138.{ec_u} C (ec85159_4372_1_37.{ec_u} C) (@ec85159_4372_1_138.{ec_u} C (ec85159_4372_1_46.{ec_u} C) (@ec85159_4372_1_106.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_62.{ec_u} C) (@ec85159_4372_1_129.{ec_u} C (ec85159_4372_1_69.{ec_u} C) (@ec85159_4372_1_132.{ec_u} C (ec85159_4372_1_87.{ec_u} C) (ec85159_4372_1_112.{ec_u} C (ec85159_4372_1_115.{ec_u} C) ec85159_4372_1_26 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet) (ec85159_4372_1_403.{ec_u} C)) (ec85159_4372_1_398.{ec_u} C)) (@ec85159_4372_1_120.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_361.{ec_u} C))) (ec85159_4372_1_134.{ec_u} C ec85159_4372_1_19 (ec85159_4372_1_51.{ec_u} C))) (ec85159_4372_1_134.{ec_u} C ec85159_4372_1_22 (ec85159_4372_1_48.{ec_u} C))) (@ec85159_4372_1_132.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_398.{ec_u} C) (ec85159_4372_1_309.{ec_u} C))) (ec85159_4372_1_126.{ec_u} C (ec85159_4372_1_261.{ec_u} C))))))))))

@[reducible, expose] noncomputable def ec85159_4372_1_466.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_341.{ec_u} C (ec85159_4372_1_340.{ec_u} C (ec85159_4372_1_354.{ec_u} C (ec85159_4372_1_372.{ec_u} C (ec85159_4372_1_379.{ec_u} C (ec85159_4372_1_461.{ec_u} C (ec85159_4372_1_452.{ec_u} C)) (ec85159_4372_1_449.{ec_u} C)) (ec85159_4372_1_444.{ec_u} C)) (ec85159_4372_1_351.{ec_u} C (ec85159_4372_1_400.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_4372_1_467.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_341.{ec_u} C (ec85159_4372_1_340.{ec_u} C (ec85159_4372_1_354.{ec_u} C (ec85159_4372_1_372.{ec_u} C (ec85159_4372_1_379.{ec_u} C (ec85159_4372_1_461.{ec_u} C (ec85159_4372_1_453.{ec_u} C)) (ec85159_4372_1_450.{ec_u} C)) (ec85159_4372_1_445.{ec_u} C)) (ec85159_4372_1_351.{ec_u} C (ec85159_4372_1_421.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_4372_1_468.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_32.{ec_u} C (ec85159_4372_1_42.{ec_u} C (ec85159_4372_1_55.{ec_u} C (ec85159_4372_1_75.{ec_u} C (ec85159_4372_1_90.{ec_u} C (@ec85159_4372_1_111.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_143.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_177.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_215.{ec_u} C (ec85159_4372_1_213.{ec_u} C (ec85159_4372_1_243.{ec_u} C (ec85159_4372_1_460.{ec_u} C (ec85159_4372_1_414.{ec_u} C)) (ec85159_4372_1_228.{ec_u} C (ec85159_4372_1_384.{ec_u} C)))) (ec85159_4372_1_215.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@ec85159_4372_1_266.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_4372_1_266.{ec_u} C (ec85159_4372_1_29.{ec_u} C) (ec85159_4372_1_250.{ec_u} C (ec85159_4372_1_40.{ec_u} C) ec85159_4372_1_30 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_4372_1_392.{ec_u} C)) (ec85159_4372_1_269.{ec_u} C (@ec85159_4372_1_218.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_431.{ec_u} C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_286.{ec_u} C (ec85159_4372_1_263.{ec_u} C (ec85159_4372_1_244.{ec_u} C (ec85159_4372_1_202.{ec_u} C))) (ec85159_4372_1_392.{ec_u} C)) (@ec85159_4372_1_249.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_250.{ec_u} C (ec85159_4372_1_28.{ec_u} C) ec85159_4372_1_23 (ec85159_4372_1_47.{ec_u} C)) (ec85159_4372_1_286.{ec_u} C (ec85159_4372_1_263.{ec_u} C (ec85159_4372_1_244.{ec_u} C (ec85159_4372_1_384.{ec_u} C))) (ec85159_4372_1_392.{ec_u} C)))))) (ec85159_4372_1_213.{ec_u} C (ec85159_4372_1_243.{ec_u} C (ec85159_4372_1_460.{ec_u} C (@ec85159_4372_1_235.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_222.{ec_u} C (ec85159_4372_1_28.{ec_u} C) ec85159_4372_1_23 (ec85159_4372_1_47.{ec_u} C)) (ec85159_4372_1_414.{ec_u} C))) (ec85159_4372_1_228.{ec_u} C (ec85159_4372_1_202.{ec_u} C)))))))))))))

@[reducible, expose] noncomputable def ec85159_4372_1_469.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_32.{ec_u} C (ec85159_4372_1_42.{ec_u} C (ec85159_4372_1_55.{ec_u} C (ec85159_4372_1_75.{ec_u} C (ec85159_4372_1_90.{ec_u} C (ec85159_4372_1_133.{ec_u} C (ec85159_4372_1_168.{ec_u} C (ec85159_4372_1_195.{ec_u} C (@ec85159_4372_1_219.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_251.{ec_u} C (ec85159_4372_1_252.{ec_u} C (ec85159_4372_1_285.{ec_u} C (ec85159_4372_1_304.{ec_u} C (ec85159_4372_1_330.{ec_u} C (ec85159_4372_1_459.{ec_u} C (ec85159_4372_1_443.{ec_u} C)) (ec85159_4372_1_433.{ec_u} C)) (ec85159_4372_1_408.{ec_u} C)) (ec85159_4372_1_393.{ec_u} C))) (ec85159_4372_1_251.{ec_u} C (ec85159_4372_1_252.{ec_u} C (ec85159_4372_1_282.{ec_u} C (ec85159_4372_1_411.{ec_u} C (ec85159_4372_1_443.{ec_u} C)) (ec85159_4372_1_438.{ec_u} C))) (ec85159_4372_1_251.{ec_u} C (ec85159_4372_1_252.{ec_u} C (ec85159_4372_1_282.{ec_u} C (ec85159_4372_1_411.{ec_u} C (ec85159_4372_1_433.{ec_u} C)) (ec85159_4372_1_423.{ec_u} C))) (ec85159_4372_1_252.{ec_u} C (ec85159_4372_1_285.{ec_u} C (ec85159_4372_1_304.{ec_u} C (ec85159_4372_1_330.{ec_u} C (ec85159_4372_1_459.{ec_u} C (ec85159_4372_1_438.{ec_u} C)) (ec85159_4372_1_423.{ec_u} C)) (ec85159_4372_1_408.{ec_u} C)) (ec85159_4372_1_393.{ec_u} C))))))))))))))

@[reducible, expose] noncomputable def ec85159_4372_1_470.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_466.{ec_u} C (ec85159_4372_1_341.{ec_u} C (ec85159_4372_1_346.{ec_u} C (ec85159_4372_1_457.{ec_u} C (ec85159_4372_1_455.{ec_u} C (ec85159_4372_1_375.{ec_u} C (ec85159_4372_1_427.{ec_u} C (ec85159_4372_1_456.{ec_u} C)) (ec85159_4372_1_454.{ec_u} C))))) (ec85159_4372_1_340.{ec_u} C (ec85159_4372_1_354.{ec_u} C (ec85159_4372_1_372.{ec_u} C (ec85159_4372_1_379.{ec_u} C (ec85159_4372_1_461.{ec_u} C (ec85159_4372_1_360.{ec_u} C (ec85159_4372_1_420.{ec_u} C (ec85159_4372_1_453.{ec_u} C)) (ec85159_4372_1_452.{ec_u} C))) (ec85159_4372_1_360.{ec_u} C (ec85159_4372_1_425.{ec_u} C (ec85159_4372_1_342.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) ec85159_4372_1_19 (ec85159_4372_1_51.{ec_u} C))) (ec85159_4372_1_360.{ec_u} C (ec85159_4372_1_420.{ec_u} C (ec85159_4372_1_450.{ec_u} C)) (ec85159_4372_1_449.{ec_u} C)))) (ec85159_4372_1_353.{ec_u} C (ec85159_4372_1_374.{ec_u} C (ec85159_4372_1_377.{ec_u} C ec85159_4372_1_15 (ec85159_4372_1_161.{ec_u} C)) (ec85159_4372_1_445.{ec_u} C)) (ec85159_4372_1_444.{ec_u} C))) (ec85159_4372_1_404.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_4372_1_471.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_466.{ec_u} C (ec85159_4372_1_341.{ec_u} C (ec85159_4372_1_346.{ec_u} C (ec85159_4372_1_457.{ec_u} C (ec85159_4372_1_455.{ec_u} C (ec85159_4372_1_375.{ec_u} C (ec85159_4372_1_427.{ec_u} C (ec85159_4372_1_375.{ec_u} C (ec85159_4372_1_428.{ec_u} C (ec85159_4372_1_368.{ec_u} C (ec85159_4372_1_358.{ec_u} C (ec85159_4372_1_442.{ec_u} C)))) (ec85159_4372_1_454.{ec_u} C))) (ec85159_4372_1_375.{ec_u} C (ec85159_4372_1_428.{ec_u} C (ec85159_4372_1_368.{ec_u} C (ec85159_4372_1_358.{ec_u} C (ec85159_4372_1_436.{ec_u} C)))) (ec85159_4372_1_456.{ec_u} C)))))) (ec85159_4372_1_340.{ec_u} C (ec85159_4372_1_354.{ec_u} C (ec85159_4372_1_372.{ec_u} C (ec85159_4372_1_379.{ec_u} C (ec85159_4372_1_461.{ec_u} C (ec85159_4372_1_360.{ec_u} C (ec85159_4372_1_425.{ec_u} C (ec85159_4372_1_453.{ec_u} C)) (ec85159_4372_1_452.{ec_u} C))) (ec85159_4372_1_360.{ec_u} C (ec85159_4372_1_425.{ec_u} C (ec85159_4372_1_450.{ec_u} C)) (ec85159_4372_1_449.{ec_u} C))) (ec85159_4372_1_353.{ec_u} C (ec85159_4372_1_374.{ec_u} C (ec85159_4372_1_377.{ec_u} C ec85159_4372_1_17 (ec85159_4372_1_162.{ec_u} C)) (ec85159_4372_1_445.{ec_u} C)) (ec85159_4372_1_444.{ec_u} C))) (ec85159_4372_1_404.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_4372_1_472.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_176.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_188.{ec_u} C (ec85159_4372_1_197.{ec_u} C (ec85159_4372_1_225.{ec_u} C (@ec85159_4372_1_257.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec85159_4372_1_274.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_316.{ec_u} C (ec85159_4372_1_321.{ec_u} C (ec85159_4372_1_337.{ec_u} C (ec85159_4372_1_464.{ec_u} C (ec85159_4372_1_441.{ec_u} C)) (ec85159_4372_1_435.{ec_u} C))) (ec85159_4372_1_316.{ec_u} C (ec85159_4372_1_321.{ec_u} C (ec85159_4372_1_337.{ec_u} C (ec85159_4372_1_464.{ec_u} C (ec85159_4372_1_419.{ec_u} C)) (ec85159_4372_1_399.{ec_u} C))) (ec85159_4372_1_316.{ec_u} C (ec85159_4372_1_325.{ec_u} C (ec85159_4372_1_326.{ec_u} C (ec85159_4372_1_312.{ec_u} C (ec85159_4372_1_281.{ec_u} C (ec85159_4372_1_415.{ec_u} C)))) (ec85159_4372_1_335.{ec_u} C (ec85159_4372_1_422.{ec_u} C (ec85159_4372_1_441.{ec_u} C)) (ec85159_4372_1_419.{ec_u} C))) (ec85159_4372_1_325.{ec_u} C (ec85159_4372_1_326.{ec_u} C (ec85159_4372_1_312.{ec_u} C (ec85159_4372_1_281.{ec_u} C (ec85159_4372_1_405.{ec_u} C)))) (ec85159_4372_1_335.{ec_u} C (ec85159_4372_1_422.{ec_u} C (ec85159_4372_1_435.{ec_u} C)) (ec85159_4372_1_399.{ec_u} C)))))))))) (ec85159_4372_1_197.{ec_u} C (ec85159_4372_1_225.{ec_u} C (@ec85159_4372_1_257.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_295.{ec_u} C (ec85159_4372_1_292.{ec_u} C (@ec85159_4372_1_301.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_4372_1_301.{ec_u} C (ec85159_4372_1_20.{ec_u} C) (@ec85159_4372_1_296.{ec_u} C (ec85159_4372_1_41.{ec_u} C) (@ec85159_4372_1_293.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_45.{ec_u} C) (@ec85159_4372_1_297.{ec_u} C (ec85159_4372_1_61.{ec_u} C) (@ec85159_4372_1_297.{ec_u} C (ec85159_4372_1_71.{ec_u} C) (@ec85159_4372_1_296.{ec_u} C (ec85159_4372_1_88.{ec_u} C) (ec85159_4372_1_291.{ec_u} C (ec85159_4372_1_113.{ec_u} C) ec85159_4372_1_24 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair) (ec85159_4372_1_448.{ec_u} C)) (ec85159_4372_1_447.{ec_u} C)) (ec85159_4372_1_446.{ec_u} C)) (@ec85159_4372_1_289.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_4372_1_273.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_434.{ec_u} C)))) (ec85159_4372_1_302.{ec_u} C (ec85159_4372_1_278.{ec_u} C (ec85159_4372_1_426.{ec_u} C)))) (ec85159_4372_1_430.{ec_u} C)) (ec85159_4372_1_413.{ec_u} C))) (ec85159_4372_1_295.{ec_u} C (ec85159_4372_1_292.{ec_u} C (@ec85159_4372_1_296.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_4372_1_296.{ec_u} C (ec85159_4372_1_29.{ec_u} C) (ec85159_4372_1_291.{ec_u} C (ec85159_4372_1_40.{ec_u} C) ec85159_4372_1_30 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_4372_1_395.{ec_u} C)) (ec85159_4372_1_448.{ec_u} C))) (ec85159_4372_1_295.{ec_u} C (ec85159_4372_1_303.{ec_u} C (ec85159_4372_1_299.{ec_u} C (ec85159_4372_1_283.{ec_u} C (ec85159_4372_1_415.{ec_u} C))) (ec85159_4372_1_307.{ec_u} C (ec85159_4372_1_418.{ec_u} C (ec85159_4372_1_430.{ec_u} C)) (ec85159_4372_1_311.{ec_u} C (ec85159_4372_1_447.{ec_u} C) (ec85159_4372_1_395.{ec_u} C)))) (ec85159_4372_1_303.{ec_u} C (ec85159_4372_1_299.{ec_u} C (ec85159_4372_1_283.{ec_u} C (ec85159_4372_1_405.{ec_u} C))) (ec85159_4372_1_307.{ec_u} C (ec85159_4372_1_418.{ec_u} C (ec85159_4372_1_413.{ec_u} C)) (ec85159_4372_1_311.{ec_u} C (ec85159_4372_1_446.{ec_u} C) (ec85159_4372_1_395.{ec_u} C))))))))))

@[reducible, expose] noncomputable def ec85159_4372_1_473.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_467.{ec_u} C (ec85159_4372_1_470.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_474.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_305.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_324.{ec_u} C (ec85159_4372_1_473.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_475.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_276.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_298.{ec_u} C (ec85159_4372_1_474.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_476.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_239.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_272.{ec_u} C (ec85159_4372_1_475.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_477.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_205.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_231.{ec_u} C (ec85159_4372_1_476.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_478.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_175.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_195.{ec_u} C (ec85159_4372_1_477.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_479.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_139.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_168.{ec_u} C (ec85159_4372_1_478.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_480.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_133.{ec_u} C (ec85159_4372_1_479.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_481.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_78.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_90.{ec_u} C (ec85159_4372_1_480.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_482.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_60.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_75.{ec_u} C (ec85159_4372_1_481.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_483.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_44.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_55.{ec_u} C (ec85159_4372_1_482.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_484.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_36.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_42.{ec_u} C (ec85159_4372_1_483.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_485.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_32.{ec_u} C (ec85159_4372_1_484.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_486.{ec_u} :
    (C : Type ec_u) → (∀ (c : C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.std.{ec_u} C c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85159_4372_1_485.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_487.{ec_u} :
    (C : Type ec_u) → {Q : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C → Prop} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C) M → Q M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C Q :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_488.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_486.{ec_u} C fun (c : C) {d : Nat} {x : Nat → Rat} {ξ : Nat → Nat → Rat} {D D' L L' : Real} {v w : Rat} {t₁ t₂ t : Nat → Rat} (h : OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet d x ξ D L v t₁) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet.add d x ξ D D' L L' v w t t₁ t₂ h

@[reducible, expose] noncomputable def ec85159_4372_1_489.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_176.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_188.{ec_u} C (ec85159_4372_1_185.{ec_u} C (ec85159_4372_1_209.{ec_u} C (ec85159_4372_1_240.{ec_u} C (ec85159_4372_1_458.{ec_u} C (ec85159_4372_1_407.{ec_u} C)) (ec85159_4372_1_396.{ec_u} C)) (ec85159_4372_1_381.{ec_u} C))) (ec85159_4372_1_472.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_490.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_467.{ec_u} C (ec85159_4372_1_471.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_491.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_305.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_324.{ec_u} C (ec85159_4372_1_490.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_492.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_276.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_298.{ec_u} C (ec85159_4372_1_491.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_493.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_239.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_272.{ec_u} C (ec85159_4372_1_492.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_494.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_205.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_231.{ec_u} C (ec85159_4372_1_493.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_495.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_175.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_195.{ec_u} C (ec85159_4372_1_494.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_496.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_139.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_168.{ec_u} C (ec85159_4372_1_495.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_497.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_133.{ec_u} C (ec85159_4372_1_496.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_498.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_78.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_90.{ec_u} C (ec85159_4372_1_497.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_499.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_60.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_75.{ec_u} C (ec85159_4372_1_498.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_500.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_44.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_55.{ec_u} C (ec85159_4372_1_499.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_501.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_36.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_42.{ec_u} C (ec85159_4372_1_500.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_502.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_32.{ec_u} C (ec85159_4372_1_501.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_503.{ec_u} :
    (C : Type ec_u) → (∀ (c : C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.std.{ec_u} C c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85159_4372_1_502.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_504.{ec_u} :
    (C : Type ec_u) → {Q : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C → Prop} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C) M → Q M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C Q :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_505.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_504.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M

@[reducible, expose] noncomputable def ec85159_4372_1_506.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_503.{ec_u} C fun (c : C) {d : Nat} {x : Nat → Rat} {ξ : Nat → Nat → Rat} {D D' L L' : Real} {v w : Rat} {t₁ t₂ t : Nat → Rat} (h : OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet d x ξ D L v t₁) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet.mul d x ξ D D' L L' v w t t₁ t₂ h

@[reducible, expose] noncomputable def ec85159_4372_1_507.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_176.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (ec85159_4372_1_185.{ec_u} C (ec85159_4372_1_209.{ec_u} C (ec85159_4372_1_240.{ec_u} C (ec85159_4372_1_458.{ec_u} C (@ec85159_4372_1_198.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85159_4372_1_198.{ec_u} C (ec85159_4372_1_14.{ec_u} C) (ec85159_4372_1_186.{ec_u} C (ec85159_4372_1_7.{ec_u} C (ec85159_4372_1_14.{ec_u} C)) ec85159_4372_1_15 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instAddNat) a b) (ec85159_4372_1_407.{ec_u} C)) (ec85159_4372_1_186.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) ec85159_4372_1_19 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) Nat.instOne)))) (ec85159_4372_1_396.{ec_u} C)) (ec85159_4372_1_381.{ec_u} C))) (ec85159_4372_1_489.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_508.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_141.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_141.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_507.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_509.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_99.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_99.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_508.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_510.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_77.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_82.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_509.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_511.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_59.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_68.{ec_u} C (ec85159_4372_1_510.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_512.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_44.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_56.{ec_u} C (ec85159_4372_1_511.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_513.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_36.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_42.{ec_u} C (ec85159_4372_1_512.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_514.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_32.{ec_u} C (ec85159_4372_1_513.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_515.{ec_u} :
    (C : Type ec_u) → (∀ (c : C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.std.{ec_u} C c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85159_4372_1_514.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_516.{ec_u} :
    (C : Type ec_u) → {Q : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C → Prop} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C) M → Q M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C Q :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_517 :
    Nat → Nat :=
  fun (n : Nat) ↦ ec85159_4372_1_34 n ec85159_4372_1_27

@[reducible, expose] noncomputable def ec85159_4372_1_518.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_515.{ec_u} C fun (c : C) {d : Nat} {x y : Nat → Rat} {L : Real} {n : Nat} {a b : Rat} (h : OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L (ec85159_4372_1_34 n ec85159_4372_1_27) a b) ↦ @Eq.mp.{0} (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L (ec85159_4372_1_517 n) a b) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair.match_1.{1} (fun (x : Nat) (x_1 x_2 : Rat) ↦ Prop) (ec85159_4372_1_517 n) a b (fun (a b : Rat) ↦ And (@Eq.{1} Rat a b) (@LE.le.{0} Real Real.instLE (ec85159_4372_1_5 a) L)) fun (n : Nat) (a b : Rat) ↦ Or (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L n a b) (Or (@Exists.{1} Rat fun (u : Rat) ↦ @Exists.{1} Rat fun (v : Rat) ↦ @Exists.{1} Rat fun (s : Rat) ↦ @Exists.{1} Rat fun (t : Rat) ↦ And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L n u v) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L n s t) (And (@Eq.{1} Rat a (ec85159_4372_1_35 u s)) (@Eq.{1} Rat b (ec85159_4372_1_35 v t))))) (@Exists.{1} Rat fun (u : Rat) ↦ @Exists.{1} Rat fun (v : Rat) ↦ @Exists.{1} Nat fun (i : Nat) ↦ And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L n u v) (And (@LT.lt.{0} Nat instLTNat i d) (And (@Eq.{1} Rat a (ec85159_4372_1_33 u (x i))) (@Eq.{1} Rat b (ec85159_4372_1_33 v (y i)))))))) (@ec85159_4372_1_3 (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L (ec85159_4372_1_517 n) a b) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair.match_1.{1} (fun (x : Nat) (x_1 x_2 : Rat) ↦ Prop) (ec85159_4372_1_517 n) a b (fun (a b : Rat) ↦ And (@Eq.{1} Rat a b) (@LE.le.{0} Real Real.instLE (ec85159_4372_1_5 a) L)) fun (n : Nat) (a b : Rat) ↦ Or (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L n a b) (Or (@Exists.{1} Rat fun (u : Rat) ↦ @Exists.{1} Rat fun (v : Rat) ↦ @Exists.{1} Rat fun (s : Rat) ↦ @Exists.{1} Rat fun (t : Rat) ↦ And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L n u v) (And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L n s t) (And (@Eq.{1} Rat a (ec85159_4372_1_35 u s)) (@Eq.{1} Rat b (ec85159_4372_1_35 v t))))) (@Exists.{1} Rat fun (u : Rat) ↦ @Exists.{1} Rat fun (v : Rat) ↦ @Exists.{1} Nat fun (i : Nat) ↦ And (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L n u v) (And (@LT.lt.{0} Nat instLTNat i d) (And (@Eq.{1} Rat a (ec85159_4372_1_33 u (x i))) (@Eq.{1} Rat b (ec85159_4372_1_33 v (y i)))))))) (fun (_a : Prop) ↦ _a) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair.eq_def d x y L (ec85159_4372_1_517 n) a b)) h

@[reducible, expose] noncomputable def ec85159_4372_1_519.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_487.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)

@[reducible, expose] noncomputable def ec85159_4372_1_520.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_505.{ec_u} C (ec85159_4372_1_506.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_521.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))

@[reducible, expose] noncomputable def ec85159_4372_1_522.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))

@[reducible, expose] noncomputable def ec85159_4372_1_523.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))

@[reducible, expose] noncomputable def ec85159_4372_1_524.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_522.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85159_4372_1_465.{ec_u} C) fun (c : C) {d : Nat} {x : Nat → Rat} {ξ : Nat → Nat → Rat} {t : Nat → Rat} {i : Nat} (h : @LT.lt.{0} Nat instLTNat i d) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.jet_coord d x ξ t i h)

@[reducible, expose] noncomputable def ec85159_4372_1_525.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_521.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85159_4372_1_468.{ec_u} C) fun (c : C) {d : Nat} {x : Nat → Rat} {ξ : Nat → Nat → Rat} {D L : Real} {v : Rat} {t₁ t : Nat → Rat} (h : OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet d x ξ D L v t₁) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet.neg d x ξ D L v t t₁ h)

@[reducible, expose] noncomputable def ec85159_4372_1_526.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_523.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85159_4372_1_463.{ec_u} C) fun (c : C) {d : Nat} {x : Nat → Rat} {ξ : Nat → Nat → Rat} {v : Rat} {t : Nat → Rat} (h : OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole v) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.jet_const d x ξ v t h)

@[reducible, expose] noncomputable def ec85159_4372_1_527.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_519.{ec_u} C (ec85159_4372_1_488.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_528.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))))

@[reducible, expose] noncomputable def ec85159_4372_1_529.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_528.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85159_4372_1_469.{ec_u} C) fun (c : C) {d : Nat} {x : Nat → Rat} {ξ : Nat → Nat → Rat} {D D' L L' : Real} {v : Rat} {t : Nat → Rat} (h : OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet d x ξ D L v t) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet.mono d x ξ D D' L L' v t h)

@[reducible, expose] noncomputable def ec85159_4372_1_530.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))))) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_516.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))))

@[reducible, expose] noncomputable def ec85159_4372_1_531.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_462.{ec_u} C)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_462.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_462.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))))))

@[reducible, expose] noncomputable def ec85159_4372_1_532.{ec_u} :
    (C : Type ec_u) → (∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_462.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_462.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))))))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_462.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))))))

@[reducible, expose] noncomputable def ec85159_4372_1_533.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → One.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → One.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy.{ec_u} C M

@[reducible, expose] noncomputable def ec85159_4372_1_534.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Zero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → Zero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy.{ec_u} C M

@[reducible, expose] noncomputable def ec85159_4372_1_535.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Add.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → Add.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy.{ec_u} C M

@[reducible, expose] noncomputable def ec85159_4372_1_536.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (x : Nat) → OfNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M) x → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M)

@[reducible, expose] noncomputable def ec85159_4372_1_537.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {β : Type} → {γ : outParam.{2} Type} → HMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M) β γ → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M → β → γ :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M)

@[reducible, expose] noncomputable def ec85159_4372_1_538.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (x : Nat) → OfNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) x → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M)

@[reducible, expose] noncomputable def ec85159_4372_1_539.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M B :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.app.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_540.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Add.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec85159_4372_1_535.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) fun (c : C) ↦ Rat.instAdd

@[reducible, expose] noncomputable def ec85159_4372_1_541.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Neg.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNegTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) fun (c : C) ↦ Rat.instNeg

@[reducible, expose] noncomputable def ec85159_4372_1_542.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec85159_4372_1_539.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_543.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.height.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField

@[reducible, expose] noncomputable def ec85159_4372_1_544.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Max.max.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMaxTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instMax)

@[reducible, expose] noncomputable def ec85159_4372_1_545.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → HMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) fun (c : C) ↦ Rat.instMul)

@[reducible, expose] noncomputable def ec85159_4372_1_546.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec85159_4372_1_538.{ec_u} C M (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (ec85159_4372_1_534.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instZero))

@[reducible, expose] noncomputable def ec85159_4372_1_547.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec85159_4372_1_538.{ec_u} C M (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (ec85159_4372_1_533.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instOne))

@[reducible, expose] noncomputable def ec85159_4372_1_548.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M) (ec85159_4372_1_540.{ec_u} C M))

@[reducible, expose] noncomputable def ec85159_4372_1_549.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (ec85159_4372_1_535.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instAdd))

@[reducible, expose] noncomputable def ec85159_4372_1_550.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec85159_4372_1_537.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Q.{ec_u} C M) (ec85159_4372_1_545.{ec_u} C M)

theorem ec85159_4372_1_551.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_462.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ticket : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_462.{ec_u} C) M) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C) M) (ticket_2 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C) M) (ticket_3 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C) M) (ticket_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C) M) (ticket_5 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C) M) (ticket_6 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C) M) (ticket_7 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C) M) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.mk.{ec_u} C M ((no_implicit_lambda% ticket)) ((no_implicit_lambda% ticket_1)) ((no_implicit_lambda% ticket_2)) ((no_implicit_lambda% ticket_3)) ((no_implicit_lambda% ticket_4)) ((no_implicit_lambda% ticket_5)) ((no_implicit_lambda% ticket_6)) ((no_implicit_lambda% ticket_7))

@[reducible, expose] noncomputable def ec85159_4372_1_552.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_462.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))))) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_531.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85159_4372_1_462.{ec_u} C) fun (c : C) {d : Nat} {x y : Nat → Rat} {L : Real} {a b : Rat} (h : OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L (ec85159_4372_1_0 (@Zero.toOfNat0.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))) a b) ↦ @Eq.mp.{0} (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L (ec85159_4372_1_0 (instOfNatNat (nat_lit 0))) a b) (And (@Eq.{1} Rat a b) (@LE.le.{0} Real Real.instLE (ec85159_4372_1_5 a) L)) (@ec85159_4372_1_3 (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair d x y L (ec85159_4372_1_0 (instOfNatNat (nat_lit 0))) a b) (And (@Eq.{1} Rat a b) (@LE.le.{0} Real Real.instLE (ec85159_4372_1_5 a) L)) (fun (_a : Prop) ↦ _a) (OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair.eq_1 d x y L a b)) h)

@[reducible, expose] noncomputable def ec85159_4372_1_553.{ec_u} :
    (C : Type ec_u) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))))) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_530.{ec_u} C (ec85159_4372_1_518.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_554.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_462.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))))))) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_532.{ec_u} C (ec85159_4372_1_551.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_555.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_514.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))))) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_552.{ec_u} C (ec85159_4372_1_554.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_556.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_469.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))))) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_553.{ec_u} C (ec85159_4372_1_555.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_557.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_463.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))))) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_529.{ec_u} C (ec85159_4372_1_556.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_558.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_465.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)))) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_526.{ec_u} C (ec85159_4372_1_557.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_559.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_468.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M))) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_524.{ec_u} C (ec85159_4372_1_558.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_560.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_485.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M)) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_525.{ec_u} C (ec85159_4372_1_559.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_561.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_4372_1_502.{ec_u} C)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules.{ec_u} C M) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_527.{ec_u} C (ec85159_4372_1_560.{ec_u} C)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_TransferOfAuxiliaries
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring the auxiliaries

Denominators, rounding and noise grid.
-/

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u}

@[reducible, expose] noncomputable def ec12662_1503_1_0 :
    Ring.{0} Rat :=
  @DivisionRing.toRing.{0} Rat Rat.instDivisionRing

@[reducible, expose] noncomputable def ec12662_1503_1_1 :
    Int → Rat :=
  @Int.cast.{0} Rat Rat.instIntCast

@[reducible, expose] noncomputable def ec12662_1503_1_2.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_3 :
    @CharZero.{0} Rat (@AddGroupWithOne.toAddMonoidWithOne.{0} Rat (@Ring.toAddGroupWithOne.{0} Rat (@DivisionRing.toRing.{0} Rat (@Field.toDivisionRing.{0} Rat Rat.instField)))) → Rat → Real :=
  @OAI.NumberTheory.Transcendence.Arith.height.{0} Rat Rat.instField

@[reducible, expose] noncomputable def ec12662_1503_1_4 :
    @NumberField.InfinitePlace.{0} Rat Rat.instField → @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField :=
  @OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField

@[reducible, expose] noncomputable def ec12662_1503_1_5 :
    Real → Real → Real :=
  @Max.max.{0} Real Real.instMax

@[reducible, expose] noncomputable def ec12662_1503_1_6 :
    CommSemiring.{0} Int :=
  @CommRing.toCommSemiring.{0} Int Int.instCommRing

@[reducible, expose] noncomputable def ec12662_1503_1_7 :
    OfNat.{0} Rat (nat_lit 0) → Rat :=
  @OfNat.ofNat.{0} Rat (nat_lit 0)

@[reducible, expose] noncomputable def ec12662_1503_1_8.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_9 :
    Real → Real :=
  @Neg.neg.{0} Real Real.instNeg

@[reducible, expose] noncomputable def ec12662_1503_1_10.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_11.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_12 :
    Rat → @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost Rat Rat.instField Rat.numberField :=
  @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.logAbs Rat Rat.instField Rat.numberField

@[reducible, expose] noncomputable def ec12662_1503_1_13.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_14 :
    Rat → Real :=
  ec12662_1503_1_3 Rat.instCharZero

@[reducible, expose] noncomputable def ec12662_1503_1_15 :
    @Algebra.{0, 0} Int Rat Int.instCommSemiring (@Ring.toSemiring.{0} Rat ec12662_1503_1_0) :=
  @Ring.toIntAlgebra.{0} Rat ec12662_1503_1_0

@[reducible, expose] noncomputable def ec12662_1503_1_16.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_2.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_2.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec12662_1503_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_17.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec12662_1503_1_2.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec12662_1503_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_18.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_2.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec12662_1503_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_19 :
    Semiring.{0} Rat :=
  @CommSemiring.toSemiring.{0} Rat (@CommRing.toCommSemiring.{0} Rat Rat.commRing)

@[reducible, expose] noncomputable def ec12662_1503_1_20 :
    Rat :=
  ec12662_1503_1_7 (@Rat.instOfNat (nat_lit 0))

@[reducible, expose] noncomputable def ec12662_1503_1_21 :
    AddGroupWithOne.{0} Rat :=
  @Ring.toAddGroupWithOne.{0} Rat ec12662_1503_1_0

@[reducible, expose] noncomputable def ec12662_1503_1_22.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_8.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_23.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec12662_1503_1_2.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_2.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec12662_1503_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_24.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_8.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_25.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_10.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_26 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775217832608434845261154) (instOfNatNat (nat_lit 161775217832608434845261154)))

@[reducible, expose] noncomputable def ec12662_1503_1_27.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_11.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_28 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))

@[reducible, expose] noncomputable def ec12662_1503_1_29 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))

@[reducible, expose] noncomputable def ec12662_1503_1_30 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467)))

@[reducible, expose] noncomputable def ec12662_1503_1_31.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_13.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_32.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_13.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_33 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000109000732001360) (instOfNatNat (nat_lit 1000109000732001360)))

@[reducible, expose] noncomputable def ec12662_1503_1_34 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))

@[reducible, expose] noncomputable def ec12662_1503_1_35.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_13.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_36 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000119000788001423) (instOfNatNat (nat_lit 1000119000788001423)))

@[reducible, expose] noncomputable def ec12662_1503_1_37 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 595495112736654585685582174) (instOfNatNat (nat_lit 595495112736654585685582174)))

@[reducible, expose] noncomputable def ec12662_1503_1_38 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 384034051398762755478996687) (instOfNatNat (nat_lit 384034051398762755478996687)))

@[reducible, expose] noncomputable def ec12662_1503_1_39 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))

@[reducible, expose] noncomputable def ec12662_1503_1_40 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 432884070151403469990325823) (instOfNatNat (nat_lit 432884070151403469990325823)))

@[reducible, expose] noncomputable def ec12662_1503_1_41 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible, expose] noncomputable def ec12662_1503_1_42 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000778001419) (instOfNatNat (nat_lit 1000118000778001419)))

@[reducible, expose] noncomputable def ec12662_1503_1_43 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 489419801062683034652203826) (instOfNatNat (nat_lit 489419801062683034652203826)))

@[reducible, expose] noncomputable def ec12662_1503_1_44.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_11.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_45 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 262258640031860251577660148) (instOfNatNat (nat_lit 262258640031860251577660148)))

@[reducible, expose] noncomputable def ec12662_1503_1_46.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_10.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_47 :
    NonAssocSemiring.{0} Int :=
  @Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int ec12662_1503_1_6)

@[reducible, expose] noncomputable def ec12662_1503_1_48.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_2.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_18.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_49 :
    NonAssocSemiring.{0} Rat :=
  @Semiring.toNonAssocSemiring.{0} Rat ec12662_1503_1_19

@[reducible, expose] noncomputable def ec12662_1503_1_50 :
    Rat → Rat → Rat :=
  @HMul.hMul.{0, 0, 0} Rat Rat Rat (@instHMul.{0} Rat Rat.instMul)

@[reducible, expose] noncomputable def ec12662_1503_1_51.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_2.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_2.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_23.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_52.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.cost.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField

theorem ec12662_1503_1_53.{ec_u} :
    ∀ (C : Type ec_u) (c : C), @CharZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@Ring.toAddGroupWithOne.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@DivisionRing.toRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instField)))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField

@[reducible, expose] noncomputable def ec12662_1503_1_54.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_22.{ec_u} C (ec12662_1503_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_55.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.place.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField

@[reducible, expose] noncomputable def ec12662_1503_1_56.{ec_u} :
    (C : Type ec_u) → (x : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x → @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField Rat.numberField :=
  fun (C : Type ec_u) (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.logAbs (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField Rat.numberField

@[reducible, expose] noncomputable def ec12662_1503_1_57 :
    Rat :=
  ec12662_1503_1_7 (@Zero.toOfNat0.{0} Rat (@MulZeroClass.toZero.{0} Rat (@instMulZeroClassOfSemiring.{0} Rat Rat.semiring)))

@[reducible, expose] noncomputable def ec12662_1503_1_58.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec12662_1503_1_52.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_59.{ec_u} :
    (C : Type ec_u) → (c : C) → Int → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (n : Int) ↦ @Int.cast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instIntCast n

@[reducible, expose] noncomputable def ec12662_1503_1_60.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec12662_1503_1_55.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_61.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_10.{ec_u} C (ec12662_1503_1_46.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_62.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_11.{ec_u} C (ec12662_1503_1_27.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_63.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_11.{ec_u} C (ec12662_1503_1_44.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_64.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_8.{ec_u} C (ec12662_1503_1_55.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_65.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_54.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec12662_1503_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_66.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_60.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_67.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_13.{ec_u} C (ec12662_1503_1_52.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_68.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_60.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_69.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_2.{ec_u} C)) (ec12662_1503_1_52.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_17.{ec_u} C (ec12662_1503_1_52.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_70.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) (ec12662_1503_1_2.{ec_u} C)) (ec12662_1503_1_55.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_17.{ec_u} C (ec12662_1503_1_55.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_71.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_22.{ec_u} C (ec12662_1503_1_54.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_72.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_8.{ec_u} C (ec12662_1503_1_52.{ec_u} C) (ec12662_1503_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_73.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_64.{ec_u} C (ec12662_1503_1_2.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_74.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec12662_1503_1_71.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_75.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instZero)

@[reducible, expose] noncomputable def ec12662_1503_1_76.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_71.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_71.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_71.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec12662_1503_1_71.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_77.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec12662_1503_1_71.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_78.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_71.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec12662_1503_1_71.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_79.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_71.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_71.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_71.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec12662_1503_1_71.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_80.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec12662_1503_1_72.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec12662_1503_1_72.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_81.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec12662_1503_1_72.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_72.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec12662_1503_1_72.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_82.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_77.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_83.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_77.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_84.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_85.{ec_u} :
    (C : Type ec_u) → (x : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x → Real :=
  fun (C : Type ec_u) (x : C) ↦ @OAI.NumberTheory.Transcendence.Arith.height.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField (ec12662_1503_1_53.{ec_u} C x)

@[reducible, expose] noncomputable def ec12662_1503_1_86.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec12662_1503_1_73.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec12662_1503_1_73.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_87 :
    @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost Rat Rat.instField Rat.numberField → @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → Real :=
  @DFunLike.coe.{1, 1, 1} (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost Rat Rat.instField Rat.numberField) (@OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField) (fun (x : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField) ↦ Real) (@Finsupp.instFunLike.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField) Real Real.instZero)

@[reducible, expose] noncomputable def ec12662_1503_1_88.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) (ec12662_1503_1_72.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_80.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_89.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_24.{ec_u} C (ec12662_1503_1_72.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_90.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_8.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec12662_1503_1_73.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_91.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_89.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec12662_1503_1_89.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_92.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_89.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec12662_1503_1_89.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec12662_1503_1_89.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_93.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_54.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec12662_1503_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec12662_1503_1_17.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C))

@[reducible, expose] noncomputable def ec12662_1503_1_94.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_90.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec12662_1503_1_90.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_95.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_90.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec12662_1503_1_90.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec12662_1503_1_90.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_96.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_58.{ec_u} C (ec12662_1503_1_66.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_97.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_89.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec12662_1503_1_89.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_98.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_89.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_89.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_89.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec12662_1503_1_89.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.int.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_99.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_90.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_90.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_90.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec12662_1503_1_90.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_101.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_64.{ec_u} C (ec12662_1503_1_71.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_102.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_72.{ec_u} C) (ec12662_1503_1_52.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec12662_1503_1_72.{ec_u} C)) (ec12662_1503_1_52.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec12662_1503_1_72.{ec_u} C) (ec12662_1503_1_52.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_103.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_22.{ec_u} C (ec12662_1503_1_90.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_104.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_22.{ec_u} C (ec12662_1503_1_89.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_105.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_64.{ec_u} C (ec12662_1503_1_72.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_106.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) (ec12662_1503_1_71.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_55.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_107.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec12662_1503_1_103.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_108.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec12662_1503_1_103.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_109.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_104.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_104.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec12662_1503_1_104.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_110.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_104.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_104.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_104.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec12662_1503_1_104.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_111.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_103.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec12662_1503_1_103.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_112.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec12662_1503_1_101.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_113.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_101.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_101.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_101.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec12662_1503_1_101.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_114.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_104.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_104.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_104.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec12662_1503_1_104.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_115.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec12662_1503_1_101.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_116.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_104.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec12662_1503_1_104.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_117.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_103.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_103.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_103.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec12662_1503_1_103.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_118.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_101.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec12662_1503_1_101.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_119.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_104.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec12662_1503_1_104.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec12662_1503_1_104.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_120.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_103.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec12662_1503_1_103.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_121.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_105.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec12662_1503_1_105.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_122.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_105.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_105.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec12662_1503_1_105.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_123.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.semiring)))

@[reducible, expose] noncomputable def ec12662_1503_1_124.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_105.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_105.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_105.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec12662_1503_1_105.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_125.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_118.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_126.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_112.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_127.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_104.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_104.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_104.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_110.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_128.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_2.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_2.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec12662_1503_1_2.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec12662_1503_1_18.{ec_u} C (ec12662_1503_1_35.{ec_u} C) ec12662_1503_1_38 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole)

@[reducible, expose] noncomputable def ec12662_1503_1_129.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_107.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_130.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_107.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_131.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_105.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_105.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_105.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_124.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_132.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_84.{ec_u} C (ec12662_1503_1_65.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_133.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_130.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_134.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_126.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_135.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_130.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_136.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec12662_1503_1_44.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (ec12662_1503_1_44.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_130.{ec_u} C (ec12662_1503_1_44.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_137.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) (ec12662_1503_1_104.{ec_u} C)) (ec12662_1503_1_55.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec12662_1503_1_104.{ec_u} C) (ec12662_1503_1_55.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_138.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec12662_1503_1_55.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_112.{ec_u} C (ec12662_1503_1_55.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_139.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_64.{ec_u} C (ec12662_1503_1_104.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_140.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec12662_1503_1_55.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_101.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_138.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_141.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec12662_1503_1_63.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_103.{ec_u} C) (ec12662_1503_1_63.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_108.{ec_u} C (ec12662_1503_1_63.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_142.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instAdd) a b

@[reducible, expose] noncomputable def ec12662_1503_1_143.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec12662_1503_1_139.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_144.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_139.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec12662_1503_1_139.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_145.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_139.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_139.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_139.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec12662_1503_1_139.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_146.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_139.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_139.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec12662_1503_1_139.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec12662_1503_1_139.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_147.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec12662_1503_1_139.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_148.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_139.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec12662_1503_1_139.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_149.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_139.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec12662_1503_1_139.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec12662_1503_1_139.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_150.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_71.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_84.{ec_u} C (ec12662_1503_1_93.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_151.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec12662_1503_1_139.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_152.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_143.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_153.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_22.{ec_u} C (ec12662_1503_1_139.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_154.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_152.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_155.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_153.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_153.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_153.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec12662_1503_1_153.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_156.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_153.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec12662_1503_1_153.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec12662_1503_1_153.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_157.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HDiv.hDiv.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHDiv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@DivInvMonoid.toDiv.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instDivInvMonoid)) a b

@[reducible, expose] noncomputable def ec12662_1503_1_158.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec12662_1503_1_153.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_153.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec12662_1503_1_153.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_159.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_153.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec12662_1503_1_153.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_160.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_153.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_153.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_153.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_155.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_161.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @Max.max.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@SemilatticeSup.toMax.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@Lattice.toSemilatticeSup.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@DistribLattice.toLattice.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instDistribLatticeOfLinearOrder.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.linearOrder)))) a b

@[reducible, expose] noncomputable def ec12662_1503_1_162.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec12662_1503_1_24.{ec_u} C (ec12662_1503_1_153.{ec_u} C)

@[reducible, expose] noncomputable def ec12662_1503_1_163.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec12662_1503_1_55.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) (ec12662_1503_1_55.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec12662_1503_1_139.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec12662_1503_1_143.{ec_u} C (ec12662_1503_1_55.{ec_u} C)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end


