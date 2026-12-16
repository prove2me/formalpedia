-- Prove2me | Definitions.hex_3b.hex_9b.Def_OAIQ844VE329
-- name    : OAIQ844VE329
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:27:32.008369+00:00
-- url     : https://prove2.me/theorems/3b9b44e8-3c05-53b8-ac21-595e70172e3f
-- title:
--   Definitions bundle OAIQ844VE329 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 302 declarations of OpenAI's Lean: 24 definitions and 278 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_74`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_75`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_76`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_77`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_78`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_79`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_80`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_81`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_82`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_83`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_84`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_85`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_86`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_87`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_88`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_89`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_90`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_91`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_92`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_358`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_359`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_379`, `OAI.NumberTheory.EffectiveVojta.Transfer.Galois.ec23990_3402_1_562`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_HerbrandSearch_Computability`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HerbrandSearch/Computability.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Transfer_GaloisAction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/GaloisAction.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE310`, `OAIQ844VE311` and `OAIQ844VE312` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE342`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_ff.hex_ad.Def_OAIQ844VE310
import Definitions.hex_2b.hex_21.Def_OAIQ844VE311
import Definitions.hex_b6.hex_53.Def_OAIQ844VE312

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Computability
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repEmbedding _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repWithBot _root_.OAI.NumberTheory.Transcendence.Effective.repWithTop
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness and computability of the validity test

For fixed theory, query and clock the test is computable uniformly in the
numeric parameters and the stage cutoff.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

open OAI.NumberTheory.Transcendence.Effective
open Herbrand

/-! ## Effective operations on tests -/

/-! ## Computing ground terms -/

/-! ## Game and goals -/

attribute [local instance] OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest
@[reducible] noncomputable def ec49189_2943_1_74 :
    (Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_66

@[reducible] noncomputable def ec49189_2943_1_75 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_73

@[reducible] noncomputable def ec49189_2943_1_76 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec49189_2943_1_75 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec49189_2943_1_77 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (n : Nat) ↦ Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ ec49189_2943_1_66

@[reducible] noncomputable def ec49189_2943_1_78 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (α → β → Prod.{0, 0} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (fst : α) ↦ β → Prod.{0, 0} α β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} β (fun (snd : β) ↦ Prod.{0, 0} α β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} α β inst inst_1) (@Prod.mk.{0, 0} α β)

@[reducible] noncomputable def ec49189_2943_1_79 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_76 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec49189_2943_1_80 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec49189_2943_1_5 p) (@OAI.NumberTheory.Transcendence.Effective.getE.{1} (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite.{1} α p inst_1 x y)

@[reducible] noncomputable def ec49189_2943_1_81 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec49189_2943_1_78 OAI.NumberTheory.Transcendence.Effective.can_pair.{0, 0}

@[reducible] noncomputable def ec49189_2943_1_82 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec49189_2943_1_75 ec49189_2943_1_18

@[reducible] noncomputable def ec49189_2943_1_83 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec49189_2943_1_75 ec49189_2943_1_16

@[reducible] noncomputable def ec49189_2943_1_84 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec49189_2943_1_80 OAI.NumberTheory.Transcendence.Effective.can_ite.{0}

@[reducible] noncomputable def ec49189_2943_1_85 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_81

@[reducible] noncomputable def ec49189_2943_1_86 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_82 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec49189_2943_1_87 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_83 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec49189_2943_1_88 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec49189_2943_1_86

@[reducible] noncomputable def ec49189_2943_1_89 :
    (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Bool → List.{0} Nat → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ec49189_2943_1_77

@[reducible] noncomputable def ec49189_2943_1_90 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_84 ec49189_2943_1_46

@[reducible] noncomputable def ec49189_2943_1_91 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_90

@[reducible] noncomputable def ec49189_2943_1_92 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  ec49189_2943_1_75 ec49189_2943_1_70

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (g : JetAgreement)

variable (T : ℕ)

theorem ec24948_3334_1_1947 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (ec24948_3334_1_661 g) ec24948_3334_1_1078 → @Eq.{1} Real (ec24948_3334_1_661 g) (ec24948_3334_1_535 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1103 ec24948_3334_1_1078) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1852 g a A (ec24948_3334_1_535 g) (ec24948_3334_1_661 g) ec24948_3334_1_1103 ec24948_3334_1_1078 (ec24948_3334_1_1840 g a A ec24948_3334_1_697 (ec24948_3334_1_535 g) (ec24948_3334_1_1812 g a A) (ec24948_3334_1_1940 g a A))

theorem ec24948_3334_1_1959 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) ec24948_3334_1_158 ec24948_3334_1_1214 → @Eq.{1} Real ec24948_3334_1_92 ec24948_3334_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1268 ec24948_3334_1_1214) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1915 g a A ec24948_3334_1_92 ec24948_3334_1_158 ec24948_3334_1_1268 ec24948_3334_1_1214 (ec24948_3334_1_1903 g a A ec24948_3334_1_849 ec24948_3334_1_92 (ec24948_3334_1_1892 g a A) (ec24948_3334_1_1935 g a A))

theorem ec24948_3334_1_1974 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_90 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_816) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_816 (ec24948_3334_1_90 g) (ec24948_3334_1_1887 g a A) (ec24948_3334_1_1943 g a A)

theorem ec24948_3334_1_1976 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_90 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_816) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_816 (ec24948_3334_1_90 g) (ec24948_3334_1_1887 g a A) (ec24948_3334_1_1943 g a A)

theorem ec24948_3334_1_1980 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (ec24948_3334_1_661 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_666) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_666 (ec24948_3334_1_661 g) (ec24948_3334_1_1798 g a A) (ec24948_3334_1_1953 g a A)

theorem ec24948_3334_1_1993 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_90 g))) (Nat.mul (nat_lit 65536) ec24948_3334_1_1254) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1917 g a A (ec24948_3334_1_90 g) ec24948_3334_1_1254 (nat_lit 65536) (ec24948_3334_1_1974 g a A)

theorem ec24948_3334_1_1996 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) ec24948_3334_1_92 ec24948_3334_1_1263 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_90 g) ec24948_3334_1_92) (Nat.add ec24948_3334_1_1255 ec24948_3334_1_1263) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1911 g a A (ec24948_3334_1_90 g) ec24948_3334_1_92 ec24948_3334_1_1255 ec24948_3334_1_1263 (ec24948_3334_1_1976 g a A)

theorem ec24948_3334_1_2005 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (ec24948_3334_1_1256 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_633) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_633 (ec24948_3334_1_1256 g a A) (ec24948_3334_1_1780 g a A) (ec24948_3334_1_1981 g a A)

theorem ec24948_3334_1_2009 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_322 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_801) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_801 (ec24948_3334_1_322 g a A) (ec24948_3334_1_1881 g a A) (ec24948_3334_1_1975 g a A)

theorem ec24948_3334_1_2011 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_322 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_801) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_801 (ec24948_3334_1_322 g a A) (ec24948_3334_1_1881 g a A) (ec24948_3334_1_1975 g a A)

theorem ec24948_3334_1_2013 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (ec24948_3334_1_317 g) ec24948_3334_1_1324 → @LT.lt.{0} Real Real.instLT (ec24948_3334_1_151 g) (ec24948_3334_1_317 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1262 ec24948_3334_1_1324) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1908 g a A (ec24948_3334_1_151 g) (ec24948_3334_1_317 g) ec24948_3334_1_1262 ec24948_3334_1_1324 (ec24948_3334_1_1993 g a A)

theorem ec24948_3334_1_2019 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1034 g) (Nat.add ec24948_3334_1_582 ec24948_3334_1_588) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1997 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_3334_1_1034 g) ec24948_3334_1_566 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_3334_1_1034 g) ec24948_3334_1_688 (ec24948_3334_1_90 g) ec24948_3334_1_377 ec24948_3334_1_332 (ec24948_3334_1_1033 g ec24948_3334_1_114 ec24948_3334_1_688 (ec24948_3334_1_519 g) (ec24948_3334_1_1031 g)) (ec24948_3334_1_1028 g ec24948_3334_1_13 (ec24948_3334_1_90 g) ec24948_3334_1_350 (ec24948_3334_1_1562 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec24948_3334_1_668 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec24948_3334_1_1888)))

theorem ec24948_3334_1_2026 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec24948_3334_1_208 (ec24948_3334_1_148 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_261 (ec24948_3334_1_944 g) (Nat.add ec24948_3334_1_582 ec24948_3334_1_588) ec24948_3334_1_208 (ec24948_3334_1_148 g) ec24948_3334_1_320 (Nat.mul (nat_lit 256) ec24948_3334_1_342) (ec24948_3334_1_1039 g ec24948_3334_1_138 ec24948_3334_1_262 (nat_lit 5865) (ec24948_3334_1_1028 g (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec24948_3334_1_1647 g))) (ec24948_3334_1_1042 g (ec24948_3334_1_90 g) ec24948_3334_1_342 (nat_lit 256) (ec24948_3334_1_1033 g ec24948_3334_1_13 (ec24948_3334_1_90 g) ec24948_3334_1_350 (ec24948_3334_1_1562 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec24948_3334_1_2019 g)

theorem ec24948_3334_1_2027 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add A (ec24948_3334_1_36 g a)) ec24948_3334_1_1338 → @Eq.{1} Real (ec24948_3334_1_322 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add A (ec24948_3334_1_36 g a)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1237 ec24948_3334_1_1338) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1915 g a A (ec24948_3334_1_322 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add A (ec24948_3334_1_36 g a)) ec24948_3334_1_1237 ec24948_3334_1_1338 (ec24948_3334_1_2011 g a A)

theorem ec24948_3334_1_2028 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (ec24948_3334_1_920 g) ec24948_3334_1_1091 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_322 g a A) (ec24948_3334_1_920 g)) (Nat.add ec24948_3334_1_1238 ec24948_3334_1_1091) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1911 g a A (ec24948_3334_1_322 g a A) (ec24948_3334_1_920 g) ec24948_3334_1_1238 ec24948_3334_1_1091 (ec24948_3334_1_2009 g a A)

theorem ec24948_3334_1_2034 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_994 g) (Nat.add ec24948_3334_1_416 ec24948_3334_1_483) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1002 g ec24948_3334_1_208 (ec24948_3334_1_148 g) ec24948_3334_1_416 ec24948_3334_1_483 (ec24948_3334_1_1118 g (nat_lit 5865) (ec24948_3334_1_1727 g)) (ec24948_3334_1_1010 g (ec24948_3334_1_90 g) ec24948_3334_1_439 (nat_lit 256) (ec24948_3334_1_991 g ec24948_3334_1_108 (ec24948_3334_1_90 g) (ec24948_3334_1_657 g) (ec24948_3334_1_1544 g))) (ec24948_3334_1_2026 g)

theorem ec24948_3334_1_2038 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_994 g) (Nat.mul (Nat.succ (nat_lit 49)) ec24948_3334_1_617) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1007 g ec24948_3334_1_617 Bool.true (nat_lit 49) (ec24948_3334_1_2034 g)

theorem ec24948_3334_1_2043 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_504 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_791) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_791 (ec24948_3334_1_504 g) (ec24948_3334_1_1863 g a A) (ec24948_3334_1_2010 g a A)

theorem ec24948_3334_1_2044 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_504 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_791) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_791 (ec24948_3334_1_504 g) (ec24948_3334_1_1863 g a A) (ec24948_3334_1_2010 g a A)

theorem ec24948_3334_1_2047 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_994 g) ec24948_3334_1_1116 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_994 g) (Nat.add ec24948_3334_1_654 ec24948_3334_1_1116) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_1006 g ec24948_3334_1_654 ec24948_3334_1_1116 Bool.true Bool.true (ec24948_3334_1_2038 g)

theorem ec24948_3334_1_2058 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_504 g))) ec24948_3334_1_1228 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1914 g a A (ec24948_3334_1_504 g) ec24948_3334_1_1228 (ec24948_3334_1_2043 g a A)

theorem ec24948_3334_1_2062 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (ec24948_3334_1_263 g) ec24948_3334_1_1582 → @Eq.{1} Real (ec24948_3334_1_504 g) (ec24948_3334_1_263 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1229 ec24948_3334_1_1582) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1915 g a A (ec24948_3334_1_504 g) (ec24948_3334_1_263 g) ec24948_3334_1_1229 ec24948_3334_1_1582 (ec24948_3334_1_2044 g a A)

theorem ec24948_3334_1_2070 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_752 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_571) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_571 (ec24948_3334_1_752 g) (ec24948_3334_1_1713 g a A) (ec24948_3334_1_2054 g a A)

theorem ec24948_3334_1_2072 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (ec24948_3334_1_752 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_571) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_571 (ec24948_3334_1_752 g) (ec24948_3334_1_1713 g a A) (ec24948_3334_1_2054 g a A)

theorem ec24948_3334_1_2074 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_661 g) (ec24948_3334_1_535 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1103 ec24948_3334_1_1078) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1947 g a A (ec24948_3334_1_1980 g a A)

theorem ec24948_3334_1_2075 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1103 ec24948_3334_1_1078) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2074 g a A (ec24948_3334_1_1384 g)

theorem ec24948_3334_1_2076 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (ec24948_3334_1_535 g) ec24948_3334_1_1192 → @Eq.{1} Real (ec24948_3334_1_535 g) (ec24948_3334_1_515 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1228 ec24948_3334_1_1192) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1918 g a A (ec24948_3334_1_515 g) (ec24948_3334_1_535 g) ec24948_3334_1_1228 ec24948_3334_1_1192 (ec24948_3334_1_2058 g a A)

theorem ec24948_3334_1_2080 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_90 g) ec24948_3334_1_92) (Nat.add ec24948_3334_1_1255 ec24948_3334_1_1263) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1996 g a A (ec24948_3334_1_1907 g a A ec24948_3334_1_849 ec24948_3334_1_92 (ec24948_3334_1_1892 g a A) (ec24948_3334_1_1935 g a A))

theorem ec24948_3334_1_2085 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (ec24948_3334_1_777 g) ec24948_3334_1_979 → @Eq.{1} Real (ec24948_3334_1_777 g) (ec24948_3334_1_752 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1005 ec24948_3334_1_979) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1852 g a A (ec24948_3334_1_752 g) (ec24948_3334_1_777 g) ec24948_3334_1_1005 ec24948_3334_1_979 (ec24948_3334_1_2070 g a A)

theorem ec24948_3334_1_2086 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (ec24948_3334_1_777 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_543) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_543 (ec24948_3334_1_777 g) (ec24948_3334_1_1685 g a A) (ec24948_3334_1_2071 g a A)

theorem ec24948_3334_1_2091 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1493) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1493 Bool.false (nat_lit 1638399) (ec24948_3334_1_2075 g a A)

theorem ec24948_3334_1_2102 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_1059 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_753) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_753 (ec24948_3334_1_1059 g a A) (ec24948_3334_1_1828 g a A) (ec24948_3334_1_2067 g a A)

theorem ec24948_3334_1_2106 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_1286 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_525) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_525 (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1573 g) (ec24948_3334_1_2087 g a A)

theorem ec24948_3334_1_2119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_499) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_499 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_3334_1_1545 g) (ec24948_3334_1_2108 g a A)

theorem ec24948_3334_1_2120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_499) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_499 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_3334_1_1545 g) (ec24948_3334_1_2108 g a A)

theorem ec24948_3334_1_2124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (ec24948_3334_1_1271 g a A) ec24948_3334_1_1391 → @Eq.{1} Real (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1271 g a A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_958 ec24948_3334_1_1391) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1849 g a A (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1271 g a A) ec24948_3334_1_958 ec24948_3334_1_1391 (ec24948_3334_1_2106 g a A)

theorem ec24948_3334_1_2125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_322 g a A) (ec24948_3334_1_920 g)) ec24948_3334_1_1539 → @Eq.{1} Real (ec24948_3334_1_1059 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_322 g a A) (ec24948_3334_1_920 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1210 ec24948_3334_1_1539) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1915 g a A (ec24948_3334_1_1059 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_322 g a A) (ec24948_3334_1_920 g)) ec24948_3334_1_1210 ec24948_3334_1_1539 (ec24948_3334_1_2102 g a A)

theorem ec24948_3334_1_2129 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_734) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_734 ec24948_3334_1_87 (ec24948_3334_1_1822 g a A) (ec24948_3334_1_2100 g a A)

theorem ec24948_3334_1_2133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 100000) ec24948_3334_1_943) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1847 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_3334_1_943 (nat_lit 100000) (ec24948_3334_1_2120 g a A)

theorem ec24948_3334_1_2135 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_472) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_472 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1519 g) (ec24948_3334_1_2118 g a A)

theorem ec24948_3334_1_2137 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_472) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_472 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1519 g) (ec24948_3334_1_2118 g a A)

theorem ec24948_3334_1_2144 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (ec24948_3334_1_752 g) ec24948_3334_1_1011 → @Eq.{1} Real (ec24948_3334_1_752 g) (ec24948_3334_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_968 ec24948_3334_1_1011) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1852 g a A (ec24948_3334_1_83 g) (ec24948_3334_1_752 g) ec24948_3334_1_968 ec24948_3334_1_1011 (ec24948_3334_1_2133 g a A)

theorem ec24948_3334_1_2145 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_3334_1_948 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_925 ec24948_3334_1_948) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1850 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_3334_1_925 ec24948_3334_1_948 (ec24948_3334_1_2135 g a A)

theorem ec24948_3334_1_2146 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_444) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_444 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1456 g) (ec24948_3334_1_2136 g a A)

theorem ec24948_3334_1_2148 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_444) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_444 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1456 g) (ec24948_3334_1_2136 g a A)

theorem ec24948_3334_1_2150 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_87)) ec24948_3334_1_1201 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1914 g a A ec24948_3334_1_87 ec24948_3334_1_1201 (ec24948_3334_1_2127 g a A)

theorem ec24948_3334_1_2151 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24948_3334_1_87) (Nat.mul (nat_lit 2) ec24948_3334_1_1201) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1909 g a A ec24948_3334_1_87 ec24948_3334_1_1201 (nat_lit 2) (ec24948_3334_1_2127 g a A)

theorem ec24948_3334_1_2152 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (ec24948_3334_1_1256 g a A) ec24948_3334_1_1066 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1256 g a A)) (Nat.add ec24948_3334_1_923 ec24948_3334_1_1066) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1845 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1256 g a A) ec24948_3334_1_923 ec24948_3334_1_1066 (ec24948_3334_1_2137 g a A)

theorem ec24948_3334_1_2153 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) ec24948_3334_1_527 ec24948_3334_1_932 → @Eq.{1} Real ec24948_3334_1_87 ec24948_3334_1_527 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1204 ec24948_3334_1_932) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1915 g a A ec24948_3334_1_87 ec24948_3334_1_527 ec24948_3334_1_1204 ec24948_3334_1_932 (ec24948_3334_1_2129 g a A)

theorem ec24948_3334_1_2162 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_535 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_726) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_726 (ec24948_3334_1_535 g) (ec24948_3334_1_1817 g a A) (ec24948_3334_1_2128 g a A)

theorem ec24948_3334_1_2163 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_535 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_726) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_726 (ec24948_3334_1_535 g) (ec24948_3334_1_1817 g a A) (ec24948_3334_1_2128 g a A)

theorem ec24948_3334_1_2165 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_3334_1_923 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_915 ec24948_3334_1_923) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1850 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_3334_1_915 ec24948_3334_1_923 (ec24948_3334_1_2146 g a A)

theorem ec24948_3334_1_2166 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_391) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_391 ec24948_3334_1_668 (ec24948_3334_1_1215 g) (ec24948_3334_1_2147 g a A)

theorem ec24948_3334_1_2167 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) ec24948_3334_1_668 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_391) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_391 ec24948_3334_1_668 (ec24948_3334_1_1215 g) (ec24948_3334_1_2147 g a A)

theorem ec24948_3334_1_2172 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) ec24948_3334_1_95 ec24948_3334_1_1148 → @Eq.{1} Real ec24948_3334_1_95 ec24948_3334_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1201 ec24948_3334_1_1148) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1918 g a A ec24948_3334_1_106 ec24948_3334_1_95 ec24948_3334_1_1201 ec24948_3334_1_1148 (ec24948_3334_1_2150 g a A)

theorem ec24948_3334_1_2182 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_844 → @LE.le.{0} Real Real.instLE ec24948_3334_1_668 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_894 ec24948_3334_1_844) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1850 g a A ec24948_3334_1_668 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_894 ec24948_3334_1_844 (ec24948_3334_1_2166 g a A)

theorem ec24948_3334_1_2203 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (ec24948_3334_1_661 g) ec24948_3334_1_1140 → @Eq.{1} Real (ec24948_3334_1_661 g) (ec24948_3334_1_535 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1193 ec24948_3334_1_1140) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1918 g a A (ec24948_3334_1_535 g) (ec24948_3334_1_661 g) ec24948_3334_1_1193 ec24948_3334_1_1140 (ec24948_3334_1_2162 g a A)

theorem ec24948_3334_1_2219 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_85 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_689) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_689 (ec24948_3334_1_85 g) (ec24948_3334_1_1814 g a A) (ec24948_3334_1_2161 g a A)

theorem ec24948_3334_1_2222 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_225) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_225 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_1050 g) (ec24948_3334_1_2180 g a A)

theorem ec24948_3334_1_2235 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_921 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_840 ec24948_3334_1_921) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1850 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_840 ec24948_3334_1_921 (ec24948_3334_1_2222 g a A)

theorem ec24948_3334_1_2236 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_85 g))) (Nat.mul (nat_lit 65536) ec24948_3334_1_1184) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1917 g a A (ec24948_3334_1_85 g) ec24948_3334_1_1184 (nat_lit 65536) (ec24948_3334_1_2219 g a A)

theorem ec24948_3334_1_2242 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_117) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_117 ec24948_3334_1_527 (ec24948_3334_1_660 g) (ec24948_3334_1_2231 g a A)

theorem ec24948_3334_1_2255 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_198) ec24948_3334_1_1353 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_85 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_198) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1194 ec24948_3334_1_1353) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1908 g a A (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_85 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_198) ec24948_3334_1_1194 ec24948_3334_1_1353 (ec24948_3334_1_2236 g a A)

theorem ec24948_3334_1_2259 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec24948_3334_1_527)) (Nat.mul (nat_lit 100) ec24948_3334_1_799) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1847 g a A ec24948_3334_1_527 ec24948_3334_1_799 (nat_lit 100) (ec24948_3334_1_2242 g a A)

theorem ec24948_3334_1_2271 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_138) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553600000276917964500)) (ec24948_3334_1_2257 g a A)

theorem ec24948_3334_1_2277 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) ec24948_3334_1_217 ec24948_3334_1_785 → @LT.lt.{0} Real Real.instLT ec24948_3334_1_538 ec24948_3334_1_217 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_813 ec24948_3334_1_785) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1855 g a A ec24948_3334_1_538 ec24948_3334_1_217 ec24948_3334_1_813 ec24948_3334_1_785 (ec24948_3334_1_2259 g a A)

theorem ec24948_3334_1_2283 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec24948_3334_1_138) (Nat.mul (nat_lit 70) ec24948_3334_1_771) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1860 g a A (nat_lit 70) (ec24948_3334_1_2272 g a A)

theorem ec24948_3334_1_2284 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec24948_3334_1_138)) (Nat.mul (nat_lit 10000000000) ec24948_3334_1_773) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1847 g a A ec24948_3334_1_138 ec24948_3334_1_773 (nat_lit 10000000000) (ec24948_3334_1_2271 g a A)

theorem ec24948_3334_1_2288 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_92 ec24948_3334_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1268 ec24948_3334_1_1214) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1959 g a A (ec24948_3334_1_2151 g a A)

theorem ec24948_3334_1_2289 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1268 ec24948_3334_1_1214) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2288 g a A ec24948_3334_1_209

theorem ec24948_3334_1_2301 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_3334_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add (nat_lit 0) ec24948_3334_1_771) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1855 g a A OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_3334_1_138 (nat_lit 0) ec24948_3334_1_771 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_3334_1_1843 g a A)) (ec24948_3334_1_2272 g a A)

theorem ec24948_3334_1_2302 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add (nat_lit 0) ec24948_3334_1_771) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2301 g a A OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec24948_3334_1_2303 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) ec24948_3334_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_643) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_643 ec24948_3334_1_95 (ec24948_3334_1_1769 g a A) (ec24948_3334_1_2275 g a A)

theorem ec24948_3334_1_2305 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_643) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_643 ec24948_3334_1_95 (ec24948_3334_1_1769 g a A) (ec24948_3334_1_2275 g a A)

theorem ec24948_3334_1_2308 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) ec24948_3334_1_668 ec24948_3334_1_890 → @Eq.{1} Real ec24948_3334_1_668 ec24948_3334_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_789 ec24948_3334_1_890) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1852 g a A ec24948_3334_1_219 ec24948_3334_1_668 ec24948_3334_1_789 ec24948_3334_1_890 (ec24948_3334_1_2284 g a A)

theorem ec24948_3334_1_2318 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 11258999068426239)) ec24948_3334_1_1575) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1575 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2289 g a A)

theorem ec24948_3334_1_2319 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 1638399999249944130559)) ec24948_3334_1_786) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_786 Bool.true (nat_lit 1638399999249944130559) (ec24948_3334_1_2302 g a A)

theorem ec24948_3334_1_2326 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_504 g) (ec24948_3334_1_263 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1229 ec24948_3334_1_1582) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2062 g a A (ec24948_3334_1_2080 g a A)

theorem ec24948_3334_1_2328 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_661 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_622) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_622 (ec24948_3334_1_661 g) (ec24948_3334_1_1760 g a A) (ec24948_3334_1_2304 g a A)

theorem ec24948_3334_1_2330 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_661 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_622) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_622 (ec24948_3334_1_661 g) (ec24948_3334_1_1760 g a A) (ec24948_3334_1_2304 g a A)

theorem ec24948_3334_1_2331 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1256 g a A)) (Nat.add ec24948_3334_1_923 ec24948_3334_1_1066) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2152 g a A (ec24948_3334_1_2005 g a A)

theorem ec24948_3334_1_2333 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1515 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1577 ec24948_3334_1_1515) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1577 ec24948_3334_1_1515 Bool.false Bool.false (ec24948_3334_1_2318 g a A)

theorem ec24948_3334_1_2343 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_95) ec24948_3334_1_1149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_661 g) ec24948_3334_1_95)) (Nat.add ec24948_3334_1_1139 ec24948_3334_1_1149) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1913 g a A (ec24948_3334_1_661 g) ec24948_3334_1_95 ec24948_3334_1_1139 ec24948_3334_1_1149 (ec24948_3334_1_2330 g a A)

theorem ec24948_3334_1_2346 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_93 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_604) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_604 (ec24948_3334_1_93 g) (ec24948_3334_1_1749 g a A) (ec24948_3334_1_2329 g a A)

theorem ec24948_3334_1_2358 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_777 g) (ec24948_3334_1_752 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1005 ec24948_3334_1_979) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2085 g a A (ec24948_3334_1_2086 g a A)

theorem ec24948_3334_1_2359 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1005 ec24948_3334_1_979) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2358 g a A (ec24948_3334_1_768 g)

theorem ec24948_3334_1_2372 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_576) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_576 (ec24948_3334_1_924 g) (ec24948_3334_1_1728 g a A) (ec24948_3334_1_2345 g a A)

theorem ec24948_3334_1_2375 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1371) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1371 Bool.false (nat_lit 1638399) (ec24948_3334_1_2359 g a A)

theorem ec24948_3334_1_2388 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_752 g) (ec24948_3334_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_968 ec24948_3334_1_1011) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2144 g a A (ec24948_3334_1_2072 g a A)

theorem ec24948_3334_1_2390 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_968 ec24948_3334_1_1011) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2388 g a A (ec24948_3334_1_1289 g)

theorem ec24948_3334_1_2396 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_920 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_540) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_540 (ec24948_3334_1_920 g) (ec24948_3334_1_1659 g a A) (ec24948_3334_1_2386 g a A)

theorem ec24948_3334_1_2397 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_920 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_540) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_540 (ec24948_3334_1_920 g) (ec24948_3334_1_1659 g a A) (ec24948_3334_1_2386 g a A)

theorem ec24948_3334_1_2400 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1362) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1362 Bool.false (nat_lit 1638399) (ec24948_3334_1_2390 g a A)

theorem ec24948_3334_1_2402 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_535 g) (ec24948_3334_1_515 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1228 ec24948_3334_1_1192) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2076 g a A (ec24948_3334_1_2163 g a A)

theorem ec24948_3334_1_2403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1228 ec24948_3334_1_1192) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2402 g a A (ec24948_3334_1_508 g)

theorem ec24948_3334_1_2407 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1510 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1379 ec24948_3334_1_1510) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1379 ec24948_3334_1_1510 Bool.false Bool.false (ec24948_3334_1_2400 g a A)

theorem ec24948_3334_1_2408 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 34359738368) (ec24948_3334_1_920 g))) (Nat.mul (nat_lit 34359738368) ec24948_3334_1_1092) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1917 g a A (ec24948_3334_1_920 g) ec24948_3334_1_1092 (nat_lit 34359738368) (ec24948_3334_1_2396 g a A)

theorem ec24948_3334_1_2409 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_752 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_528) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_528 (ec24948_3334_1_752 g) (ec24948_3334_1_1602 g a A) (ec24948_3334_1_2398 g a A)

theorem ec24948_3334_1_2410 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_752 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_528) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_528 (ec24948_3334_1_752 g) (ec24948_3334_1_1602 g a A) (ec24948_3334_1_2398 g a A)

theorem ec24948_3334_1_2412 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 11258999068426239)) ec24948_3334_1_1561) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1561 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2403 g a A)

theorem ec24948_3334_1_2416 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_925 ec24948_3334_1_948) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2145 g a A (ec24948_3334_1_2119 g a A)

theorem ec24948_3334_1_2417 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_925 ec24948_3334_1_948) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2416 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_size g)

theorem ec24948_3334_1_2419 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) ec24948_3334_1_138 ec24948_3334_1_919 → @LT.lt.{0} Real Real.instLT (ec24948_3334_1_926 g) ec24948_3334_1_138 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1099 ec24948_3334_1_919) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1908 g a A (ec24948_3334_1_926 g) ec24948_3334_1_138 ec24948_3334_1_1099 ec24948_3334_1_919 (ec24948_3334_1_2408 g a A)

theorem ec24948_3334_1_2420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_777 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_496) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_496 (ec24948_3334_1_777 g) (ec24948_3334_1_1521 g a A) (ec24948_3334_1_2411 g a A)

theorem ec24948_3334_1_2421 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_777 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_496) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_496 (ec24948_3334_1_777 g) (ec24948_3334_1_1521 g a A) (ec24948_3334_1_2411 g a A)

theorem ec24948_3334_1_2423 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (ec24948_3334_1_777 g) ec24948_3334_1_1062 → @Eq.{1} Real (ec24948_3334_1_777 g) (ec24948_3334_1_752 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1081 ec24948_3334_1_1062) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1918 g a A (ec24948_3334_1_752 g) (ec24948_3334_1_777 g) ec24948_3334_1_1081 ec24948_3334_1_1062 (ec24948_3334_1_2409 g a A)

theorem ec24948_3334_1_2427 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 163839999999)) ec24948_3334_1_1322) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1322 Bool.false (nat_lit 163839999999) (ec24948_3334_1_2417 g a A)

theorem ec24948_3334_1_2434 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_473) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_473 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_3334_1_1442 g a A) (ec24948_3334_1_2422 g a A)

theorem ec24948_3334_1_2435 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_473) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_473 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_3334_1_1442 g a A) (ec24948_3334_1_2422 g a A)

theorem ec24948_3334_1_2437 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_915 ec24948_3334_1_923) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2165 g a A (ec24948_3334_1_2137 g a A)

theorem ec24948_3334_1_2438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_915 ec24948_3334_1_923) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2437 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.KR_order g)

theorem ec24948_3334_1_2439 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (ec24948_3334_1_93 g) ec24948_3334_1_1128 → @LE.le.{0} Real Real.instLE (ec24948_3334_1_777 g) (ec24948_3334_1_93 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1061 ec24948_3334_1_1128) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1912 g a A (ec24948_3334_1_777 g) (ec24948_3334_1_93 g) ec24948_3334_1_1061 ec24948_3334_1_1128 (ec24948_3334_1_2420 g a A)

theorem ec24948_3334_1_2441 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1615 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1327 ec24948_3334_1_1615) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1327 ec24948_3334_1_1615 Bool.false Bool.false (ec24948_3334_1_2427 g a A)

theorem ec24948_3334_1_2444 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 163839999949)) ec24948_3334_1_1308) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1308 Bool.false (nat_lit 163839999949) (ec24948_3334_1_2438 g a A)

theorem ec24948_3334_1_2446 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 100000) ec24948_3334_1_1055) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1917 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_3334_1_1055 (nat_lit 100000) (ec24948_3334_1_2434 g a A)

theorem ec24948_3334_1_2447 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_443) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_443 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1345 g a A) (ec24948_3334_1_2436 g a A)

theorem ec24948_3334_1_2449 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_443) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_443 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_3334_1_1345 g a A) (ec24948_3334_1_2436 g a A)

theorem ec24948_3334_1_2454 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_385) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_385 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1279 g a A) (ec24948_3334_1_2448 g a A)

theorem ec24948_3334_1_2455 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_385) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_385 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_3334_1_1279 g a A) (ec24948_3334_1_2448 g a A)

theorem ec24948_3334_1_2457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (ec24948_3334_1_752 g) ec24948_3334_1_1082 → @Eq.{1} Real (ec24948_3334_1_752 g) (ec24948_3334_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1067 ec24948_3334_1_1082) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1918 g a A (ec24948_3334_1_83 g) (ec24948_3334_1_752 g) ec24948_3334_1_1067 ec24948_3334_1_1082 (ec24948_3334_1_2446 g a A)

theorem ec24948_3334_1_2458 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_3334_1_1053 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1047 ec24948_3334_1_1053) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1912 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_3334_1_1047 ec24948_3334_1_1053 (ec24948_3334_1_2447 g a A)

theorem ec24948_3334_1_2462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_840 ec24948_3334_1_921) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2235 g a A (ec24948_3334_1_2148 g a A)

theorem ec24948_3334_1_2463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_840 ec24948_3334_1_921) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2462 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g)

theorem ec24948_3334_1_2465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_668) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_344) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_344 ec24948_3334_1_668 (ec24948_3334_1_990 g a A) (ec24948_3334_1_2456 g a A)

theorem ec24948_3334_1_2467 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) ec24948_3334_1_668 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_344) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_344 ec24948_3334_1_668 (ec24948_3334_1_990 g a A) (ec24948_3334_1_2456 g a A)

theorem ec24948_3334_1_2468 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) ec24948_3334_1_198 ec24948_3334_1_931 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_198) (Nat.add ec24948_3334_1_1023 ec24948_3334_1_931) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1911 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_198 ec24948_3334_1_1023 ec24948_3334_1_931 (ec24948_3334_1_2455 g a A)

theorem ec24948_3334_1_2469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_3334_1_1040 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1020 ec24948_3334_1_1040) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1912 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_3334_1_1020 ec24948_3334_1_1040 (ec24948_3334_1_2454 g a A)

theorem ec24948_3334_1_2472 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 163839999949)) ec24948_3334_1_1273) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1273 Bool.false (nat_lit 163839999949) (ec24948_3334_1_2463 g a A)

theorem ec24948_3334_1_2479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_36 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_250) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_250 (ec24948_3334_1_36 g a) (ec24948_3334_1_858 g A) (ec24948_3334_1_2466 g a A)

theorem ec24948_3334_1_2480 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_36 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_250) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_250 (ec24948_3334_1_36 g a) (ec24948_3334_1_858 g A) (ec24948_3334_1_2466 g a A)

theorem ec24948_3334_1_2482 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_965 → @LE.le.{0} Real Real.instLE ec24948_3334_1_668 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1003 ec24948_3334_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1912 g a A ec24948_3334_1_668 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_1003 ec24948_3334_1_965 (ec24948_3334_1_2465 g a A)

theorem ec24948_3334_1_2485 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1282 ec24948_3334_1_1320) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1282 ec24948_3334_1_1320 Bool.false Bool.false (ec24948_3334_1_2472 g a A)

theorem ec24948_3334_1_2489 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_191 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_761 A) (ec24948_3334_1_2478 g a A)

theorem ec24948_3334_1_2490 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_191 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_761 A) (ec24948_3334_1_2478 g a A)

theorem ec24948_3334_1_2492 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_965 → @LE.le.{0} Real Real.instLE (ec24948_3334_1_36 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_978 ec24948_3334_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1912 g a A (ec24948_3334_1_36 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_978 ec24948_3334_1_965 (ec24948_3334_1_2480 g a A)

theorem ec24948_3334_1_2495 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_322 g a A) (ec24948_3334_1_920 g)) (Nat.add ec24948_3334_1_1238 ec24948_3334_1_1091) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2028 g a A (ec24948_3334_1_2397 g a A)

theorem ec24948_3334_1_2497 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_122) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_122 A ec24948_3334_1_679 (ec24948_3334_1_2491 g a A)

theorem ec24948_3334_1_2498 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) A (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_122) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_122 A ec24948_3334_1_679 (ec24948_3334_1_2491 g a A)

theorem ec24948_3334_1_2499 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) ec24948_3334_1_198 ec24948_3334_1_931 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_198) (Nat.add ec24948_3334_1_965 ec24948_3334_1_931) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1911 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_198 ec24948_3334_1_965 ec24948_3334_1_931 (ec24948_3334_1_2489 g a A)

theorem ec24948_3334_1_2500 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_1023 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_960 ec24948_3334_1_1023) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1912 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_960 ec24948_3334_1_1023 (ec24948_3334_1_2490 g a A)

theorem ec24948_3334_1_2501 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1469 ec24948_3334_1_1057) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2470 g a A (ec24948_3334_1_1939 g)

theorem ec24948_3334_1_2503 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_1286 g a A) (ec24948_3334_1_1271 g a A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_958 ec24948_3334_1_1391) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2124 g a A (ec24948_3334_1_2331 g a A)

theorem ec24948_3334_1_2504 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_958 ec24948_3334_1_1391) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2503 g a A (ec24948_3334_1_1269 g a A)

theorem ec24948_3334_1_2508 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_527) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_45) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_45 ec24948_3334_1_527 ec24948_3334_1_313 (ec24948_3334_1_2496 g a A)

theorem ec24948_3334_1_2510 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1592) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1876 g a A ec24948_3334_1_1592 Bool.false (nat_lit 1638399) (ec24948_3334_1_2501 g a A)

theorem ec24948_3334_1_2511 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_668 ec24948_3334_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_789 ec24948_3334_1_890) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2308 g a A (ec24948_3334_1_2167 g a A)

theorem ec24948_3334_1_2512 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_965 → @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_942 ec24948_3334_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1912 g a A A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_942 ec24948_3334_1_965 (ec24948_3334_1_2497 g a A)

theorem ec24948_3334_1_2513 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (ec24948_3334_1_36 g a) ec24948_3334_1_983 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add A (ec24948_3334_1_36 g a)) (Nat.add ec24948_3334_1_945 ec24948_3334_1_983) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1911 g a A A (ec24948_3334_1_36 g a) ec24948_3334_1_945 ec24948_3334_1_983 (ec24948_3334_1_2498 g a A)

theorem ec24948_3334_1_2514 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_789 ec24948_3334_1_890) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2511 g a A ec24948_3334_1_1043

theorem ec24948_3334_1_2515 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 49)) ec24948_3334_1_1563) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1563 Bool.false (nat_lit 49) (ec24948_3334_1_2504 g a A)

theorem ec24948_3334_1_2516 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_95 ec24948_3334_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1201 ec24948_3334_1_1148) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2172 g a A (ec24948_3334_1_2303 g a A)

theorem ec24948_3334_1_2517 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1201 ec24948_3334_1_1148) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2516 g a A ec24948_3334_1_34

theorem ec24948_3334_1_2518 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 163839999924)) ec24948_3334_1_1226) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1226 Bool.false (nat_lit 163839999924) (ec24948_3334_1_2514 g a A)

theorem ec24948_3334_1_2523 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) ec24948_3334_1_1572 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1869 g a A) (Nat.add ec24948_3334_1_1596 ec24948_3334_1_1572) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1873 g a A ec24948_3334_1_1596 ec24948_3334_1_1572 Bool.false Bool.true (ec24948_3334_1_2510 g a A)

theorem ec24948_3334_1_2525 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec24948_3334_1_527)) (Nat.mul (nat_lit 100) ec24948_3334_1_927) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1917 g a A ec24948_3334_1_527 ec24948_3334_1_927 (nat_lit 100) (ec24948_3334_1_2508 g a A)

theorem ec24948_3334_1_2527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1660 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1567 ec24948_3334_1_1660) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1567 ec24948_3334_1_1660 Bool.false Bool.false (ec24948_3334_1_2515 g a A)

theorem ec24948_3334_1_2529 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 11258999068426239)) ec24948_3334_1_1546) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1546 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2517 g a A)

theorem ec24948_3334_1_2531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1398 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1247 ec24948_3334_1_1398) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1247 ec24948_3334_1_1398 Bool.false Bool.false (ec24948_3334_1_2518 g a A)

theorem ec24948_3334_1_2537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) ec24948_3334_1_217 ec24948_3334_1_928 → @LT.lt.{0} Real Real.instLT ec24948_3334_1_538 ec24948_3334_1_217 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_947 ec24948_3334_1_928) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1908 g a A ec24948_3334_1_538 ec24948_3334_1_217 ec24948_3334_1_947 ec24948_3334_1_928 (ec24948_3334_1_2525 g a A)

theorem ec24948_3334_1_2539 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_661 g) (ec24948_3334_1_535 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1193 ec24948_3334_1_1140) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2203 g a A (ec24948_3334_1_2328 g a A)

theorem ec24948_3334_1_2540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1193 ec24948_3334_1_1140) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2539 g a A (ec24948_3334_1_1384 g)

theorem ec24948_3334_1_2541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1568 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1551 ec24948_3334_1_1568) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1551 ec24948_3334_1_1568 Bool.false Bool.false (ec24948_3334_1_2529 g a A)

theorem ec24948_3334_1_2548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1379 ec24948_3334_1_1510) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2407 g a A (ec24948_3334_1_2091 g a A)

theorem ec24948_3334_1_2549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 11258999068426239)) ec24948_3334_1_1537) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1537 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2540 g a A)

theorem ec24948_3334_1_2551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT ec24948_3334_1_538 ec24948_3334_1_217 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_813 ec24948_3334_1_785) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2277 g a A (ec24948_3334_1_2283 g a A)

theorem ec24948_3334_1_2552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_813 ec24948_3334_1_785) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2551 g a A OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec24948_3334_1_2557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 49151)) ec24948_3334_1_1202) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1202 Bool.true (nat_lit 49151) (ec24948_3334_1_2552 g a A)

theorem ec24948_3334_1_2560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_811 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1216 ec24948_3334_1_811) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1216 ec24948_3334_1_811 Bool.true Bool.true (ec24948_3334_1_2557 g a A)

theorem ec24948_3334_1_2569 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_661 g) ec24948_3334_1_95)) (Nat.add ec24948_3334_1_1139 ec24948_3334_1_1149) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2343 g a A (ec24948_3334_1_2305 g a A)

theorem ec24948_3334_1_2573 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (ec24948_3334_1_924 g) ec24948_3334_1_1108 → @Eq.{1} Real (ec24948_3334_1_924 g) (ec24948_3334_1_713 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1529 ec24948_3334_1_1108) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1918 g a A (ec24948_3334_1_713 g) (ec24948_3334_1_924 g) ec24948_3334_1_1529 ec24948_3334_1_1108 (ec24948_3334_1_2569 g a A)

theorem ec24948_3334_1_2580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_1059 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_322 g a A) (ec24948_3334_1_920 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1210 ec24948_3334_1_1539) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2125 g a A (ec24948_3334_1_2495 g a A)

theorem ec24948_3334_1_2581 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1210 ec24948_3334_1_1539) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2580 g a A (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec24948_3334_1_322 g a A) (ec24948_3334_1_908 g))

theorem ec24948_3334_1_2583 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 171798691839)) ec24948_3334_1_1646) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1646 Bool.false (nat_lit 171798691839) (ec24948_3334_1_2581 g a A)

theorem ec24948_3334_1_2584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1607 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1651 ec24948_3334_1_1607) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1651 ec24948_3334_1_1607 Bool.false Bool.false (ec24948_3334_1_2583 g a A)

theorem ec24948_3334_1_2585 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_87 ec24948_3334_1_527 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1204 ec24948_3334_1_932) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2153 g a A (ec24948_3334_1_2507 g a A)

theorem ec24948_3334_1_2586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1204 ec24948_3334_1_932) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2585 g a A (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec24948_3334_1_2588 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 45035996273704959)) ec24948_3334_1_1488) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1488 Bool.false (nat_lit 45035996273704959) (ec24948_3334_1_2586 g a A)

theorem ec24948_3334_1_2589 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (ec24948_3334_1_777 g) (ec24948_3334_1_93 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1061 ec24948_3334_1_1128) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2439 g a A (ec24948_3334_1_2346 g a A)

theorem ec24948_3334_1_2590 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1061 ec24948_3334_1_1128) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2589 g a A (ec24948_3334_1_1178 g)

theorem ec24948_3334_1_2591 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1511 ec24948_3334_1_1739) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1511 ec24948_3334_1_1739 Bool.false Bool.false (ec24948_3334_1_2588 g a A)

theorem ec24948_3334_1_2592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 11258999068426239)) ec24948_3334_1_1504) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1504 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2590 g a A)

theorem ec24948_3334_1_2605 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_777 g) (ec24948_3334_1_752 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1081 ec24948_3334_1_1062) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2423 g a A (ec24948_3334_1_2421 g a A)

theorem ec24948_3334_1_2606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1081 ec24948_3334_1_1062) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2605 g a A (ec24948_3334_1_768 g)

theorem ec24948_3334_1_2610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 11258999068426239)) ec24948_3334_1_1470) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1470 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2606 g a A)

theorem ec24948_3334_1_2612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_752 g) (ec24948_3334_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1067 ec24948_3334_1_1082) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2457 g a A (ec24948_3334_1_2410 g a A)

theorem ec24948_3334_1_2613 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1067 ec24948_3334_1_1082) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2612 g a A (ec24948_3334_1_1289 g)

theorem ec24948_3334_1_2615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 11258999068426239)) ec24948_3334_1_1471) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1471 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2613 g a A)

theorem ec24948_3334_1_2616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1047 ec24948_3334_1_1053) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2458 g a A (ec24948_3334_1_2435 g a A)

theorem ec24948_3334_1_2617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1047 ec24948_3334_1_1053) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2616 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_size g)

theorem ec24948_3334_1_2618 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1542 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1478 ec24948_3334_1_1542) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1478 ec24948_3334_1_1542 Bool.false Bool.false (ec24948_3334_1_2615 g a A)

theorem ec24948_3334_1_2620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1247 ec24948_3334_1_1398) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2531 g a A (ec24948_3334_1_2375 g a A)

theorem ec24948_3334_1_2621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 1125899906842623999999)) ec24948_3334_1_1439) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1439 Bool.false (nat_lit 1125899906842623999999) (ec24948_3334_1_2617 g a A)

theorem ec24948_3334_1_2622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1216 ec24948_3334_1_811) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2560 g a A (ec24948_3334_1_2319 g a A)

theorem ec24948_3334_1_2624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1020 ec24948_3334_1_1040) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2469 g a A (ec24948_3334_1_2449 g a A)

theorem ec24948_3334_1_2625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1020 ec24948_3334_1_1040) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2624 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.KR_order g)

theorem ec24948_3334_1_2626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1686 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1463 ec24948_3334_1_1686) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1463 ec24948_3334_1_1686 Bool.true Bool.false (ec24948_3334_1_2622 g a A)

theorem ec24948_3334_1_2629 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1282 ec24948_3334_1_1320) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2485 g a A (ec24948_3334_1_2444 g a A)

theorem ec24948_3334_1_2630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 1125899906842623999999)) ec24948_3334_1_1419) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1419 Bool.false (nat_lit 1125899906842623999999) (ec24948_3334_1_2625 g a A)

theorem ec24948_3334_1_2635 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1449 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1434 ec24948_3334_1_1449) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1434 ec24948_3334_1_1449 Bool.false Bool.false (ec24948_3334_1_2630 g a A)

theorem ec24948_3334_1_2640 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1551 ec24948_3334_1_1568) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2541 g a A (ec24948_3334_1_2412 g a A)

theorem ec24948_3334_1_2644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_960 ec24948_3334_1_1023) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2500 g a A (ec24948_3334_1_2455 g a A)

theorem ec24948_3334_1_2645 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_960 ec24948_3334_1_1023) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2644 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g)

theorem ec24948_3334_1_2647 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 1125899906670825308159)) ec24948_3334_1_1374) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1374 Bool.false (nat_lit 1125899906670825308159) (ec24948_3334_1_2645 g a A)

theorem ec24948_3334_1_2648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE ec24948_3334_1_668 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1003 ec24948_3334_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2482 g a A (ec24948_3334_1_2489 g a A)

theorem ec24948_3334_1_2649 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1003 ec24948_3334_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2648 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec24948_3334_1_2651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (ec24948_3334_1_36 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_978 ec24948_3334_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2492 g a A (ec24948_3334_1_2489 g a A)

theorem ec24948_3334_1_2652 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_978 ec24948_3334_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2651 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate_le g a)

theorem ec24948_3334_1_2653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 1125899906155429232639)) ec24948_3334_1_1361) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1361 Bool.false (nat_lit 1125899906155429232639) (ec24948_3334_1_2649 g a A)

theorem ec24948_3334_1_2654 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_924 g) (ec24948_3334_1_713 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1529 ec24948_3334_1_1108) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2573 g a A (ec24948_3334_1_2372 g a A)

theorem ec24948_3334_1_2655 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add A (ec24948_3334_1_36 g a)) (Nat.add ec24948_3334_1_945 ec24948_3334_1_983) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2513 g a A (ec24948_3334_1_2479 g a A)

theorem ec24948_3334_1_2656 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 171798691839)) ec24948_3334_1_1354) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1354 Bool.false (nat_lit 171798691839) (ec24948_3334_1_2652 g a A)

theorem ec24948_3334_1_2657 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1393 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1377 ec24948_3334_1_1393) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1377 ec24948_3334_1_1393 Bool.false Bool.false (ec24948_3334_1_2653 g a A)

theorem ec24948_3334_1_2660 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_942 ec24948_3334_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2512 g a A (ec24948_3334_1_2489 g a A)

theorem ec24948_3334_1_2661 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_942 ec24948_3334_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_2660 g a A hAC

theorem ec24948_3334_1_2666 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 171798691839)) ec24948_3334_1_1329) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1329 Bool.false (nat_lit 171798691839) (ec24948_3334_1_2661 g a A hAC)

theorem ec24948_3334_1_2669 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1364 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1343 ec24948_3334_1_1364) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1343 ec24948_3334_1_1364 Bool.false Bool.false (ec24948_3334_1_2666 g a A hAC)

theorem ec24948_3334_1_2675 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1577 ec24948_3334_1_1515) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2333 g a A (ec24948_3334_1_2592 g a A)

theorem ec24948_3334_1_2678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1567 ec24948_3334_1_1660) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2527 g a A (ec24948_3334_1_2548 g a A)

theorem ec24948_3334_1_2680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1751 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1694 ec24948_3334_1_1751) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1694 ec24948_3334_1_1751 Bool.false Bool.true (ec24948_3334_1_2675 g a A)

theorem ec24948_3334_1_2682 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_322 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add A (ec24948_3334_1_36 g a)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1237 ec24948_3334_1_1338) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2027 g a A (ec24948_3334_1_2655 g a A)

theorem ec24948_3334_1_2683 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1237 ec24948_3334_1_1338) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2682 g a A (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule A (ec24948_3334_1_36 g a))

theorem ec24948_3334_1_2686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 171798691839)) ec24948_3334_1_1603) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1603 Bool.false (nat_lit 171798691839) (ec24948_3334_1_2683 g a A)

theorem ec24948_3334_1_2695 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1327 ec24948_3334_1_1615) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2441 g a A (ec24948_3334_1_2620 g a A)

theorem ec24948_3334_1_2697 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1731 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1691 ec24948_3334_1_1731) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1691 ec24948_3334_1_1731 Bool.false Bool.false (ec24948_3334_1_2695 g a A)

theorem ec24948_3334_1_2703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1478 ec24948_3334_1_1542) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2618 g a A (ec24948_3334_1_2549 g a A)

theorem ec24948_3334_1_2705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1701 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1684 ec24948_3334_1_1701) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1684 ec24948_3334_1_1701 Bool.false Bool.false (ec24948_3334_1_2703 g a A)

theorem ec24948_3334_1_2712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1434 ec24948_3334_1_1449) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2635 g a A (ec24948_3334_1_2621 g a A)

theorem ec24948_3334_1_2713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1648 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1654 ec24948_3334_1_1648) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1654 ec24948_3334_1_1648 Bool.false Bool.false (ec24948_3334_1_2712 g a A)

theorem ec24948_3334_1_2715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1651 ec24948_3334_1_1607) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2584 g a A (ec24948_3334_1_2686 g a A)

theorem ec24948_3334_1_2717 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1377 ec24948_3334_1_1393) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2657 g a A (ec24948_3334_1_2647 g a A)

theorem ec24948_3334_1_2720 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1343 ec24948_3334_1_1364) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_2669 g a A hAC (ec24948_3334_1_2656 g a A)

theorem ec24948_3334_1_2721 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1640 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1634 ec24948_3334_1_1640) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1634 ec24948_3334_1_1640 Bool.false Bool.false (ec24948_3334_1_2720 g a A hAC)

theorem ec24948_3334_1_2735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1684 ec24948_3334_1_1701) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2705 g a A (ec24948_3334_1_2640 g a A)

theorem ec24948_3334_1_2736 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1691 ec24948_3334_1_1731) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2697 g a A (ec24948_3334_1_2678 g a A)

theorem ec24948_3334_1_2737 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1511 ec24948_3334_1_1739) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2591 g a A (ec24948_3334_1_2715 g a A)

theorem ec24948_3334_1_2738 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) ec24948_3334_1_1808 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1773 ec24948_3334_1_1808) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A ec24948_3334_1_1773 ec24948_3334_1_1808 Bool.false Bool.true (ec24948_3334_1_2737 g a A)

theorem ec24948_3334_1_2747 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1634 ec24948_3334_1_1640) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (hAC : @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) ↦ ec24948_3334_1_2721 g a A hAC (ec24948_3334_1_2717 g a A)

theorem ec24948_3334_1_2760 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A

theorem ec24948_3334_1_2762 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1910 g a A

theorem ec24948_3334_1_2765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A

theorem ec24948_3334_1_2768 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_980 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_2761 g a A)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec24948_3334_1_980 g) (ec24948_3334_1_2761 g a A) (ec24948_3334_1_2767 g a A h) (ec24948_3334_1_1938 g)

theorem ec24948_3334_1_2769 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_3334_1_2761 g a A) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_3334_1_980 g) (ec24948_3334_1_2761 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_3334_1_980 g) (ec24948_3334_1_1938 g)) (ec24948_3334_1_2767 g a A h)

theorem ec24948_3334_1_2770 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_2761 g a A))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_2761 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_3334_1_1286 g a A) (ec24948_3334_1_980 g))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec24948_3334_1_2761 g a A)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_3334_1_2761 g a A) (ec24948_3334_1_2769 g a A h))

@[reducible] noncomputable def ec24948_5067_1_169 :
    Nat :=
  ec24948_5067_1_96 ec24948_5067_1_36

@[reducible] noncomputable def ec24948_5067_1_358 :
    Nat :=
  ec24948_5067_1_238 ec24948_5067_1_252

@[reducible] noncomputable def ec24948_5067_1_359 :
    Nat :=
  Nat.add ec24948_5067_1_228 ec24948_5067_1_250

@[reducible] noncomputable def ec24948_5067_1_379 :
    Nat :=
  ec24948_5067_1_40 ec24948_5067_1_359

theorem ec24948_5067_1_556 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 ec24948_5067_1_536 ec24948_5067_1_109 ec24948_5067_1_536 :=
  ec24948_5067_1_159 ec24948_5067_1_536

theorem ec24948_5067_1_560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 (ec24948_5067_1_535 g) ec24948_5067_1_109 (ec24948_5067_1_535 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_159 (ec24948_5067_1_535 g)

theorem ec24948_5067_1_687 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 (ec24948_5067_1_535 g) ec24948_5067_1_82 (ec24948_5067_1_337 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_557 g ec24948_5067_1_82 ec24948_5067_1_428 (ec24948_5067_1_337 g) (ec24948_5067_1_560 g)

theorem ec24948_5067_1_688 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 ec24948_5067_1_536 ec24948_5067_1_82 ec24948_5067_1_339 :=
  ec24948_5067_1_565 ec24948_5067_1_82 ec24948_5067_1_428 ec24948_5067_1_339 ec24948_5067_1_556

theorem ec24948_5067_1_699 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 (ec24948_5067_1_535 g) ec24948_5067_1_28 ec24948_5067_1_189 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_557 g ec24948_5067_1_28 (ec24948_5067_1_60 g) ec24948_5067_1_189 (ec24948_5067_1_687 g)

theorem ec24948_5067_1_700 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec24948_5067_1_109 ec24948_5067_1_536 ec24948_5067_1_28 ec24948_5067_1_189 :=
  ec24948_5067_1_565 ec24948_5067_1_28 ec24948_5067_1_58 ec24948_5067_1_189 ec24948_5067_1_688

theorem ec24948_5067_1_739 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec24948_5067_1_555 (Nat.add ec24948_5067_1_358 ec24948_5067_1_379) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_5067_1_555 ec24948_5067_1_358 ec24948_5067_1_379 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec24948_5067_1_555 ec24948_5067_1_118 ec24948_5067_1_86 ec24948_5067_1_227 ec24948_5067_1_252 (ec24948_5067_1_570 ec24948_5067_1_88 ec24948_5067_1_177 (nat_lit 2125) (ec24948_5067_1_562 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec24948_5067_1_700)) (ec24948_5067_1_569 ec24948_5067_1_58 ec24948_5067_1_230 (nat_lit 64) (ec24948_5067_1_561 ec24948_5067_1_28 ec24948_5067_1_58 ec24948_5067_1_189 ec24948_5067_1_688)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 11572) ec24948_5067_1_152 ec24948_5067_1_460 (Nat.add ec24948_5067_1_404 ec24948_5067_1_595) ec24948_5067_1_118 ec24948_5067_1_86 (Nat.mul (nat_lit 2125) ec24948_5067_1_218) (Nat.mul (nat_lit 64) ec24948_5067_1_277) (ec24948_5067_1_502 ec24948_5067_1_88 ec24948_5067_1_218 (nat_lit 2125) (ec24948_5067_1_496 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec24948_5067_1_701)) (ec24948_5067_1_511 ec24948_5067_1_58 ec24948_5067_1_277 (nat_lit 64) (ec24948_5067_1_490 ec24948_5067_1_47 ec24948_5067_1_58 ec24948_5067_1_211 ec24948_5067_1_693)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec24948_5067_1_509 ec24948_5067_1_404 ec24948_5067_1_595 Bool.false Bool.false (ec24948_5067_1_506 ec24948_5067_1_384 Bool.false (nat_lit 639) (ec24948_5067_1_507 ec24948_5067_1_88 ec24948_5067_1_56 ec24948_5067_1_195 ec24948_5067_1_317 ec24948_5067_1_716 (ec24948_5067_1_496 ec24948_5067_1_110 ec24948_5067_1_56 ec24948_5067_1_399 ec24948_5067_1_485) ec24948_5067_1_641)) (ec24948_5067_1_509 ec24948_5067_1_395 ec24948_5067_1_479 Bool.false Bool.false (ec24948_5067_1_507 ec24948_5067_1_135 ec24948_5067_1_90 ec24948_5067_1_272 ec24948_5067_1_308 (ec24948_5067_1_511 ec24948_5067_1_88 ec24948_5067_1_195 (nat_lit 1485) ec24948_5067_1_716) (ec24948_5067_1_502 ec24948_5067_1_51 ec24948_5067_1_304 (nat_lit 64) (ec24948_5067_1_496 ec24948_5067_1_76 ec24948_5067_1_51 ec24948_5067_1_338 ec24948_5067_1_665)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 17512) ec24948_5067_1_107 ec24948_5067_1_397 (Nat.add ec24948_5067_1_392 ec24948_5067_1_391) ec24948_5067_1_135 ec24948_5067_1_90 (Nat.mul (nat_lit 1485) ec24948_5067_1_158) (Nat.mul (nat_lit 64) ec24948_5067_1_209) (ec24948_5067_1_451 ec24948_5067_1_88 ec24948_5067_1_158 (nat_lit 1485) (ec24948_5067_1_439 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec24948_5067_1_673)) (ec24948_5067_1_449 ec24948_5067_1_51 ec24948_5067_1_209 (nat_lit 64) (ec24948_5067_1_447 ec24948_5067_1_3 ec24948_5067_1_51 ec24948_5067_1_206 ec24948_5067_1_635)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_5067_1_438 ec24948_5067_1_392 ec24948_5067_1_391 Bool.false Bool.false (ec24948_5067_1_450 ec24948_5067_1_371 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec24948_5067_1_438 ec24948_5067_1_127 ec24948_5067_1_89 ec24948_5067_1_220 ec24948_5067_1_301 (ec24948_5067_1_449 ec24948_5067_1_88 ec24948_5067_1_174 (nat_lit 297) (ec24948_5067_1_447 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec24948_5067_1_673)) (ec24948_5067_1_451 ec24948_5067_1_50 ec24948_5067_1_262 (nat_lit 128) (ec24948_5067_1_439 ec24948_5067_1_77 ec24948_5067_1_50 ec24948_5067_1_336 ec24948_5067_1_436)) ec24948_5067_1_736)) (ec24948_5067_1_450 ec24948_5067_1_373 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_5067_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_5067_1_50) ec24948_5067_1_51 ec24948_5067_1_302 ec24948_5067_1_197 (ec24948_5067_1_449 ec24948_5067_1_50 ec24948_5067_1_251 (nat_lit 10) (ec24948_5067_1_447 ec24948_5067_1_77 ec24948_5067_1_50 ec24948_5067_1_336 ec24948_5067_1_436)) (ec24948_5067_1_439 ec24948_5067_1_3 ec24948_5067_1_51 ec24948_5067_1_206 ec24948_5067_1_635) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))))) (ec24948_5067_1_506 ec24948_5067_1_474 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_5067_1_501 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24948_5067_1_87 ec24948_5067_1_51) ec24948_5067_1_58 ec24948_5067_1_415 ec24948_5067_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec24948_5067_1_501 ec24948_5067_1_87 ec24948_5067_1_51 ec24948_5067_1_327 ec24948_5067_1_288 (ec24948_5067_1_511 ec24948_5067_1_56 ec24948_5067_1_313 (nat_lit 10) (ec24948_5067_1_490 ec24948_5067_1_110 ec24948_5067_1_56 ec24948_5067_1_399 ec24948_5067_1_485)) (ec24948_5067_1_490 ec24948_5067_1_76 ec24948_5067_1_51 ec24948_5067_1_338 ec24948_5067_1_665)) (ec24948_5067_1_496 ec24948_5067_1_47 ec24948_5067_1_58 ec24948_5067_1_211 ec24948_5067_1_693) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_5067_1_555 ec24948_5067_1_359 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_5067_1_555 ec24948_5067_1_58 ec24948_5067_1_428 ec24948_5067_1_228 ec24948_5067_1_250 (ec24948_5067_1_562 ec24948_5067_1_28 ec24948_5067_1_58 ec24948_5067_1_189 ec24948_5067_1_688) (ec24948_5067_1_561 ec24948_5067_1_82 ec24948_5067_1_428 ec24948_5067_1_339 ec24948_5067_1_556) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec24948_5067_1_423 Bool.false (nat_lit 10000000000) (nat_lit 1) ec24948_5067_1_385)))

theorem ec24948_5067_1_741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) (Nat.add ec24948_5067_1_421 ec24948_5067_1_472) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_587 g ec24948_5067_1_421 ec24948_5067_1_472 Bool.false Bool.false (ec24948_5067_1_590 g ec24948_5067_1_411 Bool.false (nat_lit 63) (ec24948_5067_1_586 g ec24948_5067_1_119 ec24948_5067_1_91 ec24948_5067_1_291 ec24948_5067_1_319 (ec24948_5067_1_629 g (nat_lit 425) (ec24948_5067_1_724 g)) (ec24948_5067_1_584 g ec24948_5067_1_62 ec24948_5067_1_295 (nat_lit 128) (ec24948_5067_1_580 g ec24948_5067_1_64 ec24948_5067_1_62 (ec24948_5067_1_466 g) (ec24948_5067_1_692 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3236) ec24948_5067_1_167 ec24948_5067_1_458 (Nat.add ec24948_5067_1_407 ec24948_5067_1_596) ec24948_5067_1_119 ec24948_5067_1_91 (Nat.mul (nat_lit 425) ec24948_5067_1_208) (Nat.mul (nat_lit 128) ec24948_5067_1_273) (ec24948_5067_1_512 ec24948_5067_1_88 ec24948_5067_1_208 (nat_lit 425) (ec24948_5067_1_483 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec24948_5067_1_702)) (ec24948_5067_1_504 ec24948_5067_1_62 ec24948_5067_1_273 (nat_lit 128) (ec24948_5067_1_487 ec24948_5067_1_17 ec24948_5067_1_62 ec24948_5067_1_191 ec24948_5067_1_694)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec24948_5067_1_503 ec24948_5067_1_407 ec24948_5067_1_596 Bool.false Bool.false (ec24948_5067_1_505 ec24948_5067_1_386 Bool.false (nat_lit 127) (ec24948_5067_1_508 ec24948_5067_1_88 ec24948_5067_1_56 ec24948_5067_1_194 ec24948_5067_1_316 ec24948_5067_1_717 (ec24948_5067_1_483 ec24948_5067_1_99 ec24948_5067_1_56 ec24948_5067_1_398 ec24948_5067_1_497) ec24948_5067_1_641)) (ec24948_5067_1_503 ec24948_5067_1_396 ec24948_5067_1_478 Bool.false Bool.false (ec24948_5067_1_508 ec24948_5067_1_127 ec24948_5067_1_89 ec24948_5067_1_270 ec24948_5067_1_324 (ec24948_5067_1_504 ec24948_5067_1_88 ec24948_5067_1_194 (nat_lit 297) ec24948_5067_1_717) (ec24948_5067_1_512 ec24948_5067_1_50 ec24948_5067_1_297 (nat_lit 128) (ec24948_5067_1_483 ec24948_5067_1_73 ec24948_5067_1_50 ec24948_5067_1_343 ec24948_5067_1_666)) ec24948_5067_1_736) (ec24948_5067_1_505 ec24948_5067_1_475 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_5067_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24948_5067_1_94 ec24948_5067_1_50) ec24948_5067_1_62 ec24948_5067_1_418 ec24948_5067_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec24948_5067_1_488 ec24948_5067_1_94 ec24948_5067_1_50 ec24948_5067_1_330 ec24948_5067_1_296 (ec24948_5067_1_504 ec24948_5067_1_56 ec24948_5067_1_315 (nat_lit 1) (ec24948_5067_1_487 ec24948_5067_1_99 ec24948_5067_1_56 ec24948_5067_1_398 ec24948_5067_1_497)) (ec24948_5067_1_487 ec24948_5067_1_73 ec24948_5067_1_50 ec24948_5067_1_343 ec24948_5067_1_666)) (ec24948_5067_1_483 ec24948_5067_1_17 ec24948_5067_1_62 ec24948_5067_1_191 ec24948_5067_1_694) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))))))))) (ec24948_5067_1_590 g ec24948_5067_1_462 Bool.false (nat_lit 8191) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_5067_1_581 g) (ec24948_5067_1_72 g ec24948_5067_1_62) (ec24948_5067_1_390 g) ec24948_5067_1_410 ec24948_5067_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_5067_1_581 g) (ec24948_5067_1_60 g) ec24948_5067_1_62 ec24948_5067_1_325 ec24948_5067_1_298 (ec24948_5067_1_579 g ec24948_5067_1_103 (ec24948_5067_1_60 g) (ec24948_5067_1_515 g) (ec24948_5067_1_582 g)) (ec24948_5067_1_579 g ec24948_5067_1_64 ec24948_5067_1_62 (ec24948_5067_1_466 g) (ec24948_5067_1_692 g))) (ec24948_5067_1_580 g (nat_lit 1) (ec24948_5067_1_390 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1295104)) (ec24948_5067_1_723 g)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24948_5067_1_381 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 10) (nat_lit 1) (ec24948_5067_1_368 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec24948_5067_1_735 g))))

theorem ec24948_5067_1_742 :
    @LE.le.{0} Real Real.instLE ec24948_5067_1_118 ec24948_5067_1_434 :=
  ec24948_5067_1_162 ec24948_5067_1_536 (Nat.add ec24948_5067_1_358 ec24948_5067_1_379) ec24948_5067_1_118 ec24948_5067_1_434 ec24948_5067_1_202 (Nat.mul (nat_lit 64) ec24948_5067_1_254) (ec24948_5067_1_569 ec24948_5067_1_88 ec24948_5067_1_161 (nat_lit 2125) (ec24948_5067_1_561 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec24948_5067_1_700)) (ec24948_5067_1_570 ec24948_5067_1_428 ec24948_5067_1_254 (nat_lit 64) (ec24948_5067_1_562 ec24948_5067_1_82 ec24948_5067_1_428 ec24948_5067_1_339 ec24948_5067_1_556)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec24948_5067_1_739

theorem ec24948_5067_1_744 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_563 g) (Nat.add ec24948_5067_1_227 ec24948_5067_1_285) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_566 g ec24948_5067_1_118 ec24948_5067_1_434 ec24948_5067_1_227 ec24948_5067_1_285 (ec24948_5067_1_567 g ec24948_5067_1_88 ec24948_5067_1_177 (nat_lit 2125) (ec24948_5067_1_559 g (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec24948_5067_1_699 g))) (ec24948_5067_1_568 g ec24948_5067_1_428 ec24948_5067_1_250 (nat_lit 64) (ec24948_5067_1_558 g ec24948_5067_1_82 ec24948_5067_1_428 (ec24948_5067_1_337 g) (ec24948_5067_1_560 g))) ec24948_5067_1_742

theorem ec24948_5067_1_745 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_563 g) ec24948_5067_1_380 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_563 g) (Nat.add ec24948_5067_1_369 ec24948_5067_1_380) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5067_1_563 g) ec24948_5067_1_369 ec24948_5067_1_380 Bool.false Bool.false (ec24948_5067_1_744 g)

theorem ec24948_5067_1_748 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_563 g) (Nat.add ec24948_5067_1_369 ec24948_5067_1_380) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_745 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5067_1_563 g) ec24948_5067_1_362 Bool.false (nat_lit 63) (ec24948_5067_1_566 g ec24948_5067_1_428 (ec24948_5067_1_60 g) ec24948_5067_1_254 ec24948_5067_1_230 (ec24948_5067_1_559 g ec24948_5067_1_82 ec24948_5067_1_428 (ec24948_5067_1_337 g) (ec24948_5067_1_560 g)) (ec24948_5067_1_558 g ec24948_5067_1_28 (ec24948_5067_1_60 g) ec24948_5067_1_189 (ec24948_5067_1_687 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec24948_5067_1_423 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec24948_5067_1_734)))

theorem ec24948_5067_1_749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec24948_5067_1_118 (ec24948_5067_1_85 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_162 (ec24948_5067_1_535 g) (Nat.add ec24948_5067_1_369 ec24948_5067_1_380) ec24948_5067_1_118 (ec24948_5067_1_85 g) ec24948_5067_1_202 (Nat.mul (nat_lit 64) ec24948_5067_1_228) (ec24948_5067_1_568 g ec24948_5067_1_88 ec24948_5067_1_161 (nat_lit 2125) (ec24948_5067_1_558 g (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec24948_5067_1_699 g))) (ec24948_5067_1_567 g (ec24948_5067_1_60 g) ec24948_5067_1_228 (nat_lit 64) (ec24948_5067_1_559 g ec24948_5067_1_28 (ec24948_5067_1_60 g) ec24948_5067_1_189 (ec24948_5067_1_687 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec24948_5067_1_748 g)

theorem ec24948_5067_1_750 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) (Nat.add ec24948_5067_1_289 ec24948_5067_1_335) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_586 g ec24948_5067_1_118 (ec24948_5067_1_85 g) ec24948_5067_1_289 ec24948_5067_1_335 (ec24948_5067_1_629 g (nat_lit 2125) (ec24948_5067_1_724 g)) (ec24948_5067_1_584 g (ec24948_5067_1_60 g) ec24948_5067_1_314 (nat_lit 64) (ec24948_5067_1_580 g ec24948_5067_1_103 (ec24948_5067_1_60 g) (ec24948_5067_1_515 g) (ec24948_5067_1_582 g))) (ec24948_5067_1_749 g)

theorem ec24948_5067_1_751 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_541 g) (Nat.add ec24948_5067_1_263 ec24948_5067_1_321) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_548 g ec24948_5067_1_118 (ec24948_5067_1_85 g) ec24948_5067_1_263 ec24948_5067_1_321 (ec24948_5067_1_602 g (nat_lit 2125) (ec24948_5067_1_726 g)) (ec24948_5067_1_547 g (ec24948_5067_1_60 g) ec24948_5067_1_292 (nat_lit 64) (ec24948_5067_1_540 g ec24948_5067_1_79 (ec24948_5067_1_60 g) (ec24948_5067_1_417 g) (ec24948_5067_1_684 g))) (ec24948_5067_1_749 g)

theorem ec24948_5067_1_752 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5067_1_420) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_590 g ec24948_5067_1_420 Bool.false (nat_lit 127) (ec24948_5067_1_750 g)

theorem ec24948_5067_1_753 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_541 g) ec24948_5067_1_599 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_541 g) (Nat.add ec24948_5067_1_402 ec24948_5067_1_599) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_549 g ec24948_5067_1_402 ec24948_5067_1_599 Bool.false Bool.false (ec24948_5067_1_751 g)

theorem ec24948_5067_1_754 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) ec24948_5067_1_600 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) (Nat.add ec24948_5067_1_430 ec24948_5067_1_600) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_587 g ec24948_5067_1_430 ec24948_5067_1_600 Bool.false Bool.false (ec24948_5067_1_752 g)

theorem ec24948_5067_1_758 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_541 g) (Nat.add ec24948_5067_1_402 ec24948_5067_1_599) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_753 g (ec24948_5067_1_549 g ec24948_5067_1_414 ec24948_5067_1_476 Bool.false Bool.false (ec24948_5067_1_546 g ec24948_5067_1_401 Bool.false (nat_lit 63) (ec24948_5067_1_548 g ec24948_5067_1_133 ec24948_5067_1_57 ec24948_5067_1_259 ec24948_5067_1_310 (ec24948_5067_1_602 g (nat_lit 2) (ec24948_5067_1_726 g)) (ec24948_5067_1_540 g ec24948_5067_1_117 ec24948_5067_1_57 (ec24948_5067_1_464 g) (ec24948_5067_1_542 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec24948_5067_1_112 ec24948_5067_1_400 (Nat.add ec24948_5067_1_366 ec24948_5067_1_367) ec24948_5067_1_133 ec24948_5067_1_57 (Nat.mul (nat_lit 2) ec24948_5067_1_153) (ec24948_5067_1_120 ec24948_5067_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec24948_5067_1_435 ec24948_5067_1_88 ec24948_5067_1_153 (nat_lit 2) (ec24948_5067_1_445 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec24948_5067_1_672)) (ec24948_5067_1_437 ec24948_5067_1_35 ec24948_5067_1_57 ec24948_5067_1_219 ec24948_5067_1_634) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_5067_1_435 ec24948_5067_1_366 ec24948_5067_1_367 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_5067_1_435 ec24948_5067_1_351 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec24948_5067_1_435 ec24948_5067_1_88 ec24948_5067_1_56 ec24948_5067_1_157 ec24948_5067_1_279 (ec24948_5067_1_437 (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec24948_5067_1_672) (ec24948_5067_1_445 ec24948_5067_1_83 ec24948_5067_1_56 ec24948_5067_1_340 ec24948_5067_1_448) ec24948_5067_1_641)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_5067_1_435 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24948_5067_1_56) ec24948_5067_1_57 ec24948_5067_1_287 ec24948_5067_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_5067_1_435 ec24948_5067_1_56 ec24948_5067_1_249 (nat_lit 2) (ec24948_5067_1_437 ec24948_5067_1_83 ec24948_5067_1_56 ec24948_5067_1_340 ec24948_5067_1_448)) (ec24948_5067_1_445 ec24948_5067_1_35 ec24948_5067_1_57 ec24948_5067_1_219 ec24948_5067_1_634) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))))))) (ec24948_5067_1_546 g ec24948_5067_1_470 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_5067_1_541 g) (ec24948_5067_1_72 g ec24948_5067_1_57) (ec24948_5067_1_329 g) ec24948_5067_1_413 ec24948_5067_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_5067_1_541 g) (ec24948_5067_1_60 g) ec24948_5067_1_57 ec24948_5067_1_299 ec24948_5067_1_320 (ec24948_5067_1_544 g ec24948_5067_1_79 (ec24948_5067_1_60 g) (ec24948_5067_1_417 g) (ec24948_5067_1_684 g)) (ec24948_5067_1_544 g ec24948_5067_1_117 ec24948_5067_1_57 (ec24948_5067_1_464 g) (ec24948_5067_1_542 g))) (ec24948_5067_1_540 g ec24948_5067_1_22 (ec24948_5067_1_329 g) ec24948_5067_1_203 (ec24948_5067_1_703 g)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24948_5067_1_312 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_5067_1_140 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))) (@Eq.refl.{1} Bool Bool.true)).1 (ec24948_5067_1_735 g)))))

theorem ec24948_5067_1_760 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec24948_5067_1_125 (ec24948_5067_1_347 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9780) ec24948_5067_1_151 (ec24948_5067_1_529 g) (Nat.add ec24948_5067_1_402 ec24948_5067_1_599) ec24948_5067_1_125 (ec24948_5067_1_347 g) (Nat.mul (nat_lit 2253) ec24948_5067_1_192) (Nat.mul (nat_lit 64) ec24948_5067_1_275) (ec24948_5067_1_547 g ec24948_5067_1_88 ec24948_5067_1_192 (nat_lit 2253) (ec24948_5067_1_540 g (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9780)) (ec24948_5067_1_719 g))) (ec24948_5067_1_545 g (ec24948_5067_1_329 g) ec24948_5067_1_275 (nat_lit 64) (ec24948_5067_1_544 g ec24948_5067_1_22 (ec24948_5067_1_329 g) ec24948_5067_1_203 (ec24948_5067_1_703 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec24948_5067_1_758 g)

theorem ec24948_5067_1_761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_551 g) (Nat.add ec24948_5067_1_221 ec24948_5067_1_284) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_5067_1_551 g) ec24948_5067_1_125 (ec24948_5067_1_347 g) ec24948_5067_1_221 ec24948_5067_1_284 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5067_1_551 g) ec24948_5067_1_88 ec24948_5067_1_166 (nat_lit 2253) (ec24948_5067_1_554 g (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9524)) (ec24948_5067_1_706 g))) (ec24948_5067_1_564 g (ec24948_5067_1_329 g) ec24948_5067_1_260 (nat_lit 64) (ec24948_5067_1_552 g ec24948_5067_1_68 (ec24948_5067_1_329 g) (ec24948_5067_1_429 g) (ec24948_5067_1_553 g))) (ec24948_5067_1_760 g)

theorem ec24948_5067_1_762 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_551 g) ec24948_5067_1_383 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_551 g) (Nat.add ec24948_5067_1_370 ec24948_5067_1_383) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5067_1_551 g) ec24948_5067_1_370 ec24948_5067_1_383 Bool.false Bool.false (ec24948_5067_1_761 g)

theorem ec24948_5067_1_763 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_551 g) (Nat.add ec24948_5067_1_370 ec24948_5067_1_383) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_762 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5067_1_551 g) ec24948_5067_1_361 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_5067_1_551 g) (ec24948_5067_1_349 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5067_1_329 g)) ec24948_5067_1_216 ec24948_5067_1_276 (ec24948_5067_1_554 g ec24948_5067_1_14 (ec24948_5067_1_349 g) ec24948_5067_1_193 (ec24948_5067_1_686 g)) (ec24948_5067_1_554 g ec24948_5067_1_68 (ec24948_5067_1_329 g) (ec24948_5067_1_429 g) (ec24948_5067_1_553 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec24948_5067_1_312 g)).1))

theorem ec24948_5067_1_764 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec24948_5067_1_353 g) ec24948_5067_1_163 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9524) ec24948_5067_1_98 (ec24948_5067_1_533 g) (Nat.add ec24948_5067_1_370 ec24948_5067_1_383) (ec24948_5067_1_353 g) ec24948_5067_1_163 (Nat.mul (nat_lit 64) ec24948_5067_1_226) ec24948_5067_1_214 (ec24948_5067_1_564 g (ec24948_5067_1_349 g) ec24948_5067_1_226 (nat_lit 64) (ec24948_5067_1_552 g ec24948_5067_1_14 (ec24948_5067_1_349 g) ec24948_5067_1_193 (ec24948_5067_1_686 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_5067_1_551 g) ec24948_5067_1_125 ec24948_5067_1_214 (ec24948_5067_1_564 g ec24948_5067_1_88 ec24948_5067_1_171 (nat_lit 2253) (ec24948_5067_1_552 g (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9524)) (ec24948_5067_1_706 g)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec24948_5067_1_763 g)

theorem ec24948_5067_1_765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_604 g) (Nat.add ec24948_5067_1_294 ec24948_5067_1_223) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_5067_1_604 g) (ec24948_5067_1_353 g) ec24948_5067_1_163 ec24948_5067_1_294 ec24948_5067_1_223 (ec24948_5067_1_610 g (ec24948_5067_1_349 g) ec24948_5067_1_266 (nat_lit 64) (ec24948_5067_1_606 g ec24948_5067_1_84 (ec24948_5067_1_349 g) (ec24948_5067_1_477 g) (ec24948_5067_1_607 g))) (ec24948_5067_1_633 g (nat_lit 2253) (ec24948_5067_1_725 g)) (ec24948_5067_1_764 g)

theorem ec24948_5067_1_766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_604 g) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5067_1_372) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_609 g ec24948_5067_1_372 Bool.false (nat_lit 127) (ec24948_5067_1_765 g)

theorem ec24948_5067_1_767 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_581 g) (Nat.add ec24948_5067_1_430 ec24948_5067_1_600) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_754 g (ec24948_5067_1_741 g)

theorem ec24948_5067_1_768 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_604 g) ec24948_5067_1_378 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_604 g) (Nat.add ec24948_5067_1_394 ec24948_5067_1_378) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5067_1_611 g ec24948_5067_1_394 ec24948_5067_1_378 Bool.false Bool.true (ec24948_5067_1_766 g)

theorem ec24948_5067_1_769 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec24948_5067_1_123 (ec24948_5067_1_406 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1295104) ec24948_5067_1_155 (ec24948_5067_1_539 g) (Nat.add ec24948_5067_1_430 ec24948_5067_1_600) ec24948_5067_1_123 (ec24948_5067_1_406 g) (Nat.mul (nat_lit 4675) ec24948_5067_1_267) (Nat.mul (nat_lit 128) ec24948_5067_1_201) (ec24948_5067_1_584 g ec24948_5067_1_88 ec24948_5067_1_267 (nat_lit 4675) (ec24948_5067_1_580 g ec24948_5067_1_34 ec24948_5067_1_88 (ec24948_5067_1_419 g) (ec24948_5067_1_715 g))) (ec24948_5067_1_585 g (ec24948_5067_1_390 g) ec24948_5067_1_201 (nat_lit 128) (ec24948_5067_1_579 g (nat_lit 1) (ec24948_5067_1_390 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1295104)) (ec24948_5067_1_723 g))) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec24948_5067_1_767 g)

theorem ec24948_5067_1_770 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_615 g) (Nat.add ec24948_5067_1_200 ec24948_5067_1_258) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_5067_1_615 g) ec24948_5067_1_123 (ec24948_5067_1_406 g) ec24948_5067_1_200 ec24948_5067_1_258 (ec24948_5067_1_620 g ec24948_5067_1_88 ec24948_5067_1_164 (nat_lit 4675) (ec24948_5067_1_613 g (nat_lit 1) ec24948_5067_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19724)) (ec24948_5067_1_720 g))) (ec24948_5067_1_619 g (ec24948_5067_1_390 g) ec24948_5067_1_213 (nat_lit 128) (ec24948_5067_1_617 g ec24948_5067_1_0 (ec24948_5067_1_390 g) ec24948_5067_1_222 (ec24948_5067_1_698 g))) (ec24948_5067_1_769 g)

theorem ec24948_5067_1_771 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_615 g) ec24948_5067_1_375 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5067_1_615 g) (Nat.add ec24948_5067_1_355 ec24948_5067_1_375) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5067_1_615 g) ec24948_5067_1_355 ec24948_5067_1_375 Bool.false Bool.true (ec24948_5067_1_770 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_GaloisAction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite Galois action

See also `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct`. For a family of Galois
extensions N of ℚ, the internal Galois group acts on `M.ty N`
with invariants the internal rationals; also a relative
fixed-point property holds for intermediate fields. In case
of bounded degree, the group is externally finite.

`Symmetry` packages this abstractly, with conjugates of an
embedding of a given subfield F. `symmetry` gives it as a
model event.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}
variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]

namespace Galois

variable {N} {M : ManySortedModel C}

variable (N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_507 :
    ∀ (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C), (∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M] (n : Nat), @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree.{u} C M N ec_h2 ec_h3) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instNatCastNat) n) → Finite.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_21.{u} C N ec_h2 ec_h3))) → ec23990_3402_1_226.{u} C N ec_h2 ec_h3 M → ec23990_3402_1_222.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M → ec23990_3402_1_215.{u} C N ec_h2 ec_h3 M → ec23990_3402_1_218.{u} C N ec_h2 ec_h3 M → ∀ (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) (n : Nat), @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree.{u} C M N ec_h2 ec_h3) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instNatCastNat) n) → Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (ticket : ∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M] (n : Nat), @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree.{u} C M N ec_h2 ec_h3) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instNatCastNat) n) → Finite.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_21.{u} C N ec_h2 ec_h3))) (ticket_1 : ec23990_3402_1_226.{u} C N ec_h2 ec_h3 M) (ticket_2 : ec23990_3402_1_222.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M) (ticket_3 : ec23990_3402_1_215.{u} C N ec_h2 ec_h3 M) (ticket_4 : ec23990_3402_1_218.{u} C N ec_h2 ec_h3 M) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3) (n : Nat) (hn : @LE.le.{0}
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree.{u} C M N ec_h2 ec_h3) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instNatCastNat) n)) ↦ @And.casesOn.{0} (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_363.{u} C N ec_h2 ec_h3 M) g) g) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_361.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_363.{u} C N ec_h2 ec_h3 M)) (And (∀ (g h : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M
    (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) x) (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M h x))) (And (∀ (x : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_363.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_355.{u} C N ec_h2 M)) (ec23990_3402_1_355.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_356.{u} C N ec_h2 M x y)) (ec23990_3402_1_356.{u} C N ec_h2 M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_357.{u} C N ec_h2 M)) (ec23990_3402_1_357.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_358.{u} C N ec_h2 M x y)) (ec23990_3402_1_358.{u} C N ec_h2 M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g y)))))))))) (fun
    (x : And (∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_363.{u} C N ec_h2 ec_h3 M) g) g) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_361.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_363.{u} C N ec_h2 ec_h3 M)) (And (∀ (g h : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) x) (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M h x))) (And (∀ (x : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_363.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g
    (ec23990_3402_1_355.{u} C N ec_h2 M)) (ec23990_3402_1_355.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_356.{u} C N ec_h2 M x y)) (ec23990_3402_1_356.{u} C N ec_h2 M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_357.{u} C N ec_h2 M)) (ec23990_3402_1_357.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_358.{u} C N ec_h2 M x y)) (ec23990_3402_1_358.{u} C N ec_h2 M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g y))))))))))) ↦ Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) ticket_1 fun (assoc : ∀ (g h i : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) i) (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M h i))) (right : And (∀ (g : ec23990_3402_1_351.{u} C M
    (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_363.{u} C N ec_h2 ec_h3 M) g) g) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_360.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_361.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_363.{u} C N ec_h2 ec_h3 M)) (And (∀ (g h : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_359.{u} C N ec_h2 ec_h3 M g h) x) (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M h x))) (And (∀ (x : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_363.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_355.{u} C N ec_h2 M)) (ec23990_3402_1_355.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_356.{u} C N ec_h2 M x y)) (ec23990_3402_1_356.{u} C N ec_h2 M
    (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_357.{u} C N ec_h2 M)) (ec23990_3402_1_357.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_351.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_351.{u} C M N), ec23990_3402_1_353.{u} C N M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_358.{u} C N ec_h2 M x y)) (ec23990_3402_1_358.{u} C N ec_h2 M (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_362.{u} C N ec_h2 ec_h3 M g y)))))))))) ↦ @And.casesOn.{0} (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_381.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M)) (And (∀ (g h : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M g h) x)
    (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M h x))) (And (∀ (x : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_373.{u} C N ec_h2 M)) (ec23990_3402_1_373.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_375.{u} C N ec_h2 M x y)) (ec23990_3402_1_375.{u} C N ec_h2 M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_374.{u} C N ec_h2 M)) (ec23990_3402_1_374.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_376.{u} C N ec_h2 M x y)) (ec23990_3402_1_376.{u} C N ec_h2 M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g y))))))))) (fun (x : And (∀ (g : ec23990_3402_1_370.{u} C M
    (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_381.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M)) (And (∀ (g h : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M g h) x) (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M h x))) (And (∀ (x : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_373.{u} C N ec_h2 M)) (ec23990_3402_1_373.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_375.{u} C N ec_h2 M x y)) (ec23990_3402_1_375.{u} C N ec_h2 M
    (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_374.{u} C N ec_h2 M)) (ec23990_3402_1_374.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_376.{u} C N ec_h2 M x y)) (ec23990_3402_1_376.{u} C N ec_h2 M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g y)))))))))) ↦ Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) right fun (om : ∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) g) g) (right : And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_381.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M)) (And (∀ (g h : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M
    (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_380.{u} C N ec_h2 ec_h3 M g h) x) (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M h x))) (And (∀ (x : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_378.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_373.{u} C N ec_h2 M)) (ec23990_3402_1_373.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_375.{u} C N ec_h2 M x y)) (ec23990_3402_1_375.{u} C N ec_h2 M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_374.{u} C N ec_h2 M)) (ec23990_3402_1_374.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_370.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_370.{u} C M N), ec23990_3402_1_371.{u} C N M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_376.{u} C N ec_h2 M x y)) (ec23990_3402_1_376.{u} C N ec_h2 M (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_377.{u} C N ec_h2 ec_h3 M g y))))))))) ↦ @And.casesOn.{0} (∀
    (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) (And (∀ (g h : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M g h) x) (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M h x))) (And (∀ (x : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_392.{u} C N ec_h2 M)) (ec23990_3402_1_392.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_393.{u} C N ec_h2 M x y)) (ec23990_3402_1_393.{u} C N ec_h2 M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_390.{u} C N M
    (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_391.{u} C N ec_h2 M)) (ec23990_3402_1_391.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_394.{u} C N ec_h2 M x y)) (ec23990_3402_1_394.{u} C N ec_h2 M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g y)))))))) (fun (x : And (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) (And (∀ (g h : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M g h) x) (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M h x))) (And (∀ (x : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_392.{u} C N ec_h2 M))
    (ec23990_3402_1_392.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_393.{u} C N ec_h2 M x y)) (ec23990_3402_1_393.{u} C N ec_h2 M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_391.{u} C N ec_h2 M)) (ec23990_3402_1_391.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_394.{u} C N ec_h2 M x y)) (ec23990_3402_1_394.{u} C N ec_h2 M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g y))))))))) ↦ Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) right fun (im : ∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_379.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M (@Inv.inv.{0} (ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_396.{u} C N ec_h2 ec_h3 M) g) g) (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M)) (right : And (∀ (g h : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3))
    (x : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M g h) x) (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M h x))) (And (∀ (x : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_392.{u} C N ec_h2 M)) (ec23990_3402_1_392.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_393.{u} C N ec_h2 M x y)) (ec23990_3402_1_393.{u} C N ec_h2 M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_391.{u} C N ec_h2 M)) (ec23990_3402_1_391.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_387.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_387.{u} C M N), ec23990_3402_1_390.{u} C N M (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_394.{u} C N ec_h2 M x y)) (ec23990_3402_1_394.{u} C N ec_h2 M
    (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_397.{u} C N ec_h2 ec_h3 M g y)))))))) ↦ @And.casesOn.{0} (∀ (g h : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M g h) x) (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M h x))) (And (∀ (x : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_410.{u} C N ec_h2 M)) (ec23990_3402_1_410.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_408.{u} C N ec_h2 M x y)) (ec23990_3402_1_408.{u} C N ec_h2 M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_409.{u} C N ec_h2 M)) (ec23990_3402_1_409.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3))
    (x y : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_411.{u} C N ec_h2 M x y)) (ec23990_3402_1_411.{u} C N ec_h2 M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g y))))))) (fun (x : And (∀ (g h : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M g h) x) (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M h x))) (And (∀ (x : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_410.{u} C N ec_h2 M)) (ec23990_3402_1_410.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_408.{u} C N ec_h2 M x y)) (ec23990_3402_1_408.{u} C N ec_h2 M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_407.{u} C N M
    (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_409.{u} C N ec_h2 M)) (ec23990_3402_1_409.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_411.{u} C N ec_h2 M x y)) (ec23990_3402_1_411.{u} C N ec_h2 M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g y)))))))) ↦ Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) right fun (ms : ∀ (g h : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M g h) x) (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M h x))) (right : And (∀ (x : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_410.{u} C N ec_h2 M)) (ec23990_3402_1_410.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g
    (ec23990_3402_1_408.{u} C N ec_h2 M x y)) (ec23990_3402_1_408.{u} C N ec_h2 M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_409.{u} C N ec_h2 M)) (ec23990_3402_1_409.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_403.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_403.{u} C M N), ec23990_3402_1_407.{u} C N M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_411.{u} C N ec_h2 M x y)) (ec23990_3402_1_411.{u} C N ec_h2 M (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_412.{u} C N ec_h2 ec_h3 M g y))))))) ↦ @And.casesOn.{0} (∀ (x : ec23990_3402_1_420.{u} C M N), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_427.{u} C N ec_h2 M)) (ec23990_3402_1_427.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_420.{u} C M N), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_424.{u} C N ec_h2 M x y)) (ec23990_3402_1_424.{u} C N ec_h2 M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g y)))
    (And (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_425.{u} C N ec_h2 M)) (ec23990_3402_1_425.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_420.{u} C M N), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_426.{u} C N ec_h2 M x y)) (ec23990_3402_1_426.{u} C N ec_h2 M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g y)))))) (fun (x : And (∀ (x : ec23990_3402_1_420.{u} C M N), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M) x) x) (And (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_427.{u} C N ec_h2 M)) (ec23990_3402_1_427.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_420.{u} C M N), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_424.{u} C N ec_h2 M x y)) (ec23990_3402_1_424.{u} C N ec_h2 M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g
    (ec23990_3402_1_425.{u} C N ec_h2 M)) (ec23990_3402_1_425.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_420.{u} C M N), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_426.{u} C N ec_h2 M x y)) (ec23990_3402_1_426.{u} C N ec_h2 M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g y))))))) ↦ Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) right fun (os : ∀ (x : ec23990_3402_1_420.{u} C M N), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M (ec23990_3402_1_398.{u} C N ec_h2 ec_h3 M) x) x) (right : And (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_427.{u} C N ec_h2 M)) (ec23990_3402_1_427.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_420.{u} C M N), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_424.{u} C N ec_h2 M x y)) (ec23990_3402_1_424.{u} C N ec_h2 M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_425.{u} C N ec_h2 M))
    (ec23990_3402_1_425.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_420.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_420.{u} C M N), ec23990_3402_1_423.{u} C N M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_426.{u} C N ec_h2 M x y)) (ec23990_3402_1_426.{u} C N ec_h2 M (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_428.{u} C N ec_h2 ec_h3 M g y)))))) ↦ @And.casesOn.{0} (∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_438.{u} C N M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_440.{u} C N ec_h2 M)) (ec23990_3402_1_440.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_436.{u} C M N), ec23990_3402_1_438.{u} C N M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_439.{u} C N ec_h2 M x y)) (ec23990_3402_1_439.{u} C N ec_h2 M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_438.{u} C N M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_442.{u} C N ec_h2 M)) (ec23990_3402_1_442.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_436.{u} C M N), ec23990_3402_1_438.{u} C N M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_441.{u} C N ec_h2 M x y)) (ec23990_3402_1_441.{u} C N ec_h2 M
    (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g y))))) (fun (x : And (∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_438.{u} C N M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_440.{u} C N ec_h2 M)) (ec23990_3402_1_440.{u} C N ec_h2 M)) (And (∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_436.{u} C M N), ec23990_3402_1_438.{u} C N M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_439.{u} C N ec_h2 M x y)) (ec23990_3402_1_439.{u} C N ec_h2 M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_438.{u} C N M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_442.{u} C N ec_h2 M)) (ec23990_3402_1_442.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_436.{u} C M N), ec23990_3402_1_438.{u} C N M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_441.{u} C N ec_h2 M x y)) (ec23990_3402_1_441.{u} C N ec_h2 M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g y)))))) ↦ Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) right fun (sz : ∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_438.{u} C N M
    (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_440.{u} C N ec_h2 M)) (ec23990_3402_1_440.{u} C N ec_h2 M)) (right : And (∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_436.{u} C M N), ec23990_3402_1_438.{u} C N M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_439.{u} C N ec_h2 M x y)) (ec23990_3402_1_439.{u} C N ec_h2 M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_438.{u} C N M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_442.{u} C N ec_h2 M)) (ec23990_3402_1_442.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_436.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_436.{u} C M N), ec23990_3402_1_438.{u} C N M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_441.{u} C N ec_h2 M x y)) (ec23990_3402_1_441.{u} C N ec_h2 M (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_443.{u} C N ec_h2 ec_h3 M g y))))) ↦ @And.casesOn.{0} (∀ (g : ec23990_3402_1_450.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_450.{u} C M N), ec23990_3402_1_452.{u} C N M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_456.{u} C N ec_h2 M x y)) (ec23990_3402_1_456.{u} C N ec_h2 M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_450.{u} C M
    (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_452.{u} C N M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_454.{u} C N ec_h2 M)) (ec23990_3402_1_454.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_450.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_450.{u} C M N), ec23990_3402_1_452.{u} C N M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_455.{u} C N ec_h2 M x y)) (ec23990_3402_1_455.{u} C N ec_h2 M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g y)))) (fun (x : And (∀ (g : ec23990_3402_1_450.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_450.{u} C M N), ec23990_3402_1_452.{u} C N M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_456.{u} C N ec_h2 M x y)) (ec23990_3402_1_456.{u} C N ec_h2 M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g y))) (And (∀ (g : ec23990_3402_1_450.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_452.{u} C N M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_454.{u} C N ec_h2 M)) (ec23990_3402_1_454.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_450.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_450.{u} C M N), ec23990_3402_1_452.{u} C N M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_455.{u} C N ec_h2 M x y)) (ec23990_3402_1_455.{u} C N ec_h2 M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g y))))) ↦ Nonempty.{2}
    (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) right fun (sa : ∀ (g : ec23990_3402_1_450.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_450.{u} C M N), ec23990_3402_1_452.{u} C N M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_456.{u} C N ec_h2 M x y)) (ec23990_3402_1_456.{u} C N ec_h2 M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g y))) (right : And (∀ (g : ec23990_3402_1_450.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_452.{u} C N M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_454.{u} C N ec_h2 M)) (ec23990_3402_1_454.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_450.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_450.{u} C M N), ec23990_3402_1_452.{u} C N M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_455.{u} C N ec_h2 M x y)) (ec23990_3402_1_455.{u} C N ec_h2 M (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_457.{u} C N ec_h2 ec_h3 M g y)))) ↦ @And.casesOn.{0} (∀ (g : ec23990_3402_1_463.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_466.{u} C N M (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_468.{u} C N ec_h2 M)) (ec23990_3402_1_468.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_463.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_463.{u} C M N), ec23990_3402_1_466.{u} C N M (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_469.{u} C N ec_h2 M x y))
    (ec23990_3402_1_469.{u} C N ec_h2 M (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g y))) (fun (x : And (∀ (g : ec23990_3402_1_463.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_466.{u} C N M (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_468.{u} C N ec_h2 M)) (ec23990_3402_1_468.{u} C N ec_h2 M)) (∀ (g : ec23990_3402_1_463.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_463.{u} C M N), ec23990_3402_1_466.{u} C N M (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_469.{u} C N ec_h2 M x y)) (ec23990_3402_1_469.{u} C N ec_h2 M (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g y)))) ↦ Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) right fun (so : ∀ (g : ec23990_3402_1_463.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), ec23990_3402_1_466.{u} C N M (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_468.{u} C N ec_h2 M)) (ec23990_3402_1_468.{u} C N ec_h2 M)) (sm : ∀ (g : ec23990_3402_1_463.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x y : ec23990_3402_1_463.{u} C M N), ec23990_3402_1_466.{u} C N M (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_469.{u} C N ec_h2 M x y)) (ec23990_3402_1_469.{u} C N ec_h2 M (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g x) (ec23990_3402_1_470.{u} C N ec_h2 ec_h3 M g y))) ↦ @Exists.casesOn.{1} (ec23990_3402_1_476.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_486.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M) (fun
    (x : @Exists.{1} (ec23990_3402_1_476.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (ec23990_3402_1_486.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M)) ↦ Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) ticket_2 fun (e : ec23990_3402_1_476.{u} C M (ec23990_3402_1_63.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4)) (h : And (∀ (g h : ec23990_3402_1_476.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_476.{u} C M F), ec23990_3402_1_479.{u} C N M (ec23990_3402_1_481.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_482.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_485.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e h) x)) (ec23990_3402_1_482.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_485.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M g h)) x)) (And (∀ (g : ec23990_3402_1_476.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (q : ec23990_3402_1_476.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)), ec23990_3402_1_479.{u} C N M (ec23990_3402_1_482.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_485.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) (@ec23990_3402_1_477.{u} C M F ec_h0 (ec23990_3402_1_25.{u} C F ec_h0 ec_h1) (ec23990_3402_1_478.{u} C M F ec_h0 ec_h1) q)) (@ec23990_3402_1_477.{u} C M N ec_h2 (ec23990_3402_1_15.{u} C N ec_h2 ec_h3) (ec23990_3402_1_478.{u} C M N ec_h2 ec_h3) q)) (∀ (g : ec23990_3402_1_476.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (z : ec23990_3402_1_476.{u} C M N), (∀ (j : ec23990_3402_1_476.{u} C M
    (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), (∀ (x : ec23990_3402_1_476.{u} C M F), ec23990_3402_1_479.{u} C N M (ec23990_3402_1_481.{u} C N ec_h2 ec_h3 M j (ec23990_3402_1_482.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_485.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) (ec23990_3402_1_482.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_485.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) → ec23990_3402_1_479.{u} C N M (ec23990_3402_1_481.{u} C N ec_h2 ec_h3 M j z) z) → ec23990_3402_1_480.{u} C F M fun (y : ec23990_3402_1_476.{u} C M F) ↦ ec23990_3402_1_479.{u} C N M (ec23990_3402_1_482.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_485.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) y) z))) ↦ @And.casesOn.{0} (∀ (g h : ec23990_3402_1_487.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_487.{u} C M F), ec23990_3402_1_490.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e h) x)) (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M g h)) x)) (And (∀ (g : ec23990_3402_1_487.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (q : ec23990_3402_1_487.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)), ec23990_3402_1_490.{u} C N M (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) (@ec23990_3402_1_489.{u} C M F ec_h0
    (ec23990_3402_1_25.{u} C F ec_h0 ec_h1) (ec23990_3402_1_488.{u} C M F ec_h0 ec_h1) q)) (@ec23990_3402_1_489.{u} C M N ec_h2 (ec23990_3402_1_15.{u} C N ec_h2 ec_h3) (ec23990_3402_1_488.{u} C M N ec_h2 ec_h3) q)) (∀ (g : ec23990_3402_1_487.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (z : ec23990_3402_1_487.{u} C M N), (∀ (j : ec23990_3402_1_487.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), (∀ (x : ec23990_3402_1_487.{u} C M F), ec23990_3402_1_490.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) → ec23990_3402_1_490.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j z) z) → ec23990_3402_1_480.{u} C F M fun (y : ec23990_3402_1_487.{u} C M F) ↦ ec23990_3402_1_490.{u} C N M (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) y) z)) (fun (x : And (∀ (g h : ec23990_3402_1_487.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_487.{u} C M F), ec23990_3402_1_490.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e h) x)) (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M g h)) x))
    (And (∀ (g : ec23990_3402_1_487.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (q : ec23990_3402_1_487.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)), ec23990_3402_1_490.{u} C N M (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) (@ec23990_3402_1_489.{u} C M F ec_h0 (ec23990_3402_1_25.{u} C F ec_h0 ec_h1) (ec23990_3402_1_488.{u} C M F ec_h0 ec_h1) q)) (@ec23990_3402_1_489.{u} C M N ec_h2 (ec23990_3402_1_15.{u} C N ec_h2 ec_h3) (ec23990_3402_1_488.{u} C M N ec_h2 ec_h3) q)) (∀ (g : ec23990_3402_1_487.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (z : ec23990_3402_1_487.{u} C M N), (∀ (j : ec23990_3402_1_487.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), (∀ (x : ec23990_3402_1_487.{u} C M F), ec23990_3402_1_490.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) → ec23990_3402_1_490.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j z) z) → ec23990_3402_1_480.{u} C F M fun (y : ec23990_3402_1_487.{u} C M F) ↦ ec23990_3402_1_490.{u} C N M (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) y) z))) ↦ Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) h fun (h₁ : ∀ (g h : ec23990_3402_1_487.{u} C M
    (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (x : ec23990_3402_1_487.{u} C M F), ec23990_3402_1_490.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M g (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e h) x)) (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e (ec23990_3402_1_395.{u} C N ec_h2 ec_h3 M g h)) x)) (right : And (∀ (g : ec23990_3402_1_487.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (q : ec23990_3402_1_487.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)), ec23990_3402_1_490.{u} C N M (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) (@ec23990_3402_1_489.{u} C M F ec_h0 (ec23990_3402_1_25.{u} C F ec_h0 ec_h1) (ec23990_3402_1_488.{u} C M F ec_h0 ec_h1) q)) (@ec23990_3402_1_489.{u} C M N ec_h2 (ec23990_3402_1_15.{u} C N ec_h2 ec_h3) (ec23990_3402_1_488.{u} C M N ec_h2 ec_h3) q)) (∀ (g : ec23990_3402_1_487.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (z : ec23990_3402_1_487.{u} C M N), (∀ (j : ec23990_3402_1_487.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), (∀ (x : ec23990_3402_1_487.{u} C M F), ec23990_3402_1_490.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) → ec23990_3402_1_490.{u} C N M
    (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j z) z) → ec23990_3402_1_480.{u} C F M fun (y : ec23990_3402_1_487.{u} C M F) ↦ ec23990_3402_1_490.{u} C N M (ec23990_3402_1_492.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_495.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) y) z)) ↦ @And.casesOn.{0} (∀ (g : ec23990_3402_1_496.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (q : ec23990_3402_1_496.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)), ec23990_3402_1_499.{u} C N M (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) (@ec23990_3402_1_498.{u} C M F ec_h0 (ec23990_3402_1_25.{u} C F ec_h0 ec_h1) (ec23990_3402_1_497.{u} C M F ec_h0 ec_h1) q)) (@ec23990_3402_1_498.{u} C M N ec_h2 (ec23990_3402_1_15.{u} C N ec_h2 ec_h3) (ec23990_3402_1_497.{u} C M N ec_h2 ec_h3) q)) (∀ (g : ec23990_3402_1_496.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (z : ec23990_3402_1_496.{u} C M N), (∀ (j : ec23990_3402_1_496.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), (∀ (x : ec23990_3402_1_496.{u} C M F), ec23990_3402_1_499.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) → ec23990_3402_1_499.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j z) z) → ec23990_3402_1_480.{u} C F M fun (y : ec23990_3402_1_496.{u} C M F) ↦ ec23990_3402_1_499.{u} C N M
    (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) y) z) (fun (x : And (∀ (g : ec23990_3402_1_496.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (q : ec23990_3402_1_496.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)), ec23990_3402_1_499.{u} C N M (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) (@ec23990_3402_1_498.{u} C M F ec_h0 (ec23990_3402_1_25.{u} C F ec_h0 ec_h1) (ec23990_3402_1_497.{u} C M F ec_h0 ec_h1) q)) (@ec23990_3402_1_498.{u} C M N ec_h2 (ec23990_3402_1_15.{u} C N ec_h2 ec_h3) (ec23990_3402_1_497.{u} C M N ec_h2 ec_h3) q)) (∀ (g : ec23990_3402_1_496.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (z : ec23990_3402_1_496.{u} C M N), (∀ (j : ec23990_3402_1_496.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), (∀ (x : ec23990_3402_1_496.{u} C M F), ec23990_3402_1_499.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) → ec23990_3402_1_499.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j z) z) → ec23990_3402_1_480.{u} C F M fun (y : ec23990_3402_1_496.{u} C M F) ↦ ec23990_3402_1_499.{u} C N M (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) y) z)) ↦ Nonempty.{2}
    (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) right fun (h₂ : ∀ (g : ec23990_3402_1_496.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (q : ec23990_3402_1_496.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C)), ec23990_3402_1_499.{u} C N M (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) (@ec23990_3402_1_498.{u} C M F ec_h0 (ec23990_3402_1_25.{u} C F ec_h0 ec_h1) (ec23990_3402_1_497.{u} C M F ec_h0 ec_h1) q)) (@ec23990_3402_1_498.{u} C M N ec_h2 (ec23990_3402_1_15.{u} C N ec_h2 ec_h3) (ec23990_3402_1_497.{u} C M N ec_h2 ec_h3) q)) (h₃ : ∀ (g : ec23990_3402_1_496.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (z : ec23990_3402_1_496.{u} C M N), (∀ (j : ec23990_3402_1_496.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)), (∀ (x : ec23990_3402_1_496.{u} C M F), ec23990_3402_1_499.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) x)) → ec23990_3402_1_499.{u} C N M (ec23990_3402_1_491.{u} C N ec_h2 ec_h3 M j z) z) → ec23990_3402_1_480.{u} C F M fun (y : ec23990_3402_1_496.{u} C M F) ↦ ec23990_3402_1_499.{u} C N M (ec23990_3402_1_500.{u} C F ec_h0 N ec_h2 ec_h4 M (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e g) y) z) ↦ @Nonempty.intro.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1) (@OAI.NumberTheory.EffectiveVojta.Transfer.Symmetry.mk.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1
    (ec23990_3402_1_504.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_417.{u} C N ec_h2 ec_h3 M assoc om im) (@ticket inst n hn) (@MulSemiringAction.mk.{0, 0} (ec23990_3402_1_504.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_504.{u} C M N) (ec23990_3402_1_506.{u} C N ec_h2 ec_h3 M assoc om im) (ec23990_3402_1_505.{u} C N ec_h2 ec_h3 M inst inst_1) (@DistribMulAction.mk.{0, 0} (ec23990_3402_1_504.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_504.{u} C M N) (ec23990_3402_1_506.{u} C N ec_h2 ec_h3 M assoc om im) (@AddMonoidWithOne.toAddMonoid.{0} (ec23990_3402_1_504.{u} C M N) (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} (ec23990_3402_1_504.{u} C M N) (@NonAssocSemiring.toAddCommMonoidWithOne.{0} (ec23990_3402_1_504.{u} C M N) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_504.{u} C M N) (ec23990_3402_1_505.{u} C N ec_h2 ec_h3 M inst inst_1))))) (@MulAction.mk.{0, 0} (ec23990_3402_1_504.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_504.{u} C M N) (ec23990_3402_1_506.{u} C N ec_h2 ec_h3 M assoc om im) (@SemigroupAction.mk.{0, 0} (ec23990_3402_1_504.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_504.{u} C M N) (@Monoid.toSemigroup.{0} (ec23990_3402_1_504.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) (ec23990_3402_1_506.{u} C N ec_h2 ec_h3 M assoc om im)) (ec23990_3402_1_332.{u} C N ec_h2 ec_h3 M) ms) os) sz sa) so sm) (ec23990_3402_1_503.{u} C F ec_h0 N ec_h2 ec_h3 ec_h4 M e) h₁ h₂ ticket_3 ticket_4 h₃)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_508 :
    ∀ (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C), (∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M] (n : Nat), @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree.{u} C M N ec_h2 ec_h3) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instNatCastNat) n) → Finite.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_21.{u} C N ec_h2 ec_h3))) → ec23990_3402_1_226.{u} C N ec_h2 ec_h3 M → ec23990_3402_1_222.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M → ec23990_3402_1_215.{u} C N ec_h2 ec_h3 M → ec23990_3402_1_218.{u} C N ec_h2 ec_h3 M → ∀ (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3), (@Exists.{1} Nat fun (n : Nat) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree.{u} C M N ec_h2 ec_h3) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instNatCastNat) n)) → Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (ticket : ∀ [@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M] (n : Nat), @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree.{u} C M N ec_h2 ec_h3) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instNatCastNat) n) → Finite.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_21.{u} C N ec_h2 ec_h3))) (ticket_1 : ec23990_3402_1_226.{u} C N ec_h2 ec_h3 M) (ticket_2 : ec23990_3402_1_222.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M) (ticket_3 : ec23990_3402_1_215.{u} C N ec_h2 ec_h3 M) (ticket_4 : ec23990_3402_1_218.{u} C N ec_h2 ec_h3 M) [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{u} C M N ec_h2 ec_h3] (a : @Exists.{1} Nat fun (n : Nat) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree.{u} C M N ec_h2 ec_h3) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instNatCastNat) n)) ↦ @Exists.casesOn.{1} Nat (ec23990_3402_1_344.{u} C N ec_h2 ec_h3 M) (fun (x : @Exists.{1} Nat (ec23990_3402_1_344.{u} C N ec_h2 ec_h3 M)) ↦ Nonempty.{2} (ec23990_3402_1_44.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M inst inst_1)) a (ec23990_3402_1_507.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M ticket ticket_1 ticket_2 ticket_3 ticket_4 inst inst_1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_555 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C), (∀ (g h i : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g h) i) (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x h i))) → And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) g) g) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (@Inv.inv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@InvOneClass.toInv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_548.{u} C N ec_h2 ec_h3 x)) g) g) (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x)) (And (∀ (g h : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g h) x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x h x_1))) (And (∀ (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) x_1) x_1) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_533.{u} C N ec_h2 x)) (ec23990_3402_1_533.{u} C N ec_h2 x)) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_536.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_536.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y))) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_534.{u} C N ec_h2 x)) (ec23990_3402_1_534.{u} C N ec_h2 x)) (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_538.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_538.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y))))))))) → And (∀ (g h i : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g h) i) (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x h i))) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) g) g) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (@Inv.inv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@InvOneClass.toInv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_548.{u} C N ec_h2 ec_h3 x)) g) g) (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x)) (And (∀ (g h : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g h) x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x h x_1))) (And (∀ (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) x_1) x_1) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_533.{u} C N ec_h2 x)) (ec23990_3402_1_533.{u} C N ec_h2 x)) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_536.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_536.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y))) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_534.{u} C N ec_h2 x)) (ec23990_3402_1_534.{u} C N ec_h2 x)) (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_538.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_538.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y)))))))))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ @And.intro (∀ (g h i : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g h) i) (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x h i))) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) g) g) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (@Inv.inv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@InvOneClass.toInv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_548.{u} C N ec_h2 ec_h3 x)) g) g) (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x)) (And (∀ (g h : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g h) x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x h x_1))) (And (∀ (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) x_1) x_1) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_533.{u} C N ec_h2 x)) (ec23990_3402_1_533.{u} C N ec_h2 x)) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_536.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_536.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y))) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_534.{u} C N ec_h2 x)) (ec23990_3402_1_534.{u} C N ec_h2 x)) (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_538.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_538.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y))))))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_556 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C), And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) g) g) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (@Inv.inv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@InvOneClass.toInv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_548.{u} C N ec_h2 ec_h3 x)) g) g) (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x)) (And (∀ (g h : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g h) x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x h x_1))) (And (∀ (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) x_1) x_1) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_533.{u} C N ec_h2 x)) (ec23990_3402_1_533.{u} C N ec_h2 x)) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_536.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_536.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y))) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_534.{u} C N ec_h2 x)) (ec23990_3402_1_534.{u} C N ec_h2 x)) (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_538.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_538.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y))))))))) → And (∀ (g h i : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g h) i) (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x h i))) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) g) g) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_542.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x (@Inv.inv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@InvOneClass.toInv.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_548.{u} C N ec_h2 ec_h3 x)) g) g) (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x)) (And (∀ (g h : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_552.{u} C N ec_h2 ec_h3 x g h) x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x h x_1))) (And (∀ (x_1 : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x (ec23990_3402_1_550.{u} C N ec_h2 ec_h3 x) x_1) x_1) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_533.{u} C N ec_h2 x)) (ec23990_3402_1_533.{u} C N ec_h2 x)) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_536.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_536.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y))) (And (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_534.{u} C N ec_h2 x)) (ec23990_3402_1_534.{u} C N ec_h2 x)) (∀ (g : @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (x_1 y : ec23990_3402_1_4.{u} C N x), ec23990_3402_1_510.{u} C N x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g (ec23990_3402_1_538.{u} C N ec_h2 x x_1 y)) (ec23990_3402_1_538.{u} C N ec_h2 x (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g x_1) (ec23990_3402_1_546.{u} C N ec_h2 ec_h3 x g y)))))))))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (x : C) ↦ ec23990_3402_1_555.{u} C N ec_h2 ec_h3 x (@mul_assoc.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (@Monoid.toSemigroup.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N x) (ec23990_3402_1_4.{u} C N x) Rat.commSemiring (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_520.{u} C N ec_h2 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x) (ec23990_3402_1_521.{u} C N ec_h2 ec_h3 x)) (ec23990_3402_1_547.{u} C N ec_h2 ec_h3 x)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_562 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_233.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) ↦ ec23990_3402_1_234.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 (ec23990_3402_1_508.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)

end Galois

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end


