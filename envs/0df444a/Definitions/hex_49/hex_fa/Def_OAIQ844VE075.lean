-- Prove2me | Definitions.hex_49.hex_fa.Def_OAIQ844VE075
-- name    : OAIQ844VE075
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:14:22.055218+00:00
-- url     : https://prove2.me/theorems/49fa1fb7-3f3c-5f23-b6f6-d821a00f24ed
-- title:
--   Definitions bundle OAIQ844VE075 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 492 declarations of OpenAI's Lean: 491 definitions and 1 theorem. The definitions and types are `OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx.Reject`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_272`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_273`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_274`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_275`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_276`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_277`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_278`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_279`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_280`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_281`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_282`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_283`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_284`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_285`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_286`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_287`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_288`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_289`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_290`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_291`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_292`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_293`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_294`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_295`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_296`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_297`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_298`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_299`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_300`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_301`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_302`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_303`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_304`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_305`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_306`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_307`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_308`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_309`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.ec85159_2877_1_310` and 451 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_CutSolver_Specification`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/CutSolver/Specification.lean), [`EffectiveVojta_Transfer_JetTransfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/JetTransfer.lean), [`Transcendence_Schanuel_TensorPrice_Square`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Square.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE044`, `OAIQ844VE045`, `OAIQ844VE049` and `OAIQ844VE050` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE103`, `OAIQ844VE104`, `OAIQ844VE105`, `OAIQ844VE108` and `OAIQ844VE123`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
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
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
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
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Zorn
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
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UnitInterval
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_1b.hex_f5.Def_OAIQ844VE044
import Definitions.hex_47.hex_f2.Def_OAIQ844VE045
import Definitions.hex_57.hex_d3.Def_OAIQ844VE049
import Definitions.hex_17.hex_1d.Def_OAIQ844VE050

section
-- module Solutions.OAIQ844VE.EffectiveVojta_CutSolver_Specification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search for an exceptional equation and bound

The input specifies a number field, a list of patches and auxiliary data.
Acceptance implies validity and rules out counterexamples with sufficient
slack on the indicated principal open. A condition at a generic point of
one nonempty patch suffices to guarantee termination.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.CutSolver

universe u
variable {C : Type u}

namespace Ctx

variable {L G : Type} {F : Fam C} (D : Ctx L G F)

section

variable [∀ c, Field (F c)]

/-- Search test (candidate is bad in a particular context). -/
def Reject (c : C) (i : Instance L G) (a : Answer) : Prop :=
  ¬ ∃ q l, i.1.2[a.1.1]? = some (q, l) ∧ Valid i.1.1 q a.1.2 ∧
    (Off i.1.1 q a.1.2 (D.β c) (D.xs c) → a.2 ≤ D.slack c → ¬ D.Bad c l i.2)

end

end Ctx

end OAI.NumberTheory.EffectiveVojta.CutSolver
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JetTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCharZeroTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

@[reducible, expose] noncomputable def ec85159_2877_1_272.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_264.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_2877_1_264.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_264.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_273.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_263.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_274.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_265.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_275.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_23.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (ec85159_2877_1_23.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_255.{ec_u} C (ec85159_2877_1_23.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_276.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_274.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_277.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_270.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_278.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_270.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_279.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85159_2877_1_47.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (ec85159_2877_1_47.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_244.{ec_u} C (ec85159_2877_1_47.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_280.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_8.{ec_u} C (ec85159_2877_1_264.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_281.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_264.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_264.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_272.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_282.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_280.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_2877_1_280.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_283.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_99.{ec_u} C (ec85159_2877_1_107.{ec_u} C ec85159_2877_1_30 (ec85159_2877_1_41.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_284.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_2877_1_280.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_285.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_92.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_87.{ec_u} C (ec85159_2877_1_5.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) ec85159_2877_1_30 fun (c : C) (n : Nat) ↦ @Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instNatCast n)

@[reducible, expose] noncomputable def ec85159_2877_1_286.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_2877_1_280.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_287.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_26.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (ec85159_2877_1_26.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_274.{ec_u} C (ec85159_2877_1_26.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_288.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_95.{ec_u} C (ec85159_2877_1_176.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_289.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_282.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_290.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_284.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_291.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_284.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_292.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85159_2877_1_45.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (ec85159_2877_1_45.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_262.{ec_u} C (ec85159_2877_1_45.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_293.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_139.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_113.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_294.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_80.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_98.{ec_u} C (ec85159_2877_1_176.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_295.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_130.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_140.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_114.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_296.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_74.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_82.{ec_u} C (ec85159_2877_1_75.{ec_u} C (@ec85159_2877_1_64.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_2877_1_297.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec85159_2877_1_39.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (ec85159_2877_1_39.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_284.{ec_u} C (ec85159_2877_1_39.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_298.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (ec85159_2877_1_37.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_94.{ec_u} C (ec85159_2877_1_37.{ec_u} C) (ec85159_2877_1_87.{ec_u} C (ec85159_2877_1_48.{ec_u} C) ec85159_2877_1_16 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b)

@[reducible, expose] noncomputable def ec85159_2877_1_299.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_74.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_81.{ec_u} C (ec85159_2877_1_76.{ec_u} C (ec85159_2877_1_69.{ec_u} C (ec85159_2877_1_63.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_38.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)))))

@[reducible, expose] noncomputable def ec85159_2877_1_300.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_95.{ec_u} C (ec85159_2877_1_246.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_301.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_80.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_98.{ec_u} C (ec85159_2877_1_246.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_302.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_166.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_184.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_303.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_74.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_81.{ec_u} C (ec85159_2877_1_76.{ec_u} C (ec85159_2877_1_69.{ec_u} C (ec85159_2877_1_63.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_2877_1_38.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))))))

@[reducible, expose] noncomputable def ec85159_2877_1_304.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_170.{ec_u} C (ec85159_2877_1_175.{ec_u} C ec85159_2877_1_22 fun (x : C) ↦ Nat.succ)

@[reducible, expose] noncomputable def ec85159_2877_1_305.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_170.{ec_u} C (ec85159_2877_1_175.{ec_u} C ec85159_2877_1_30 (ec85159_2877_1_41.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_306.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_95.{ec_u} C (ec85159_2877_1_296.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_307.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_181.{ec_u} C)) (ec85159_2877_1_24.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_205.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_180.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_308.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_130.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_140.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_2877_1_124.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_2877_1_104.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_2877_1_309.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_195.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_206.{ec_u} C (ec85159_2877_1_192.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_310.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_195.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_213.{ec_u} C (ec85159_2877_1_192.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_311.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_93.{ec_u} C (ec85159_2877_1_299.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_312.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_211.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_232.{ec_u} C (ec85159_2877_1_209.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_313.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_156.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_295.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_314.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_211.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_239.{ec_u} C (ec85159_2877_1_209.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_315.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_93.{ec_u} C (ec85159_2877_1_303.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_316.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_80.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_102.{ec_u} C (ec85159_2877_1_303.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_317.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_271.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_318.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_130.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_140.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_2877_1_124.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_2877_1_112.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_96.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_2877_1_319.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_258.{ec_u} C (ec85159_2877_1_269.{ec_u} C ec85159_2877_1_22 fun (x : C) ↦ Nat.succ)

@[reducible, expose] noncomputable def ec85159_2877_1_320.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_289.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_264.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_321.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_258.{ec_u} C (ec85159_2877_1_269.{ec_u} C ec85159_2877_1_30 (ec85159_2877_1_41.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_322.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_156.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_308.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_323.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_92.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_2877_1_92.{ec_u} C (ec85159_2877_1_33.{ec_u} C) (ec85159_2877_1_87.{ec_u} C (ec85159_2877_1_43.{ec_u} C) ec85159_2877_1_19 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_2877_1_178.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_324.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_211.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_239.{ec_u} C (ec85159_2877_1_310.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_325.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (ec85159_2877_1_26.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_287.{ec_u} C (ec85159_2877_1_292.{ec_u} C ec85159_2877_1_27 (ec85159_2877_1_90.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_326.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_260.{ec_u} C (ec85159_2877_1_260.{ec_u} C (ec85159_2877_1_178.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_327.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_130.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_151.{ec_u} C (ec85159_2877_1_132.{ec_u} C (ec85159_2877_1_118.{ec_u} C (ec85159_2877_1_294.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_2877_1_328.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_127.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_2877_1_120.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_2877_1_112.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_96.{ec_u} C))) (ec85159_2877_1_266.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_329.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_130.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_151.{ec_u} C (ec85159_2877_1_132.{ec_u} C (ec85159_2877_1_118.{ec_u} C (ec85159_2877_1_301.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_2877_1_330.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_195.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_215.{ec_u} C (ec85159_2877_1_199.{ec_u} C (ec85159_2877_1_302.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_331.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_130.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_151.{ec_u} C (ec85159_2877_1_132.{ec_u} C (ec85159_2877_1_118.{ec_u} C (ec85159_2877_1_98.{ec_u} C (ec85159_2877_1_296.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_2877_1_332.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (ec85159_2877_1_39.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_282.{ec_u} C (ec85159_2877_1_39.{ec_u} C) (@ec85159_2877_1_272.{ec_u} C (ec85159_2877_1_39.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_2877_1_212.{ec_u} C) (ec85159_2877_1_39.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_2877_1_333.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (ec85159_2877_1_40.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (ec85159_2877_1_53.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_284.{ec_u} C (ec85159_2877_1_40.{ec_u} C) (ec85159_2877_1_53.{ec_u} C) (ec85159_2877_1_286.{ec_u} C (ec85159_2877_1_49.{ec_u} C (ec85159_2877_1_53.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775217832608434845261154) (instOfNatNat (nat_lit 161775217832608434845261154)))) fun (c : C) (f : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instField Rat.numberField) (v : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec85159_2877_1_39.{ec_u} C) c) ↦ @DFunLike.coe.{1, 1, 1} (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instField Rat.numberField) (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instField) (fun (x : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instField) ↦ Real) (@Finsupp.instFunLike.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instField) Real Real.instZero) f v)

@[reducible, expose] noncomputable def ec85159_2877_1_334.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_141.{ec_u} C (ec85159_2877_1_134.{ec_u} C (ec85159_2877_1_119.{ec_u} C (ec85159_2877_1_316.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_2877_1_335.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_130.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_152.{ec_u} C (ec85159_2877_1_133.{ec_u} C (ec85159_2877_1_117.{ec_u} C (ec85159_2877_1_316.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_2877_1_336.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_271.{ec_u} C (ec85159_2877_1_257.{ec_u} C (ec85159_2877_1_314.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_337.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_304.{ec_u} C (ec85159_2877_1_304.{ec_u} C (ec85159_2877_1_157.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) ec85159_2877_1_29 (ec85159_2877_1_65.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_2877_1_338.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_159.{ec_u} C (ec85159_2877_1_331.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_339.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_211.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_241.{ec_u} C (ec85159_2877_1_330.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_340.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_156.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_335.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_341.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_166.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_182.{ec_u} C (ec85159_2877_1_171.{ec_u} C (ec85159_2877_1_327.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_342.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_271.{ec_u} C (ec85159_2877_1_257.{ec_u} C (ec85159_2877_1_324.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_343.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_166.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_182.{ec_u} C (ec85159_2877_1_171.{ec_u} C (ec85159_2877_1_331.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_344.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_150.{ec_u} C (ec85159_2877_1_167.{ec_u} C (ec85159_2877_1_173.{ec_u} C ec85159_2877_1_20 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instAddNat) a b) (ec85159_2877_1_141.{ec_u} C (ec85159_2877_1_134.{ec_u} C (ec85159_2877_1_119.{ec_u} C (ec85159_2877_1_102.{ec_u} C (ec85159_2877_1_79.{ec_u} C))))))

@[reducible, expose] noncomputable def ec85159_2877_1_345.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_166.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_183.{ec_u} C (ec85159_2877_1_169.{ec_u} C (ec85159_2877_1_152.{ec_u} C (ec85159_2877_1_133.{ec_u} C (ec85159_2877_1_117.{ec_u} C (ec85159_2877_1_102.{ec_u} C (ec85159_2877_1_299.{ec_u} C))))))

@[reducible, expose] noncomputable def ec85159_2877_1_346.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_166.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_183.{ec_u} C (ec85159_2877_1_169.{ec_u} C (ec85159_2877_1_335.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_347.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_211.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_221.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_2877_1_204.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85159_2877_1_188.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85159_2877_1_174.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (@ec85159_2877_1_154.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_295.{ec_u} C)))))

@[reducible, expose] noncomputable def ec85159_2877_1_348.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_319.{ec_u} C (ec85159_2877_1_319.{ec_u} C (ec85159_2877_1_244.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) ec85159_2877_1_29 (ec85159_2877_1_65.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_2877_1_349.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_181.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_196.{ec_u} C (ec85159_2877_1_346.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_350.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_195.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_216.{ec_u} C (ec85159_2877_1_198.{ec_u} C (ec85159_2877_1_341.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_351.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_195.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_213.{ec_u} C (ec85159_2877_1_349.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_352.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_211.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_239.{ec_u} C (ec85159_2877_1_351.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_353.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_251.{ec_u} C (ec85159_2877_1_238.{ec_u} C (ec85159_2877_1_216.{ec_u} C (ec85159_2877_1_198.{ec_u} C (ec85159_2877_1_343.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_2877_1_354.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_289.{ec_u} C (ec85159_2877_1_281.{ec_u} C (ec85159_2877_1_267.{ec_u} C (ec85159_2877_1_222.{ec_u} C (ec85159_2877_1_346.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_2877_1_355.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_211.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_230.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_2877_1_230.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_2877_1_218.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_330.{ec_u} C)) (ec85159_2877_1_232.{ec_u} C (ec85159_2877_1_310.{ec_u} C))) (ec85159_2877_1_312.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_356.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_260.{ec_u} C (ec85159_2877_1_260.{ec_u} C (ec85159_2877_1_260.{ec_u} C (ec85159_2877_1_260.{ec_u} C (ec85159_2877_1_260.{ec_u} C (ec85159_2877_1_260.{ec_u} C (ec85159_2877_1_260.{ec_u} C (ec85159_2877_1_260.{ec_u} C (ec85159_2877_1_326.{ec_u} C))))))))

@[reducible, expose] noncomputable def ec85159_2877_1_357.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_195.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_195.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_202.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_2877_1_195.{ec_u} C) (@ec85159_2877_1_208.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_2877_1_208.{ec_u} C (ec85159_2877_1_33.{ec_u} C) (ec85159_2877_1_200.{ec_u} C (ec85159_2877_1_43.{ec_u} C) ec85159_2877_1_19 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_2877_1_309.{ec_u} C)) (ec85159_2877_1_206.{ec_u} C (ec85159_2877_1_196.{ec_u} C (ec85159_2877_1_345.{ec_u} C)))))

@[reducible, expose] noncomputable def ec85159_2877_1_358.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_211.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_211.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_220.{ec_u} C (ec85159_2877_1_217.{ec_u} C (@ec85159_2877_1_230.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_2877_1_230.{ec_u} C (ec85159_2877_1_33.{ec_u} C) (ec85159_2877_1_219.{ec_u} C (ec85159_2877_1_43.{ec_u} C) ec85159_2877_1_19 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_2877_1_312.{ec_u} C)) (ec85159_2877_1_232.{ec_u} C (ec85159_2877_1_351.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_2877_1_359.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_101.{ec_u} C (@ec85159_2877_1_92.{ec_u} C (ec85159_2877_1_23.{ec_u} C) (ec85159_2877_1_87.{ec_u} C (ec85159_2877_1_42.{ec_u} C) ec85159_2877_1_34 (ec85159_2877_1_56.{ec_u} C)) (ec85159_2877_1_99.{ec_u} C (@ec85159_2877_1_92.{ec_u} C (ec85159_2877_1_21.{ec_u} C) (ec85159_2877_1_87.{ec_u} C (ec85159_2877_1_50.{ec_u} C) ec85159_2877_1_31 (ec85159_2877_1_108.{ec_u} C)) (ec85159_2877_1_283.{ec_u} C (ec85159_2877_1_356.{ec_u} C))) (ec85159_2877_1_283.{ec_u} C (ec85159_2877_1_326.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_2877_1_360.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_276.{ec_u} C (ec85159_2877_1_325.{ec_u} C (ec85159_2877_1_277.{ec_u} C (ec85159_2877_1_278.{ec_u} C (@ec85159_2877_1_263.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec85159_2877_1_245.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_339.{ec_u} C))) (ec85159_2877_1_342.{ec_u} C)) (ec85159_2877_1_336.{ec_u} C)))

@[reducible, expose] noncomputable def ec85159_2877_1_361.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_212.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_2877_1_212.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_212.{ec_u} C) (ec85159_2877_1_39.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec85159_2877_1_264.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@ec85159_2877_1_291.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_2877_1_291.{ec_u} C (ec85159_2877_1_33.{ec_u} C) (ec85159_2877_1_286.{ec_u} C (ec85159_2877_1_43.{ec_u} C) ec85159_2877_1_19 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_2877_1_320.{ec_u} C)) (ec85159_2877_1_289.{ec_u} C (ec85159_2877_1_281.{ec_u} C (ec85159_2877_1_267.{ec_u} C (ec85159_2877_1_222.{ec_u} C (ec85159_2877_1_345.{ec_u} C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_2877_1_280.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_297.{ec_u} C (ec85159_2877_1_333.{ec_u} C (@ec85159_2877_1_282.{ec_u} C (ec85159_2877_1_40.{ec_u} C) (@ec85159_2877_1_272.{ec_u} C (ec85159_2877_1_40.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85159_2877_1_227.{ec_u} C (ec85159_2877_1_40.{ec_u} C) (ec85159_2877_1_39.{ec_u} C) (ec85159_2877_1_210.{ec_u} C))))) (ec85159_2877_1_332.{ec_u} C)) (@ec85159_2877_1_290.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_2877_1_290.{ec_u} C (ec85159_2877_1_23.{ec_u} C) (ec85159_2877_1_286.{ec_u} C (ec85159_2877_1_47.{ec_u} C) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000124000834001511) (instOfNatNat (nat_lit 1000124000834001511)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HSub.hSub.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHSub.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instSub) a b) (ec85159_2877_1_297.{ec_u} C (ec85159_2877_1_333.{ec_u} C (@ec85159_2877_1_284.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_40.{ec_u} C) (ec85159_2877_1_286.{ec_u} C (ec85159_2877_1_6.{ec_u} C (ec85159_2877_1_40.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 262258640031860251577660148) (instOfNatNat (nat_lit 262258640031860251577660148)))) fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.logAbs (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField Rat.numberField) (@ec85159_2877_1_284.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_2877_1_291.{ec_u} C (ec85159_2877_1_18.{ec_u} C) (ec85159_2877_1_286.{ec_u} C (ec85159_2877_1_46.{ec_u} C) ec85159_2877_1_14 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.det) (ec85159_2877_1_354.{ec_u} C)) (@ec85159_2877_1_291.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec85159_2877_1_282.{ec_u} C (ec85159_2877_1_24.{ec_u} C) (@ec85159_2877_1_272.{ec_u} C (ec85159_2877_1_24.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85159_2877_1_227.{ec_u} C (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_39.{ec_u} C) (@ec85159_2877_1_205.{ec_u} C (ec85159_2877_1_40.{ec_u} C) (ec85159_2877_1_180.{ec_u} C))))) (ec85159_2877_1_320.{ec_u} C))))) (ec85159_2877_1_332.{ec_u} C))) (ec85159_2877_1_297.{ec_u} C (@ec85159_2877_1_284.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_53.{ec_u} C) (@ec85159_2877_1_291.{ec_u} C (ec85159_2877_1_58.{ec_u} C) (ec85159_2877_1_286.{ec_u} C (ec85159_2877_1_5.{ec_u} C (ec85159_2877_1_58.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 284519015526232625500770911) (instOfNatNat (nat_lit 284519015526232625500770911)))) fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.cost) (ec85159_2877_1_354.{ec_u} C)) (@ec85159_2877_1_291.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_2877_1_282.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec85159_2877_1_272.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85159_2877_1_227.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_39.{ec_u} C) (@ec85159_2877_1_191.{ec_u} C (ec85159_2877_1_40.{ec_u} C) (ec85159_2877_1_302.{ec_u} C))))) (ec85159_2877_1_320.{ec_u} C))) (ec85159_2877_1_332.{ec_u} C))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_2877_1_212.{ec_u} C) (@ec85159_2877_1_237.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_2877_1_237.{ec_u} C (ec85159_2877_1_37.{ec_u} C) (ec85159_2877_1_226.{ec_u} C (ec85159_2877_1_48.{ec_u} C) ec85159_2877_1_16 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (@ec85159_2877_1_228.{ec_u} C (ec85159_2877_1_40.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_226.{ec_u} C (ec85159_2877_1_49.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775225832663434959261219) (instOfNatNat (nat_lit 161775225832663434959261219)))) fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mean (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField Rat.numberField) (@ec85159_2877_1_229.{ec_u} C (ec85159_2877_1_40.{ec_u} C) (ec85159_2877_1_210.{ec_u} C)))) (@ec85159_2877_1_237.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_2877_1_237.{ec_u} C (ec85159_2877_1_23.{ec_u} C) (ec85159_2877_1_226.{ec_u} C (ec85159_2877_1_47.{ec_u} C) ec85159_2877_1_25 (ec85159_2877_1_110.{ec_u} C)) (ec85159_2877_1_236.{ec_u} C (ec85159_2877_1_223.{ec_u} C (ec85159_2877_1_341.{ec_u} C)))) (ec85159_2877_1_236.{ec_u} C (ec85159_2877_1_223.{ec_u} C (ec85159_2877_1_343.{ec_u} C))))))

@[reducible, expose] noncomputable def ec85159_2877_1_362.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_189.{ec_u} C (ec85159_2877_1_40.{ec_u} C) (ec85159_2877_1_361.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_363.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (ec85159_2877_1_35.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_249.{ec_u} C (ec85159_2877_1_35.{ec_u} C) (@ec85159_2877_1_255.{ec_u} C (ec85159_2877_1_52.{ec_u} C) (@ec85159_2877_1_255.{ec_u} C (ec85159_2877_1_55.{ec_u} C) (@ec85159_2877_1_243.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_61.{ec_u} C) (@ec85159_2877_1_254.{ec_u} C (ec85159_2877_1_66.{ec_u} C) (@ec85159_2877_1_253.{ec_u} C (ec85159_2877_1_72.{ec_u} C) (ec85159_2877_1_244.{ec_u} C (ec85159_2877_1_78.{ec_u} C) ec85159_2877_1_15 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet) (ec85159_2877_1_250.{ec_u} C (ec85159_2877_1_352.{ec_u} C))) (ec85159_2877_1_252.{ec_u} C (ec85159_2877_1_240.{ec_u} C (ec85159_2877_1_214.{ec_u} C (ec85159_2877_1_197.{ec_u} C (ec85159_2877_1_185.{ec_u} C (ec85159_2877_1_168.{ec_u} C (ec85159_2877_1_318.{ec_u} C)))))))) (ec85159_2877_1_248.{ec_u} C (ec85159_2877_1_241.{ec_u} C (ec85159_2877_1_215.{ec_u} C (ec85159_2877_1_199.{ec_u} C (ec85159_2877_1_184.{ec_u} C (@ec85159_2877_1_154.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_308.{ec_u} C)))))))) (ec85159_2877_1_353.{ec_u} C)) (ec85159_2877_1_259.{ec_u} C (ec85159_2877_1_275.{ec_u} C (ec85159_2877_1_279.{ec_u} C ec85159_2877_1_25 (ec85159_2877_1_110.{ec_u} C)) (ec85159_2877_1_251.{ec_u} C (ec85159_2877_1_238.{ec_u} C (ec85159_2877_1_350.{ec_u} C)))) (ec85159_2877_1_259.{ec_u} C (@ec85159_2877_1_253.{ec_u} C (ec85159_2877_1_23.{ec_u} C) (ec85159_2877_1_244.{ec_u} C (ec85159_2877_1_42.{ec_u} C) ec85159_2877_1_34 (ec85159_2877_1_56.{ec_u} C)) (ec85159_2877_1_258.{ec_u} C (@ec85159_2877_1_253.{ec_u} C (ec85159_2877_1_21.{ec_u} C) (ec85159_2877_1_244.{ec_u} C (ec85159_2877_1_50.{ec_u} C) ec85159_2877_1_31 (ec85159_2877_1_108.{ec_u} C)) (ec85159_2877_1_321.{ec_u} C (ec85159_2877_1_319.{ec_u} C (ec85159_2877_1_319.{ec_u} C (ec85159_2877_1_319.{ec_u} C (ec85159_2877_1_319.{ec_u} C (ec85159_2877_1_319.{ec_u} C (ec85159_2877_1_319.{ec_u} C (ec85159_2877_1_319.{ec_u} C (ec85159_2877_1_319.{ec_u} C (ec85159_2877_1_348.{ec_u} C))))))))))) (ec85159_2877_1_321.{ec_u} C (ec85159_2877_1_348.{ec_u} C)))) (ec85159_2877_1_259.{ec_u} C (ec85159_2877_1_275.{ec_u} C (ec85159_2877_1_279.{ec_u} C ec85159_2877_1_20 (ec85159_2877_1_89.{ec_u} C)) (ec85159_2877_1_353.{ec_u} C)) (ec85159_2877_1_251.{ec_u} C (ec85159_2877_1_238.{ec_u} C (ec85159_2877_1_216.{ec_u} C (ec85159_2877_1_198.{ec_u} C (ec85159_2877_1_182.{ec_u} C (ec85159_2877_1_171.{ec_u} C (ec85159_2877_1_329.{ec_u} C))))))))))) (@ec85159_2877_1_249.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_2877_1_249.{ec_u} C (ec85159_2877_1_26.{ec_u} C) (ec85159_2877_1_244.{ec_u} C (ec85159_2877_1_45.{ec_u} C) ec85159_2877_1_27 (ec85159_2877_1_90.{ec_u} C)) (@ec85159_2877_1_242.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_347.{ec_u} C))) (@ec85159_2877_1_253.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_2877_1_253.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_248.{ec_u} C (ec85159_2877_1_339.{ec_u} C)) (ec85159_2877_1_250.{ec_u} C (ec85159_2877_1_324.{ec_u} C))) (ec85159_2877_1_250.{ec_u} C (ec85159_2877_1_314.{ec_u} C))))

@[reducible, expose] noncomputable def ec85159_2877_1_364.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_254.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec85159_2877_1_363.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_365.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_364.{ec_u} C (ec85159_2877_1_252.{ec_u} C (ec85159_2877_1_234.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_2877_1_366.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_235.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (ec85159_2877_1_365.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_367.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_235.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_235.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (ec85159_2877_1_366.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_368.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_235.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_367.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_235.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@ec85159_2877_1_270.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_2877_1_270.{ec_u} C (ec85159_2877_1_33.{ec_u} C) (ec85159_2877_1_262.{ec_u} C (ec85159_2877_1_43.{ec_u} C) ec85159_2877_1_19 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_2877_1_317.{ec_u} C)) (ec85159_2877_1_271.{ec_u} C (ec85159_2877_1_257.{ec_u} C (ec85159_2877_1_352.{ec_u} C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_2877_1_256.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_277.{ec_u} C (ec85159_2877_1_273.{ec_u} C (ec85159_2877_1_261.{ec_u} C (ec85159_2877_1_234.{ec_u} C))) (ec85159_2877_1_317.{ec_u} C)) (ec85159_2877_1_276.{ec_u} C (ec85159_2877_1_287.{ec_u} C (ec85159_2877_1_292.{ec_u} C ec85159_2877_1_20 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instAdd) a b) (ec85159_2877_1_276.{ec_u} C (ec85159_2877_1_325.{ec_u} C (@ec85159_2877_1_263.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_2877_1_245.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_347.{ec_u} C)))) (ec85159_2877_1_360.{ec_u} C (ec85159_2877_1_277.{ec_u} C (ec85159_2877_1_278.{ec_u} C (@ec85159_2877_1_270.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec85159_2877_1_263.{ec_u} C (ec85159_2877_1_24.{ec_u} C) (@ec85159_2877_1_245.{ec_u} C (ec85159_2877_1_24.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@ec85159_2877_1_221.{ec_u} C (ec85159_2877_1_24.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@ec85159_2877_1_204.{ec_u} C (ec85159_2877_1_24.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_307.{ec_u} C))))) (ec85159_2877_1_342.{ec_u} C)) (ec85159_2877_1_317.{ec_u} C)) (ec85159_2877_1_336.{ec_u} C))))) (ec85159_2877_1_360.{ec_u} C (ec85159_2877_1_277.{ec_u} C (ec85159_2877_1_273.{ec_u} C (ec85159_2877_1_261.{ec_u} C (ec85159_2877_1_240.{ec_u} C (ec85159_2877_1_214.{ec_u} C (ec85159_2877_1_197.{ec_u} C (ec85159_2877_1_185.{ec_u} C (ec85159_2877_1_168.{ec_u} C (ec85159_2877_1_142.{ec_u} C)))))))) (ec85159_2877_1_317.{ec_u} C)))))))

@[reducible, expose] noncomputable def ec85159_2877_1_369.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_211.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec85159_2877_1_211.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_368.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_370.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_211.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_358.{ec_u} C (ec85159_2877_1_369.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_371.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_195.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_207.{ec_u} C (ec85159_2877_1_370.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_372.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_195.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_357.{ec_u} C (ec85159_2877_1_371.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_373.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_194.{ec_u} C (ec85159_2877_1_372.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_374.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_186.{ec_u} C (ec85159_2877_1_373.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_375.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_374.{ec_u} C (ec85159_2877_1_362.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_376.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_186.{ec_u} C (ec85159_2877_1_194.{ec_u} C (ec85159_2877_1_357.{ec_u} C (ec85159_2877_1_207.{ec_u} C (ec85159_2877_1_358.{ec_u} C (ec85159_2877_1_225.{ec_u} C (ec85159_2877_1_217.{ec_u} C (@ec85159_2877_1_231.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec85159_2877_1_219.{ec_u} C (ec85159_2877_1_32.{ec_u} C) ec85159_2877_1_13 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole) (ec85159_2877_1_355.{ec_u} C))) (ec85159_2877_1_225.{ec_u} C (ec85159_2877_1_220.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_2877_1_211.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_355.{ec_u} C) (ec85159_2877_1_219.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) ec85159_2877_1_29 (ec85159_2877_1_73.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec85159_2877_1_211.{ec_u} C))) (ec85159_2877_1_217.{ec_u} C (@ec85159_2877_1_233.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_2877_1_233.{ec_u} C (ec85159_2877_1_37.{ec_u} C) (ec85159_2877_1_219.{ec_u} C (ec85159_2877_1_48.{ec_u} C) ec85159_2877_1_16 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (@ec85159_2877_1_231.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_219.{ec_u} C (ec85159_2877_1_36.{ec_u} C) ec85159_2877_1_28 (ec85159_2877_1_59.{ec_u} C)) (ec85159_2877_1_355.{ec_u} C))) (@ec85159_2877_1_218.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_350.{ec_u} C)))))))))) (ec85159_2877_1_375.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_377.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_181.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_186.{ec_u} C (ec85159_2877_1_194.{ec_u} C (ec85159_2877_1_357.{ec_u} C (ec85159_2877_1_202.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_2877_1_195.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_2877_1_201.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_2877_1_208.{ec_u} C (ec85159_2877_1_18.{ec_u} C) (ec85159_2877_1_200.{ec_u} C (ec85159_2877_1_46.{ec_u} C) ec85159_2877_1_14 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.det) (ec85159_2877_1_206.{ec_u} C (ec85159_2877_1_349.{ec_u} C))) (@ec85159_2877_1_208.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (@ec85159_2877_1_203.{ec_u} C (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_307.{ec_u} C)) (ec85159_2877_1_309.{ec_u} C))) (ec85159_2877_1_200.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) ec85159_2877_1_29 (ec85159_2877_1_73.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec85159_2877_1_195.{ec_u} C))))) (ec85159_2877_1_376.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_378.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_166.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_166.{ec_u} C) (ec85159_2877_1_24.{ec_u} C) (ec85159_2877_1_377.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_379.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_149.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_378.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_380.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_149.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_158.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_2877_1_149.{ec_u} C) (@ec85159_2877_1_165.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_2877_1_153.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_35.{ec_u} C) (@ec85159_2877_1_163.{ec_u} C (ec85159_2877_1_52.{ec_u} C) (@ec85159_2877_1_163.{ec_u} C (ec85159_2877_1_55.{ec_u} C) (@ec85159_2877_1_164.{ec_u} C (ec85159_2877_1_61.{ec_u} C) (@ec85159_2877_1_165.{ec_u} C (ec85159_2877_1_66.{ec_u} C) (@ec85159_2877_1_160.{ec_u} C (ec85159_2877_1_72.{ec_u} C) (ec85159_2877_1_157.{ec_u} C (ec85159_2877_1_78.{ec_u} C) ec85159_2877_1_15 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Jet) (ec85159_2877_1_340.{ec_u} C)) (ec85159_2877_1_162.{ec_u} C (ec85159_2877_1_318.{ec_u} C))) (ec85159_2877_1_322.{ec_u} C)) (ec85159_2877_1_338.{ec_u} C)) (ec85159_2877_1_172.{ec_u} C (ec85159_2877_1_177.{ec_u} C (ec85159_2877_1_179.{ec_u} C ec85159_2877_1_25 (ec85159_2877_1_110.{ec_u} C)) (ec85159_2877_1_159.{ec_u} C (ec85159_2877_1_327.{ec_u} C))) (ec85159_2877_1_172.{ec_u} C (@ec85159_2877_1_160.{ec_u} C (ec85159_2877_1_23.{ec_u} C) (ec85159_2877_1_157.{ec_u} C (ec85159_2877_1_42.{ec_u} C) ec85159_2877_1_34 (ec85159_2877_1_56.{ec_u} C)) (ec85159_2877_1_170.{ec_u} C (@ec85159_2877_1_160.{ec_u} C (ec85159_2877_1_21.{ec_u} C) (ec85159_2877_1_157.{ec_u} C (ec85159_2877_1_50.{ec_u} C) ec85159_2877_1_31 (ec85159_2877_1_108.{ec_u} C)) (ec85159_2877_1_305.{ec_u} C (ec85159_2877_1_304.{ec_u} C (ec85159_2877_1_304.{ec_u} C (ec85159_2877_1_304.{ec_u} C (ec85159_2877_1_304.{ec_u} C (ec85159_2877_1_304.{ec_u} C (ec85159_2877_1_304.{ec_u} C (ec85159_2877_1_304.{ec_u} C (ec85159_2877_1_304.{ec_u} C (ec85159_2877_1_337.{ec_u} C))))))))))) (ec85159_2877_1_305.{ec_u} C (ec85159_2877_1_337.{ec_u} C)))) (ec85159_2877_1_172.{ec_u} C (ec85159_2877_1_177.{ec_u} C (ec85159_2877_1_179.{ec_u} C ec85159_2877_1_20 (ec85159_2877_1_89.{ec_u} C)) (ec85159_2877_1_338.{ec_u} C)) (ec85159_2877_1_159.{ec_u} C (ec85159_2877_1_329.{ec_u} C)))))) (ec85159_2877_1_313.{ec_u} C)) (ec85159_2877_1_162.{ec_u} C (ec85159_2877_1_142.{ec_u} C)))) (ec85159_2877_1_379.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_381.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_149.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_158.{ec_u} C (ec85159_2877_1_158.{ec_u} C (ec85159_2877_1_161.{ec_u} C (ec85159_2877_1_313.{ec_u} C) (ec85159_2877_1_268.{ec_u} C)) (ec85159_2877_1_155.{ec_u} C)) (ec85159_2877_1_380.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_382.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_149.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_158.{ec_u} C (ec85159_2877_1_158.{ec_u} C (ec85159_2877_1_161.{ec_u} C (@ec85159_2877_1_164.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@ec85159_2877_1_160.{ec_u} C (ec85159_2877_1_18.{ec_u} C) (ec85159_2877_1_157.{ec_u} C (ec85159_2877_1_46.{ec_u} C) ec85159_2877_1_14 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.det) (ec85159_2877_1_340.{ec_u} C)) (ec85159_2877_1_322.{ec_u} C)) (ec85159_2877_1_268.{ec_u} C)) (ec85159_2877_1_155.{ec_u} C)) (ec85159_2877_1_381.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_383.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_130.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_130.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_382.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_384.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_114.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_114.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_383.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_385.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_2877_1_103.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_2877_1_384.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_386.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_105.{ec_u} C (@ec85159_2877_1_103.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (ec85159_2877_1_121.{ec_u} C (@ec85159_2877_1_127.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_2877_1_127.{ec_u} C (ec85159_2877_1_33.{ec_u} C) (ec85159_2877_1_122.{ec_u} C (ec85159_2877_1_43.{ec_u} C) ec85159_2877_1_19 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) ↦ @LT.lt.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) instLTNat a b) (ec85159_2877_1_266.{ec_u} C)) (ec85159_2877_1_126.{ec_u} C (@ec85159_2877_1_109.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_316.{ec_u} C))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec85159_2877_1_115.{ec_u} C) (ec85159_2877_1_121.{ec_u} C (@ec85159_2877_1_128.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec85159_2877_1_122.{ec_u} C (ec85159_2877_1_32.{ec_u} C) ec85159_2877_1_13 fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Whole) (ec85159_2877_1_328.{ec_u} C))) (ec85159_2877_1_121.{ec_u} C (@ec85159_2877_1_129.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_2877_1_129.{ec_u} C (ec85159_2877_1_37.{ec_u} C) (ec85159_2877_1_122.{ec_u} C (ec85159_2877_1_48.{ec_u} C) ec85159_2877_1_16 fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (@ec85159_2877_1_128.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_122.{ec_u} C (ec85159_2877_1_36.{ec_u} C) ec85159_2877_1_28 (ec85159_2877_1_59.{ec_u} C)) (ec85159_2877_1_328.{ec_u} C))) (@ec85159_2877_1_120.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_2877_1_111.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_294.{ec_u} C)))))))) (ec85159_2877_1_385.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_387.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_105.{ec_u} C (@ec85159_2877_1_103.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_113.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@ec85159_2877_1_144.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec85159_2877_1_144.{ec_u} C (ec85159_2877_1_32.{ec_u} C) (@ec85159_2877_1_148.{ec_u} C (ec85159_2877_1_44.{ec_u} C) (@ec85159_2877_1_147.{ec_u} C (ec85159_2877_1_57.{ec_u} C) (@ec85159_2877_1_146.{ec_u} C (ec85159_2877_1_60.{ec_u} C) (@ec85159_2877_1_146.{ec_u} C (ec85159_2877_1_67.{ec_u} C) (@ec85159_2877_1_148.{ec_u} C (ec85159_2877_1_71.{ec_u} C) (ec85159_2877_1_138.{ec_u} C (ec85159_2877_1_5.{ec_u} C (ec85159_2877_1_71.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 284518996526047624893770240) (instOfNatNat (nat_lit 284518996526047624893770240)))) fun (x : C) ↦ OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World.Pair) (ec85159_2877_1_334.{ec_u} C)) (ec85159_2877_1_143.{ec_u} C (ec85159_2877_1_135.{ec_u} C (@ec85159_2877_1_112.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_96.{ec_u} C))))) (ec85159_2877_1_143.{ec_u} C (ec85159_2877_1_135.{ec_u} C (@ec85159_2877_1_104.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C))))) (@ec85159_2877_1_147.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_2877_1_147.{ec_u} C (ec85159_2877_1_23.{ec_u} C) (ec85159_2877_1_138.{ec_u} C (ec85159_2877_1_47.{ec_u} C) ec85159_2877_1_25 (ec85159_2877_1_110.{ec_u} C)) (ec85159_2877_1_145.{ec_u} C (ec85159_2877_1_136.{ec_u} C (ec85159_2877_1_116.{ec_u} C (ec85159_2877_1_294.{ec_u} C))))) (ec85159_2877_1_145.{ec_u} C (ec85159_2877_1_136.{ec_u} C (ec85159_2877_1_116.{ec_u} C (ec85159_2877_1_301.{ec_u} C)))))) (ec85159_2877_1_344.{ec_u} C (ec85159_2877_1_150.{ec_u} C (ec85159_2877_1_167.{ec_u} C (ec85159_2877_1_173.{ec_u} C ec85159_2877_1_31 (ec85159_2877_1_108.{ec_u} C)) (ec85159_2877_1_344.{ec_u} C (ec85159_2877_1_138.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) ec85159_2877_1_17 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) c) Nat.instOne)))) (ec85159_2877_1_334.{ec_u} C)))) (ec85159_2877_1_247.{ec_u} C)) (ec85159_2877_1_293.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_2877_1_131.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_2877_1_293.{ec_u} C) (ec85159_2877_1_247.{ec_u} C))))) (ec85159_2877_1_386.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_388.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_80.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_2877_1_387.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_389.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_88.{ec_u} C (ec85159_2877_1_86.{ec_u} C (ec85159_2877_1_100.{ec_u} C (ec85159_2877_1_298.{ec_u} C (ec85159_2877_1_359.{ec_u} C (ec85159_2877_1_306.{ec_u} C))) (ec85159_2877_1_285.{ec_u} C (ec85159_2877_1_93.{ec_u} C (ec85159_2877_1_79.{ec_u} C))))) (ec85159_2877_1_388.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_390.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_88.{ec_u} C (ec85159_2877_1_86.{ec_u} C (ec85159_2877_1_100.{ec_u} C (ec85159_2877_1_298.{ec_u} C (ec85159_2877_1_359.{ec_u} C (ec85159_2877_1_101.{ec_u} C (@ec85159_2877_1_94.{ec_u} C (ec85159_2877_1_23.{ec_u} C) (ec85159_2877_1_87.{ec_u} C (ec85159_2877_1_47.{ec_u} C) ec85159_2877_1_20 (ec85159_2877_1_89.{ec_u} C)) (ec85159_2877_1_306.{ec_u} C)) (ec85159_2877_1_300.{ec_u} C)))) (ec85159_2877_1_288.{ec_u} C))) (ec85159_2877_1_389.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_391.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_88.{ec_u} C (ec85159_2877_1_86.{ec_u} C (ec85159_2877_1_100.{ec_u} C (ec85159_2877_1_298.{ec_u} C (ec85159_2877_1_91.{ec_u} C ec85159_2877_1_29 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instZero))) (ec85159_2877_1_288.{ec_u} C))) (ec85159_2877_1_390.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_392.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_88.{ec_u} C (ec85159_2877_1_86.{ec_u} C (ec85159_2877_1_100.{ec_u} C (ec85159_2877_1_298.{ec_u} C (ec85159_2877_1_91.{ec_u} C ec85159_2877_1_17 fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instOne))) (ec85159_2877_1_300.{ec_u} C))) (ec85159_2877_1_391.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_393.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_88.{ec_u} C (ec85159_2877_1_86.{ec_u} C (ec85159_2877_1_100.{ec_u} C (ec85159_2877_1_298.{ec_u} C (ec85159_2877_1_285.{ec_u} C (ec85159_2877_1_356.{ec_u} C))) (ec85159_2877_1_306.{ec_u} C))) (ec85159_2877_1_392.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_394.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_88.{ec_u} C (ec85159_2877_1_86.{ec_u} C (ec85159_2877_1_100.{ec_u} C (ec85159_2877_1_298.{ec_u} C (ec85159_2877_1_285.{ec_u} C (ec85159_2877_1_311.{ec_u} C))) (ec85159_2877_1_306.{ec_u} C))) (ec85159_2877_1_393.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_395.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_88.{ec_u} C (ec85159_2877_1_86.{ec_u} C (ec85159_2877_1_100.{ec_u} C (ec85159_2877_1_298.{ec_u} C (ec85159_2877_1_285.{ec_u} C (ec85159_2877_1_315.{ec_u} C))) (ec85159_2877_1_306.{ec_u} C))) (ec85159_2877_1_394.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_396.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_88.{ec_u} C (ec85159_2877_1_86.{ec_u} C (ec85159_2877_1_323.{ec_u} C (ec85159_2877_1_311.{ec_u} C))) (ec85159_2877_1_395.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_397.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_80.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_2877_1_88.{ec_u} C (ec85159_2877_1_86.{ec_u} C (ec85159_2877_1_323.{ec_u} C (ec85159_2877_1_315.{ec_u} C))) (ec85159_2877_1_396.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_398.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_74.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_74.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_397.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_399.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_68.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_68.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_398.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_400.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_62.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_62.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_399.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_401.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_54.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_54.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_2877_1_400.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_402.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_38.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_38.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_401.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_403.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_2877_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_2877_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_2877_1_402.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_2877_1_404.{ec_u} :
    (C : Type ec_u) → (∀ (c : C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_2877_1_403.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.std.{ec_u} C c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec85159_2877_1_403.{ec_u} C)) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec85159_2877_1_403.{ec_u} C)

variable (M)

@[reducible, expose] noncomputable def ec85159_4372_1_0 :
    OfNat.{0} Nat (nat_lit 0) → Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0)

@[reducible, expose] noncomputable def ec85159_4372_1_1.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_2.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

theorem ec85159_4372_1_3 :
    ∀ {a₁ a₂ : Prop} (f : Prop → Prop), @Eq.{1} Prop a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Prop Prop

@[reducible, expose] noncomputable def ec85159_4372_1_4.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_5 :
    Rat → Real :=
  @OAI.NumberTheory.Transcendence.Arith.height.{0} Rat Rat.instField Rat.instCharZero

@[reducible, expose] noncomputable def ec85159_4372_1_6.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_7.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_8.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_9.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_10.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_11.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_12.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_13.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_8.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_14.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_7.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_15 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000106000709001300) (instOfNatNat (nat_lit 1000106000709001300)))

@[reducible, expose] noncomputable def ec85159_4372_1_16 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))

@[reducible, expose] noncomputable def ec85159_4372_1_17 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467)))

@[reducible, expose] noncomputable def ec85159_4372_1_18.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_4.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_19 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000120000803001457) (instOfNatNat (nat_lit 1000120000803001457)))

@[reducible, expose] noncomputable def ec85159_4372_1_20.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_8.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_21 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 595495112736654585685582174) (instOfNatNat (nat_lit 595495112736654585685582174)))

@[reducible, expose] noncomputable def ec85159_4372_1_22 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))

@[reducible, expose] noncomputable def ec85159_4372_1_23 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000119000788001423) (instOfNatNat (nat_lit 1000119000788001423)))

@[reducible, expose] noncomputable def ec85159_4372_1_24 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 284518996526047624893770240) (instOfNatNat (nat_lit 284518996526047624893770240)))

@[reducible, expose] noncomputable def ec85159_4372_1_25.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_6.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_26 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 370129009567838742803073160) (instOfNatNat (nat_lit 370129009567838742803073160)))

@[reducible, expose] noncomputable def ec85159_4372_1_27 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)

@[reducible, expose] noncomputable def ec85159_4372_1_28.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_8.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_29.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_7.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_30 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000449) (instOfNatNat (nat_lit 1000114000449)))

@[reducible, expose] noncomputable def ec85159_4372_1_31.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_4.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_32.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_1.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_1.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_33 :
    Rat → Rat → Rat :=
  @HMul.hMul.{0, 0, 0} Rat Rat Rat (@instHMul.{0} Rat Rat.instMul)

@[reducible, expose] noncomputable def ec85159_4372_1_34 :
    Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)

@[reducible, expose] noncomputable def ec85159_4372_1_35 :
    Rat → Rat → Rat :=
  @HAdd.hAdd.{0, 0, 0} Rat Rat Rat (@instHAdd.{0} Rat Rat.instAdd)

@[reducible, expose] noncomputable def ec85159_4372_1_36.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_10.{ec_u} C (ec85159_4372_1_1.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_37.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_8.{ec_u} C (ec85159_4372_1_25.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_38.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_8.{ec_u} C (ec85159_4372_1_28.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_39.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_4.{ec_u} C (ec85159_4372_1_31.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_40.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_7.{ec_u} C (ec85159_4372_1_29.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_41.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_8.{ec_u} C (ec85159_4372_1_20.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_42.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_36.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_36.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_36.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_43.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_36.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_36.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_44.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_9.{ec_u} C (ec85159_4372_1_36.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_45.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_7.{ec_u} C (ec85159_4372_1_41.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_46.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_4.{ec_u} C (ec85159_4372_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_47.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) ↦ @Neg.neg.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instNeg a

@[reducible, expose] noncomputable def ec85159_4372_1_48.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instZero)

@[reducible, expose] noncomputable def ec85159_4372_1_49.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_44.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_44.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_50.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_44.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_44.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_44.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_51.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (nat_lit 1) (@One.toOfNat1.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instOne)

@[reducible, expose] noncomputable def ec85159_4372_1_52.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_44.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_44.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_44.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_53.{ec_u} :
    (C : Type ec_u) → (x : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x → Real :=
  fun (C : Type ec_u) (x : C) ↦ @OAI.NumberTheory.Transcendence.Arith.height.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) x) Rat.instField (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree._proof_1.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (fun (c : C) ↦ Rat.instField) (fun (c : C) ↦ Rat.numberField) x)

@[reducible, expose] noncomputable def ec85159_4372_1_54.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_44.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_49.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_55.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_44.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_44.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_52.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_56.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_44.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_44.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_52.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_57.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_44.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_44.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_50.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_58.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_44.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_44.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_50.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_59.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_9.{ec_u} C (ec85159_4372_1_44.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_60.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_2.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_44.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_61.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_4.{ec_u} C (ec85159_4372_1_45.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_62.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_4.{ec_u} C (ec85159_4372_1_46.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_63.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_60.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_60.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_60.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_64.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_59.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_59.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_59.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_65.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_60.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_60.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_66.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_60.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_60.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_60.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_67.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_36.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_36.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_1.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_68.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_59.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_59.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_59.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_69.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_62.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_70.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_60.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_60.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_66.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_71.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_6.{ec_u} C (ec85159_4372_1_61.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_72.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_60.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_60.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_66.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_73.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_59.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_59.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_74.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_60.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_60.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_66.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_75.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_60.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_60.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_63.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_76.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_60.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_77.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_12.{ec_u} C (ec85159_4372_1_59.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_78.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_12.{ec_u} C (ec85159_4372_1_60.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_79.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_9.{ec_u} C (ec85159_4372_1_60.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_80.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_59.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_59.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_64.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_81.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_77.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_77.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_82.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_77.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_77.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_77.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_83.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_78.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_78.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_78.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_84.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_76.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_76.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_76.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_85.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_79.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_79.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_79.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_86.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_77.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_77.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_77.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_87.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_6.{ec_u} C (ec85159_4372_1_69.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_88.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_6.{ec_u} C (ec85159_4372_1_71.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_89.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_77.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_77.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_86.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_90.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_78.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_78.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_78.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_91.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_78.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_78.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_92.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_77.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_77.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_86.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_93.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_79.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_79.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_94.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_77.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_77.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_86.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_95.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_76.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_76.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_96.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_9.{ec_u} C (ec85159_4372_1_76.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_97.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_12.{ec_u} C (ec85159_4372_1_78.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_98.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_77.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_99.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_10.{ec_u} C (ec85159_4372_1_77.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_100.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_10.{ec_u} C (ec85159_4372_1_79.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_101.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_77.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_77.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_89.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_102.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_77.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_77.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_89.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_103.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_79.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_79.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_85.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_104.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_96.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_105.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_100.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_100.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_100.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_106.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_100.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_107.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_97.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_97.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_108.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_96.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_96.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_96.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_109.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_98.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_98.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_98.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_110.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_96.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_96.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_111.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_97.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_112.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_100.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_113.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_7.{ec_u} C (ec85159_4372_1_88.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_114.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_99.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_99.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_99.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_115.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_7.{ec_u} C (ec85159_4372_1_87.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_116.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_96.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_96.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_96.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_4372_1_96.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_117.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_96.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_118.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_100.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_100.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_119.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_96.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_96.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_120.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_100.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_100.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_121.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_100.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_100.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_100.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_4372_1_100.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_122.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_97.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_123.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_44.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_58.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_43.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_124.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_107.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_125.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_120.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_126.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_120.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_127.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_107.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_128.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_107.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_129.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_106.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_130.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_104.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_131.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_107.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_132.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_106.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_133.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_97.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_97.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_111.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_134.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_112.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_135.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_119.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_136.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_104.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_137.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_96.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_104.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_138.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_106.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_139.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_12.{ec_u} C (ec85159_4372_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_140.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_10.{ec_u} C (ec85159_4372_1_100.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_141.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_99.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_142.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_10.{ec_u} C (ec85159_4372_1_96.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_143.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_97.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_144.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_98.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_145.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_98.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_98.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_109.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_146.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_127.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_147.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_99.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_99.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_114.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_148.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_99.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_99.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_114.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_149.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_97.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_97.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_127.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_150.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_100.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_105.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_151.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_144.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_152.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_143.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_143.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_143.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_153.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_139.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_139.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_139.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_154.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_142.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_142.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_155.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_141.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_141.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_141.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_156.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_142.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_142.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_142.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_157.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_140.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_140.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_140.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_158.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_144.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_159.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_144.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_144.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_160.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_144.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_144.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_161.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@instHAdd.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instAdd) a b

@[reducible, expose] noncomputable def ec85159_4372_1_162.{ec_u} :
    (C : Type ec_u) → (c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c :=
  fun (C : Type ec_u) (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) c) Rat.instMul) a b

@[reducible, expose] noncomputable def ec85159_4372_1_163.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_157.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_164.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_142.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_142.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_142.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_142.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_165.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_158.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_166.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_140.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_167.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_159.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_168.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_139.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_139.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_169.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_141.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_141.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_170.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_158.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_171.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_158.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_172.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_159.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_173.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_142.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_142.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_156.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_174.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_144.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_158.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_175.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_12.{ec_u} C (ec85159_4372_1_139.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_176.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_141.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_177.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_9.{ec_u} C (ec85159_4372_1_143.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_178.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_166.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_179.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_139.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_139.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_153.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_180.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_141.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_141.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_155.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_181.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_143.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_143.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_152.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_182.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_141.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_141.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_155.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_183.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_176.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_176.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_176.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_184.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_177.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_177.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_177.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_185.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_176.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_176.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_186.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_176.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_187.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_44.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_57.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) (ec85159_4372_1_67.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_188.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_176.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_176.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_176.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.or.{ec_u} C (ec85159_4372_1_176.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_189.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_176.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_176.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_190.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_176.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_191.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_175.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_175.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_175.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_192.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_59.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_80.{ec_u} C (@ec85159_4372_1_49.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_193.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_190.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_194.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_189.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_195.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_175.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_175.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_175.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_196.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_189.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_197.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_176.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_176.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_198.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_190.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_199.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_175.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_175.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_200.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_190.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_201.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_189.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_202.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_177.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_177.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_203.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_9.{ec_u} C (ec85159_4372_1_177.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_204.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_176.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_205.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_175.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_206.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_177.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_177.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_184.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_207.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_176.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_183.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_208.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_177.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_177.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_184.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_209.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_193.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_210.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_176.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_183.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_211.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_176.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_183.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_212.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_175.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_175.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_191.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_213.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_203.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_203.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_214.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_203.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_203.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_215.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_203.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_203.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_203.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_4372_1_203.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_216.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_204.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_204.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_204.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_217.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_205.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_205.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_218.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_203.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_203.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_203.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_219.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_205.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_205.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_205.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_220.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_203.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_221.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_205.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_205.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_205.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_222.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_203.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_223.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_205.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_205.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_221.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_224.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_220.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_225.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_204.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec85159_4372_1_204.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_226.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_220.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_227.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_214.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_228.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_214.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_229.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_204.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_230.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_205.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_205.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_221.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_231.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_205.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_205.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_219.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_232.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_205.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_205.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_221.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_233.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_205.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_205.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_221.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_234.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_205.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_205.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_221.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_235.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_220.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_236.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_10.{ec_u} C (ec85159_4372_1_203.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_237.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_204.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_238.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_9.{ec_u} C (ec85159_4372_1_205.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_239.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_205.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_240.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_20.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_176.{ec_u} C) (ec85159_4372_1_20.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_193.{ec_u} C (ec85159_4372_1_20.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_241.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_204.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_216.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_242.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_205.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_205.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_232.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_243.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_224.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_244.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_203.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_203.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_218.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_245.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_204.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_216.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_246.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_205.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_205.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_232.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_247.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_204.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_204.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_216.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_248.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_236.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_236.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_249.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_236.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_250.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_236.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_251.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_238.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_238.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_238.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_4372_1_238.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_252.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_238.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_238.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_253.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_238.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_238.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_254.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_239.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_239.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_239.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_255.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_238.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_256.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_238.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_257.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_237.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_237.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec85159_4372_1_237.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_258.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_237.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_237.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_237.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_259.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec85159_4372_1_237.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_237.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_260.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_78.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_83.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_4372_1_65.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_261.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_79.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_103.{ec_u} C (@ec85159_4372_1_65.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_262.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_237.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_237.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_258.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_263.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_248.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_264.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_255.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_265.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_253.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_266.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_249.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_267.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_237.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_237.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_258.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_268.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_237.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_237.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_258.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_269.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_248.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_270.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_253.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_271.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_255.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_272.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_239.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_239.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_239.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_273.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_237.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_237.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_258.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_274.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_237.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_275.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_10.{ec_u} C (ec85159_4372_1_237.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_276.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_9.{ec_u} C (ec85159_4372_1_239.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_277.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_237.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_237.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_268.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_278.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_237.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_237.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_267.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_279.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_237.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_237.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_267.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_280.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_239.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_239.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_254.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_281.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_237.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_237.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_262.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_282.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_271.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_283.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_237.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_237.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_262.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_284.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_237.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_237.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_268.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_285.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_264.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_286.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_236.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_266.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_287.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_239.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_239.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_254.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_288.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_59.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_80.{ec_u} C (@ec85159_4372_1_58.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_43.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_289.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_275.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_275.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_290.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_276.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_276.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_276.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_291.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_275.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_292.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_275.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_275.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_293.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_275.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_294.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_274.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_274.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_274.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_295.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_275.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_275.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_275.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec85159_4372_1_275.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_296.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_293.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_297.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_293.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_298.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_276.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_276.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_276.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_299.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_289.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_300.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_289.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_301.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_293.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_302.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_289.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_303.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_275.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_304.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_25.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (ec85159_4372_1_25.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_255.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_25.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_305.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_9.{ec_u} C (ec85159_4372_1_276.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_306.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_11.{ec_u} C (ec85159_4372_1_274.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_307.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_301.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_308.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_276.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_276.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_290.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_309.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_125.{ec_u} C (ec85159_4372_1_93.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_310.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_276.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_276.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_290.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_311.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_275.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_296.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_312.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_274.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_274.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_294.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_313.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_274.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_274.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_294.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_314.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_274.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (ec85159_4372_1_274.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_294.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_315.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_276.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_276.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_290.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_316.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_306.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_306.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_306.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec85159_4372_1_306.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_317.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_306.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_318.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_306.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_306.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_319.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_305.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_305.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_305.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_320.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_306.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_321.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_306.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_306.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_322.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_318.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_323.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_317.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_324.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_305.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_305.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_305.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_325.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_306.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_326.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_318.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_327.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_305.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_305.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_328.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_318.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_329.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_317.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_330.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_37.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_238.{ec_u} C) (ec85159_4372_1_37.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_271.{ec_u} C (ec85159_4372_1_37.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_331.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_317.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_332.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_9.{ec_u} C (ec85159_4372_1_305.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_333.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_305.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_305.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_319.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_334.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_305.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_305.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_319.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_335.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_329.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_336.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_305.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_305.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_319.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_337.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_306.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_329.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_338.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec85159_4372_1_59.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_64.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec85159_4372_1_57.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (ec85159_4372_1_67.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_339.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_332.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec85159_4372_1_332.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_340.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec85159_4372_1_332.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_341.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec85159_4372_1_332.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_342.{ec_u} :
    (C : Type ec_u) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec85159_4372_1_332.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_343.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec85159_4372_1_332.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_344.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_332.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec85159_4372_1_332.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec85159_4372_1_332.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_345.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_343.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_346.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) (ec85159_4372_1_332.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec85159_4372_1_332.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_347.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_339.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_348.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_343.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_349.{ec_u} :
    (C : Type ec_u) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) B :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_343.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_350.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_339.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_351.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_339.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_352.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_10.{ec_u} C (ec85159_4372_1_332.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_353.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_348.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_354.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_332.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @ec85159_4372_1_349.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

@[reducible, expose] noncomputable def ec85159_4372_1_355.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_142.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_173.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_96.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

@[reducible, expose] noncomputable def ec85159_4372_1_356.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec85159_4372_1_140.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec85159_4372_1_163.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec85159_4372_1_100.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C))

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Schanuel_TensorPrice_Square
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: non-tree and assembly.

Why do wire metrics of these prices realize plane distances? Otherwise
they'd all be trees. Then separation would give an asymptotically cheap
purchase of a crossing by planar pairings; we contradict the six papers'
robust Euclidean price and mesh separator.

Square setup analogous to Tensor/Tropical/Crossing (there for different
prices, building *towards* robust Euclidean price).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor Tensor.WireGeometry
open scoped Classical

open Filter Topology
open scoped Pointwise

namespace Square

abbrev cross := diagonal.obj

end Square

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end


