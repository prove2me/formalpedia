-- Prove2me | Definitions.hex_e2.hex_79.Def_OAIQ844VE287
-- name    : OAIQ844VE287
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:44:34.354606+00:00
-- url     : https://prove2.me/theorems/e279a89a-f281-56b8-974a-30be3100d1e9
-- title:
--   Definitions bundle OAIQ844VE287 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 340 declarations of OpenAI's Lean: 304 definitions and 36 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_212`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_213`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_214`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_215`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_216`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_217`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_218`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_219`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_220`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_221`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_223`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_224`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_227`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_228`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_229`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_231`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_234`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_235`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_236`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_237`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_238`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_239`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_240`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_241`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_242`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_243`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_244`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_245`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_246`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_247`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_249`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_251`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_255`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_257`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_258`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_259`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_260`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_261`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_262`, `OAI.NumberTheory.EffectiveVojta.Clause.ec46982_6190_1_263` and 264 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_FinitePresentations`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/FinitePresentations.lean), [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`Transcendence_Eff_Finsupp`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/Finsupp.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE273`, `OAIQ844VE274` and `OAIQ844VE275` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE299` and `OAIQ844VE300`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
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
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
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
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_a7.hex_5d.Def_OAIQ844VE273
import Definitions.hex_b2.hex_7d.Def_OAIQ844VE274
import Definitions.hex_f6.hex_28.Def_OAIQ844VE275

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
@[reducible] noncomputable def ec91050_3038_1_656.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_589.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_662.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_583.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_669.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_3038_1_598.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_670.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_600.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_671.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_596.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_672.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_3038_1_597.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_673.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_3038_1_599.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_677.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) a)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_607.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_678.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_605.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_679.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_3038_1_428.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_610.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_680.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_3038_1_292.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_613.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_681.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_606.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_682.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_604.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_683.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) b) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_141.{ec_u_4} M h))) b)) M (ec91050_3038_1_141.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_608.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_684.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) ↦ ec91050_3038_1_609.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_686.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_616.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_3038_1_687.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_3038_1_303.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_3038_1_441.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_233.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_3038_1_361.{ec_u_4} M h))) ↦ ec91050_3038_1_637.{ec_u_3, ec_u_4} ι M h a b

universe u_5

universe u_6

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_FinitePresentations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

namespace Clause

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_212.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C Nat ec46982_6190_1_8 OAI.NumberTheory.EffectiveVojta.instNamedNat) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_49.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_213.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_6190_1_70 ec46982_6190_1_61) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_86.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_214.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Zero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c)) → Zero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_215.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_216.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend.{ec_u} C M F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_217.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_218.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @List.length.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_219.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Zero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → OfNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_220.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_20.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_221.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_78.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M B → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_78.{ec_u} C) B) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_209.{ec_u} C M (ec46982_6190_1_78.{ec_u} C)

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_222.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), p w → @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Exists.intro.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_223.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OfNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_224.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @List.map.{0, 0} OAI.NumberTheory.EffectiveVojta.Poly (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_225.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} {motive : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p → Prop} (t : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p), (∀ (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (h : p w), motive (@Exists.intro.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p w h)) → motive t :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Exists.casesOn.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_226.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {f g : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop) f g → ∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} Prop (f a) (g a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @congrFun'.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) Prop

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_227.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_78.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_78.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_78.{ec_u} C) (ec46982_6190_1_78.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_221.{ec_u} C M (ec46982_6190_1_78.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_228.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_229.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_78.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_93.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_78.{ec_u} C) (ec46982_6190_1_93.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_221.{ec_u} C M (ec46982_6190_1_93.{ec_u} C)

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_230.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {β : Type} {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → β), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) a₁ a₂ → @Eq.{1} β (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_231.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_38.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_104.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_38.{ec_u} C) (ec46982_6190_1_104.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_209.{ec_u} C M (ec46982_6190_1_38.{ec_u} C) (ec46982_6190_1_104.{ec_u} C)

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_232.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_230.{ec_u} C F M Prop

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_233.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop) (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_234.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{ec_u} C) fun (c : C) ↦ instNatCastNat)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_235.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_6190_1_228.{ec_u} C F ec_h0 M inst inst_1)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_236.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_6190_1_228.{ec_u} C F ec_h0 M inst inst_1)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_237.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_223.{ec_u} C F M (ec46982_6190_1_219.{ec_u} C F M (ec46982_6190_1_214.{ec_u} C M F (ec46982_6190_1_69.{ec_u} C F ec_h0)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_238.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @HAppend.hAppend.{0, 0, 0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@instHAppendOfAppend.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instAppend.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_239.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_223.{ec_u} C F M (ec46982_6190_1_219.{ec_u} C F M (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_6190_1_228.{ec_u} C F ec_h0 M inst inst_1)))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_240.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_6190_1_71 ec46982_6190_1_63) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_211.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_241.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_6190_1_70 ec46982_6190_1_61) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_213.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_242.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_78.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_93.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_78.{ec_u} C) (ec46982_6190_1_93.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_229.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_243.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Clause → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Clause ec46982_6190_1_94 ec46982_6190_1_87) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_210.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_244.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_38.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_104.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_38.{ec_u} C) (ec46982_6190_1_104.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_231.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_245.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_78.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_78.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_78.{ec_u} C) (ec46982_6190_1_78.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_227.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_246.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_216.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_247.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_238.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_248.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), p w → @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_222.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_249.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_215.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_250.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {β : Type} {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → β), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) a₁ a₂ → @Eq.{1} β (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_230.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_251.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_224.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_252.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} {motive : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p → Prop} (t : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p), (∀ (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (h : p w), motive (@Exists.intro.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p w h)) → motive t :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_225.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_253.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop) (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_233.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_254.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {f g : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop) f g → ∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} Prop (f a) (g a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_226.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_255.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C Nat ec46982_6190_1_8 OAI.NumberTheory.EffectiveVojta.instNamedNat) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (n : Nat) ↦ ec46982_6190_1_212.{ec_u} C M n

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_256.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_232.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_257.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_218.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_258.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (n : Nat) ↦ ec46982_6190_1_234.{ec_u} C M n

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_259.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_217.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_260.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_220.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_261.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_237.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_262.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_235.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_263.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_239.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_264.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_236.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_265.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_104.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_38.{ec_u} C) (ec46982_6190_1_104.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (n : Nat) ↦ ec46982_6190_1_244.{ec_u} C M (ec46982_6190_1_255.{ec_u} C M n)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_266.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_78.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_78.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_78.{ec_u} C) (ec46982_6190_1_78.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_245.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_267.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_38.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_104.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_38.{ec_u} C) (ec46982_6190_1_104.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_244.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_268.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_6190_1_71 ec46982_6190_1_63) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_240.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_269.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_6190_1_70 ec46982_6190_1_61) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_241.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_270.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Clause → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Clause ec46982_6190_1_94 ec46982_6190_1_87) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_243.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_271.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (n : Nat) ↦ ec46982_6190_1_258.{ec_u} C M n

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_272.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} {motive : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p → Prop} (t : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p), (∀ (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (h : p w), motive (@Exists.intro.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p w h)) → motive t :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_252.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_273.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_257.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_274.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_249.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_275.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop) (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_253.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_276.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_247.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_277.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {f g : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop) f g → ∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} Prop (f a) (g a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_254.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_278.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), p w → @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_248.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_279.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_256.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_280.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_246.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_281.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_104.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_38.{ec_u} C) (ec46982_6190_1_104.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (n : Nat) ↦ ec46982_6190_1_265.{ec_u} C M n

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_282.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_251.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_283.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {β : Type} {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → β), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) a₁ a₂ → @Eq.{1} β (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_250.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_284.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_6190_1_71 ec46982_6190_1_63) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (es : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_268.{ec_u} C M es

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_285.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_259.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_286.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_260.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_287.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_261.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_288.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_93.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_78.{ec_u} C) (ec46982_6190_1_93.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (es : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_242.{ec_u} C M (ec46982_6190_1_284.{ec_u} C M es)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_289.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_262.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_290.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_263.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_291.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_264.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_292 :
    List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  fun (ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_28 ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_293.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_6190_1_71 ec46982_6190_1_63) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_268.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_294.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_6190_1_70 ec46982_6190_1_61) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_269.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_295.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_38.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_104.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_38.{ec_u} C) (ec46982_6190_1_104.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_267.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_296.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_273.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_297.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), p w → @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_278.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_298.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_282.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_299.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{ec_u} C M :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (n : Nat) ↦ ec46982_6190_1_271.{ec_u} C M n

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_300.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_279.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_301.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} {motive : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p → Prop} (t : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p), (∀ (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (h : p w), motive (@Exists.intro.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p w h)) → motive t :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_272.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_302.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_6190_1_71 ec46982_6190_1_63) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (es : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_284.{ec_u} C M es

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_303.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_93.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_78.{ec_u} C) (ec46982_6190_1_93.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (es : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_288.{ec_u} C M es

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_304.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {f g : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop) f g → ∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} Prop (f a) (g a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_277.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_305.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop) (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_275.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_306.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_104.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_38.{ec_u} C) (ec46982_6190_1_104.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (n : Nat) ↦ ec46982_6190_1_281.{ec_u} C M n

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_307.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_6190_1_71 ec46982_6190_1_63) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ne : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_293.{ec_u} C M ne

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_308.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_274.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_309.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_6190_1_71 ec46982_6190_1_63) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_293.{ec_u} C M out

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_310.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {β : Type} {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → β), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) a₁ a₂ → @Eq.{1} β (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_283.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_311.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_287.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_312.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_308.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_313.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_285.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_314.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_276.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_315 :
    List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  fun (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_43 es (ec46982_6190_1_292 ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_316.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec46982_6190_1_84 ec46982_6190_1_73) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_98.{ec_u} C M (ec46982_6190_1_292 ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_317 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_50 n (ec46982_6190_1_315 es ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_318.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_290.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_319.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_291.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_320 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_53 (ec46982_6190_1_317 n es ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_321.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec46982_6190_1_91 ec46982_6190_1_85) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_148.{ec_u} C M (ec46982_6190_1_315 es ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_322 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Nat :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_52 (ec46982_6190_1_317 n es ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_323.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_280.{ec_u} C F M (ec46982_6190_1_312.{ec_u} C F M xs)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_324 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_44 (ec46982_6190_1_320 n es ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_325.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_289.{ec_u} C F ec_h0 M inst inst_1 out β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_326.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_286.{ec_u} C F ec_h0 M (ec46982_6190_1_309.{ec_u} C M out) β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_327 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_29 (ec46982_6190_1_324 n es ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_328.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_78.{ec_u} C) (ec46982_6190_1_93.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_303.{ec_u} C M es (ec46982_6190_1_316.{ec_u} C M ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_329.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_78.{ec_u} C) (ec46982_6190_1_78.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_266.{ec_u} C M (ec46982_6190_1_307.{ec_u} C M ne) (ec46982_6190_1_309.{ec_u} C M out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_330.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_38.{ec_u} C) (ec46982_6190_1_104.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_306.{ec_u} C M n (ec46982_6190_1_321.{ec_u} C M es ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_331.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_6190_1_78.{ec_u} C) (ec46982_6190_1_93.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_303.{ec_u} C M es (ec46982_6190_1_329.{ec_u} C M ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_332.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) ↦ ec46982_6190_1_323.{ec_u} C F M xs Y

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_333.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_323.{ec_u} C F M xs (ec46982_6190_1_308.{ec_u} C F M ys)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_334.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) ↦ ec46982_6190_1_323.{ec_u} C F M xs Y

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_335.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_311.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_336.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_314.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_337.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_6190_1_70 ec46982_6190_1_61) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_294.{ec_u} C M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_338.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), (∀ (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend.{ec_u} C M F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F (@HAppend.hAppend.{0, 0, 0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@instHAppendOfAppend.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instAppend.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) xs ys))) → ∀ (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend.{ec_u} C M F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F (@HAppend.hAppend.{0, 0, 0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@instHAppendOfAppend.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instAppend.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) xs ys)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ticket : ∀ (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lappend.{ec_u} C M F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F ys)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F (@HAppend.hAppend.{0, 0, 0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@instHAppendOfAppend.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instAppend.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) xs ys))) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ticket xs ys

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_339.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a₁ a₂ → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop) (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_305.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_340.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_300.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_341.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_308.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_342.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {β : Type} {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → β), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) a₁ a₂ → @Eq.{1} β (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_310.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_343.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {f g : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop) f g → ∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} Prop (f a) (g a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_304.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_344.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_311.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_345.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_313.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_346.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_314.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_347.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_319.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_348.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_326.{ec_u} C F ec_h0 M out β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_349.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_323.{ec_u} C F M xs (ec46982_6190_1_341.{ec_u} C F M ys)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_350.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_341.{ec_u} C F M (ec46982_6190_1_346.{ec_u} C F M xs ys)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_351.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_348.{ec_u} C F ec_h0 M out β (ec46982_6190_1_349.{ec_u} C F M xs ys)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_352.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_341.{ec_u} C F M (ec46982_6190_1_325.{ec_u} C F ec_h0 M inst inst_1 out β (ec46982_6190_1_346.{ec_u} C F M xs ys))

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_353.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ne : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) {b c : Prop}, @Eq.{1} Prop (∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_74.{ec_u} C)), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem.{ec_u} C M (ec46982_6190_1_74.{ec_u} C) a (ec46982_6190_1_307.{ec_u} C M ne) → @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_6190_1_345.{ec_u} C F ec_h0 M a β (ec46982_6190_1_349.{ec_u} C F M xs ys)) (ec46982_6190_1_344.{ec_u} C F ec_h0 M)) b → @Eq.{1} Prop b c → @Eq.{1} Prop (∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_74.{ec_u} C)), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem.{ec_u} C M (ec46982_6190_1_74.{ec_u} C) a (ec46982_6190_1_307.{ec_u} C M ne) → @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_6190_1_345.{ec_u} C F ec_h0 M a β (ec46982_6190_1_349.{ec_u} C F M xs ys)) (ec46982_6190_1_344.{ec_u} C F ec_h0 M)) c :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ne : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ @Eq.trans.{1} Prop (∀ (a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_74.{ec_u} C)), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.lmem.{ec_u} C M (ec46982_6190_1_74.{ec_u} C) a (ec46982_6190_1_307.{ec_u} C M ne) → @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_6190_1_345.{ec_u} C F ec_h0 M a β (ec46982_6190_1_349.{ec_u} C F M xs ys)) (ec46982_6190_1_344.{ec_u} C F ec_h0 M))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_354.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_344.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_355.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_350.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_356.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_349.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_357.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_74.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_74.{ec_u} C)) ↦ ec46982_6190_1_345.{ec_u} C F ec_h0 M p β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_358.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_74.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_74.{ec_u} C)) ↦ ec46982_6190_1_357.{ec_u} C F ec_h0 M β p (ec46982_6190_1_355.{ec_u} C F M xs ys)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_359.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_74.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_74.{ec_u} C)) ↦ ec46982_6190_1_357.{ec_u} C F ec_h0 M β p (ec46982_6190_1_356.{ec_u} C F M xs ys)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_360.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_344.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_361.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_346.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_362.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_347.{ec_u} C F ec_h0 M inst inst_1 p β (ec46982_6190_1_361.{ec_u} C F M xs ys)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_363.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_345.{ec_u} C F ec_h0 M (ec46982_6190_1_337.{ec_u} C M p) β (ec46982_6190_1_350.{ec_u} C F M xs ys)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_364.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_308.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_365.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), p w → @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_297.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_366.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_296.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_367.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_298.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_368 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Nat :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_322 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_369.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_311.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_370 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_327 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_371.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_314.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_372.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_319.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_373.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_318.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_374.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_325.{ec_u} C F ec_h0 M inst inst_1 out β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_375.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_369.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_376.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_371.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_377.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_366.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_378.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), p w → @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_365.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_379.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_364.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_380.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_367.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_381 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Nat :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_368 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_382 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_370 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_383.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_371.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_384.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_369.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_385.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_383.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_386.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_372.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_387.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_373.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_388.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_380.{ec_u} C F M (fun (x : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_386.{ec_u} C F ec_h0 M inst inst_1 x β (ec46982_6190_1_385.{ec_u} C F M xs ys)) (ec46982_6190_1_382 n es ne out)

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_389.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), p w → @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_378.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_390.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_379.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_391.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_377.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_392.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_383.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_393 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Nat :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_381 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_394.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_384.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_395.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_385.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_396.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_386.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_397.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_387.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_398.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_388.{ec_u} C F ec_h0 M inst inst_1 n es ne out β xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_399.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_390.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_400.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_391.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_401.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), p w → @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_389.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_402.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_392.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_403 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Nat :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_393 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_404.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_395.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_405.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_397.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_406.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_396.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_407.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_398.{ec_u} C F ec_h0 M inst inst_1 n es ne out β xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_408.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_400.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_409.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), p w → @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_401.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_410.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_399.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_411 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Nat :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_403 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_412.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_402.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_413.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_406.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_414.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_405.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_415.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_407.{ec_u} C F ec_h0 M inst inst_1 n es ne out β xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_416.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_412.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_417.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_413.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_418.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_414.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
theorem ec46982_6190_1_419.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {p : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Prop} {motive : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p → Prop} (t : @Exists.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p), (∀ (w : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (h : p w), motive (@Exists.intro.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) p w h)) → motive t :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_6190_1_301.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_420.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_308.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_421.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_296.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_422.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_298.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_423 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Nat :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_322 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_424.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_314.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_425.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_311.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_426 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_327 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_427.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_318.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_428.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_319.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_429.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_325.{ec_u} C F ec_h0 M inst inst_1 out β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_430.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_424.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_431.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_425.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_432.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_431.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_433.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_430.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_434.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_422.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_435.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_421.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_436.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_420.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_437.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_424.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_438 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_426 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_439 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Nat :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_423 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_440.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_425.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_441.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_427.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_442.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_428.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_443.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_429.{ec_u} C F ec_h0 M inst inst_1 out β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_444.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_437.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_445.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_440.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_446.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_445.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_447.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_444.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_448.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_436.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_449.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_434.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_450.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_435.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_451.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_440.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_452 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_438 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_453.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_437.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_454 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Nat :=
  fun (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_439 n es ne out

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_455.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_441.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_456.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_442.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_457.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_443.{ec_u} C F ec_h0 M inst inst_1 out β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_458.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_453.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_459.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_456.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_460.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_455.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_461.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_453.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_462.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_451.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_463.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_462.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_464.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_461.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_465.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_450.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_466.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_448.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_467.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_451.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_468.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_453.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_469.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_468.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_470.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_455.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_471.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_456.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_472.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_457.{ec_u} C F ec_h0 M inst inst_1 out β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_473.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_449.{ec_u} C F M (fun (x : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_6190_1_471.{ec_u} C F ec_h0 M inst inst_1 x β (ec46982_6190_1_469.{ec_u} C F M xs ys)) (ec46982_6190_1_452 n es ne out)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_474.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_468.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_475.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_467.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_476.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_475.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_477.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_474.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_478.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_466.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_479.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_465.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_480.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_467.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_481.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_468.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_482.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_469.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_483.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_6190_1_470.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_484.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_472.{ec_u} C F ec_h0 M inst inst_1 out β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_485.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_473.{ec_u} C F ec_h0 M inst inst_1 n es ne out β xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_486.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_480.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_487.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_481.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_488.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_486.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_489.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_487.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_490.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_478.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_491.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_479.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_492.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_480.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_493.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_481.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_494.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_482.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_495.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_484.{ec_u} C F ec_h0 M inst inst_1 out β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_496.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_485.{ec_u} C F ec_h0 M inst inst_1 n es ne out β xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_497.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_492.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_498.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_493.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_499.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_497.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_500.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_498.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_501.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_490.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_502.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_491.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_503.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_493.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_504.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_492.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_505.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_494.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_506.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_495.{ec_u} C F ec_h0 M inst inst_1 out β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_507.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (n : Nat) (es ne out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_496.{ec_u} C F ec_h0 M inst inst_1 n es ne out β xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_508.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_501.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_509.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_504.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_510.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_503.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_511.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Nat :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_502.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_512.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_501.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_513.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_504.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_514.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_503.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_515.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_505.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_516.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (out : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ ec46982_6190_1_506.{ec_u} C F ec_h0 M inst inst_1 out β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_517.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_513.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_518.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs ys : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_514.{ec_u} C F M xs ys

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_520.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_323.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_521.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) ↦ ec46982_6190_1_520.{ec_u} C F M xs Y

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_522.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_323.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_523.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) ↦ ec46982_6190_1_522.{ec_u} C F M xs Y

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_524.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_323.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_525.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) ↦ ec46982_6190_1_524.{ec_u} C F M xs Y

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_526.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_6190_1_323.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_527.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (Y : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_6190_1_1.{ec_u} C F)) ↦ ec46982_6190_1_526.{ec_u} C F M xs Y

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_529.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_274.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_530 :
    Nat → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  fun (n : Nat) (es : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (x : Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ↦ ec46982_6190_1_50 n (ec46982_6190_1_43 es x)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_532 :
    Nat → Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) → Prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) :=
  fun (n : Nat) (x : Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ↦ ec46982_6190_1_50 n x

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_533.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_249.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_6190_1_535.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_6190_1_215.{ec_u} C F M

end Clause

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer Jacobian estimate from absence of gluing seeds

A counterexample on a family of charts over the rationals yields a seed
with explicit degree and height bounds.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

section
variable {n c H : ℝ}

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_590 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_501

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_463

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_682 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_595

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


