-- Prove2me | Definitions.hex_f6.hex_28.Def_OAIQ844VE275
-- name    : OAIQ844VE275
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:29:39.087085+00:00
-- url     : https://prove2.me/theorems/f6286299-cd86-5980-983e-4f7733acf67d
-- title:
--   Definitions bundle OAIQ844VE275 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 559 declarations of OpenAI's Lean: 544 definitions and 15 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_1`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_15`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_195`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_20`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_21`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_211`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_212`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_222`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_227`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_229`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_235`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_239`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_240`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_242`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_26`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_27`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_273`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_277`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_1489_1_30` and 504 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_HerbrandSearch_Computability`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HerbrandSearch/Computability.lean), [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE261`, `OAIQ844VE262` and `OAIQ844VE263` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE287`, `OAIQ844VE288`, `OAIQ844VE289`, `OAIQ844VE290` and `OAIQ844VE298`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_f0.hex_7d.Def_OAIQ844VE261
import Definitions.hex_db.hex_9d.Def_OAIQ844VE262
import Definitions.hex_a0.hex_b5.Def_OAIQ844VE263

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Computability
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv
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

attribute [local instance] OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem eff_meet : Eff Test.meet := by exact ((by (try delta OAI.NumberTheory.Transcendence.Effective.Eff OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.meet); exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((α → β → β) → β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (α → β → β) (fun (f : α → β → β) ↦ β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ β → β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ β) inst_1 fun (x : β) ↦ inst_1) fun (x : α → β → β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun
    (init : β) ↦ List α → β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ inst_1) (@List.foldr α β)) OAI.NumberTheory.Transcendence.Effective.can_list_foldr) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (q : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_and)
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_top)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → List Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ List Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) List.range) OAI.NumberTheory.Transcendence.Effective.can_list_range) OAI.NumberTheory.Transcendence.Effective.EProg.here))))) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat
    (fun (n : Nat) ↦ (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (fun (f : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) fun (x : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) fun (n : Nat) (f : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @List.foldr Nat OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (i : Nat) (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and (f i) p) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top (List.range n)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((α → β → β) → β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (α → β → β) (fun (f : α → β → β) ↦ β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ β → β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ β) inst_1 fun (x : β) ↦ inst_1) fun (x : α → β → β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (init : β) ↦ List α → β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ inst_1) (@List.foldr α β)) OAI.NumberTheory.Transcendence.Effective.can_list_foldr) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (q : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lift
    (OAI.NumberTheory.Transcendence.Effective.EProg.lift (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_top)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → List Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ List Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) List.range) OAI.NumberTheory.Transcendence.Effective.can_list_range) OAI.NumberTheory.Transcendence.Effective.EProg.here))))) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test)
    (fun (f : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) fun (x : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) fun (n : Nat) (f : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @List.foldr Nat OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (i : Nat) (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and (f i) p) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top (List.range n)) fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((α → β → β) → β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (α → β → β) (fun (f : α → β → β) ↦ β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ β → β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ β) inst_1 fun (x : β) ↦ inst_1) fun (x : α → β → β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (init : β) ↦ List α → β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ inst_1) (@List.foldr α β)) OAI.NumberTheory.Transcendence.Effective.can_list_foldr) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test
    (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (q : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_top))))
    (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → List Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ List Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) List.range) OAI.NumberTheory.Transcendence.Effective.can_list_range) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.getE ((Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (fun (f : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) fun (x : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) fun
    (f : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @List.foldr Nat OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (i : Nat) (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and (f i) p) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top (List.range x)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x)) (x_1 : Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((α → β → β) → β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (α → β → β) (fun (f : α → β → β) ↦ β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ β → β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ β) inst_1 fun (x : β) ↦ inst_1) fun (x : α → β → β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (init : β) ↦ List α → β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ inst_1) (@List.foldr α β)) OAI.NumberTheory.Transcendence.Effective.can_list_foldr) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun
    (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (q : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_top)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE
    (Nat → List Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ List Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) List.range) OAI.NumberTheory.Transcendence.Effective.can_list_range) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) x_1) (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest (@List.foldr Nat OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (i : Nat) (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and (x_1 i) p) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top (List.range x))) fun (token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm_1 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here
    (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) x_1)) ↦ OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((α → β → β) → β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (α → β → β) (fun (f : α → β → β) ↦ β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ β → β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β
    (fun (a : β) ↦ β) inst_1 fun (x : β) ↦ inst_1) fun (x : α → β → β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (init : β) ↦ List α → β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ inst_1) (@List.foldr α β)) OAI.NumberTheory.Transcendence.Effective.can_list_foldr) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (q : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun
    (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_top)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → List Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ List Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) List.range) OAI.NumberTheory.Transcendence.Effective.can_list_range) OAI.NumberTheory.Transcendence.Effective.EProg.here))
    (@OAI.NumberTheory.Transcendence.Effective.getE (List Nat) (@OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) (List.range x)) (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest (@List.foldr Nat OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (i : Nat) (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and (x_1 i) p) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top (List.range x))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE
    ((α → β → β) → β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (α → β → β) (fun (f : α → β → β) ↦ β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ β → β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ β) inst_1 fun (x : β) ↦ inst_1) fun (x : α → β → β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (init : β) ↦ List α → β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ inst_1) (@List.foldr α β)) OAI.NumberTheory.Transcendence.Effective.can_list_foldr) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test
    (fun (q : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_top))) (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) (@OAI.NumberTheory.Transcendence.Effective.getE (List Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun
    (List Nat) (fun (l : List Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : List Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (@List.foldr Nat OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (i : Nat) (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and (x_1 i) p) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((α → β → β) → β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (α → β → β) (fun (f : α → β → β) ↦ β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun α
    (fun (a : α) ↦ β → β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ β) inst_1 fun (x : β) ↦ inst_1) fun (x : α → β → β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (init : β) ↦ List α → β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ inst_1) (@List.foldr α β)) OAI.NumberTheory.Transcendence.Effective.can_list_foldr) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (q : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun
    (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (a : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) fun (i : Nat) (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and (x_1 i) p)
    (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → List Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (init : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ List Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List Nat) (fun (l : List Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) fun (x : List Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (@List.foldr Nat OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test fun (i : Nat) (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and (x_1 i) p)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eAll Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll
    (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((α → β → β) → β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (α → β → β) (fun (f : α → β → β) ↦ β → List α → β) (@OAI.NumberTheory.Transcendence.Effective.repFun α (fun (a : α) ↦ β → β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ β) inst_1 fun (x : β) ↦ inst_1) fun (x : α → β → β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun β (fun (init : β) ↦ List α → β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (List α) (fun (l : List α) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repList α inst) fun (x : List α) ↦ inst_1) (@List.foldr α β)) OAI.NumberTheory.Transcendence.Effective.can_list_foldr (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) Nat OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (i : Nat) (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and (x_1 i) p) (fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1)
    (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (q : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here))
    (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (a : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and (x_1 x) p) fun (token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x)) ↦ OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore
    (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (q : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_and) (OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here)
    (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest (x_1 x)) (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (q : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and (x_1 x))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (p : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun
    (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test (fun (q : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest fun (x : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.and) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_and (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (x_1 x)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest
    (x_1 x)) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) x_1) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest) x_1) algorithm_1) x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) token_2) OAI.NumberTheory.Transcendence.Effective.EProg.here
    (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) algorithm))) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1 (OAI.NumberTheory.Transcendence.Effective.EProg.lift (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_top)) (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv OAI.NumberTheory.Transcendence.Effective.envNil token (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_top) (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top)
    (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test.top) OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_top OAI.NumberTheory.Transcendence.Effective.envNil))) (List.range x)) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1 (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → List Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ List Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) List.range) OAI.NumberTheory.Transcendence.Effective.can_list_range) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (List Nat) (@OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) (List.range x)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog
    (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → List Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ List Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) List.range) OAI.NumberTheory.Transcendence.Effective.can_list_range) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.getE (List Nat) (@OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) (List.range x)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → List Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ List Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repList Nat OAI.NumberTheory.Transcendence.Effective.repNat) List.range) OAI.NumberTheory.Transcendence.Effective.can_list_range (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) algorithm)))))))

/-! ## Computing ground terms -/

/-! ## Game and goals -/

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain at infinity

The product formula for the common divisor of the Jacobian powers
gives a strict weighted degree inequality if the volume estimate fails.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Transcendence.Arith Gauge
open Real (log)

open OAI.NumberTheory.Vojta.Geometry.Boundary (logv hasMean_logv light_choice logv_intCast)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ} {u : LabelData I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6679 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4168 I A ec_h0 C) (Nat.add ec1702_3440_1_3923 ec1702_3440_1_3821) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) ↦ ec1702_3440_1_6595 I A ec_h0 C ec1702_3440_1_3923 ec1702_3440_1_3821 Bool.false Bool.true (ec1702_3440_1_6595 I A ec_h0 C ec1702_3440_1_3429 ec1702_3440_1_3539 Bool.false Bool.false (ec1702_3440_1_6595 I A ec_h0 C ec1702_3440_1_2664 ec1702_3440_1_2648 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_6589 I A ec_h0 C) (ec1702_3440_1_6586 I A C) (ec1702_3440_1_6594 I A ec_h0 C) ec1702_3440_1_1618 ec1702_3440_1_1758 (ec1702_3440_1_6597 I A ec_h0 C (ec1702_3440_1_6582 I A C) ec1702_3440_1_1524 (nat_lit 2) (ec1702_3440_1_6593 I A ec_h0 C ec1702_3440_1_583 (ec1702_3440_1_6582 I A C) (ec1702_3440_1_6591 I A ec_h0 C) (ec1702_3440_1_6588 I A ec_h0 C))) (ec1702_3440_1_6596 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec1702_3440_1_6582 I A C) ec1702_3440_1_483 (ec1702_3440_1_6577 I ec_h0) (ec1702_3440_1_6586 I A C) (ec1702_3440_1_6594 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec1702_3440_1_6582 I A C) (nat_lit 2) ec1702_3440_1_306 (ec1702_3440_1_6582 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_6587 I A C) (ec1702_3440_1_6582 I A C) (ec1702_3440_1_6587 I A C) (ec1702_3440_1_6585 I A C ec1702_3440_1_306 (ec1702_3440_1_6587 I A C) ec1702_3440_1_306 (ec1702_3440_1_6587 I A C) (ec1702_3440_1_6581 I A C) ec1702_3440_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec1702_3440_1_6587 I A C))) (ec1702_3440_1_6581 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_1698 I A C (ec1702_3440_1_6577 I ec_h0)) (ec1702_3440_1_6594 I A ec_h0 C) (ec1702_3440_1_6598 I A ec_h0 C) (ec1702_3440_1_6585 I A C (ec1702_3440_1_6577 I ec_h0) (ec1702_3440_1_6587 I A C) (ec1702_3440_1_6579 I ec_h0) (ec1702_3440_1_6598 I A ec_h0 C) (ec1702_3440_1_6581 I A C) (ec1702_3440_1_6578 I ec_h0) (ec1702_3440_1_1682 I A C (ec1702_3440_1_6579 I ec_h0) (ec1702_3440_1_6579 I ec_h0) (ec1702_3440_1_2078 I ec_h0))) (ec1702_3440_1_1675 I ec_h0 (ec1702_3440_1_6582 I A C) (ec1702_3440_1_6579 I ec_h0) (ec1702_3440_1_6587 I A C) (ec1702_3440_1_6598 I A ec_h0 C) (ec1702_3440_1_6578 I ec_h0) (ec1702_3440_1_6581 I A C) (ec1702_3440_1_1476 I A C (ec1702_3440_1_6579 I ec_h0) ec1702_3440_1_306 (ec1702_3440_1_6579 I ec_h0) (ec1702_3440_1_2086 I ec_h0)))) (ec1702_3440_1_4523 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_6267 I A ec_h0 C n (ec1702_3440_1_6552 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6645 I A ec_h0 C n ec1702_3440_1_4372 ec1702_3440_1_4446 Bool.true Bool.false (ec1702_3440_1_6450 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6363 I A ec_h0 C n (ec1702_3440_1_6181 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6602 I A ec_h0 C n ec1702_3440_1_3491 Bool.true (nat_lit 65535) (ec1702_3440_1_6055 I A ec_h0 C n (ec1702_3440_1_6672 I A ec_h0 ec_h2 C n H h h_1)))))) (ec1702_3440_1_6480 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6645 I A ec_h0 C n ec1702_3440_1_3784 ec1702_3440_1_4144 Bool.false Bool.false (ec1702_3440_1_6602 I A ec_h0 C n ec1702_3440_1_3775 Bool.false (nat_lit 65535) (ec1702_3440_1_6229 I A ec_h0 C n (ec1702_3440_1_6675 I A ec_h0 ec_h2 C n H h h_1))) (ec1702_3440_1_6645 I A ec_h0 C n ec1702_3440_1_3794 ec1702_3440_1_3802 Bool.false Bool.false (ec1702_3440_1_6602 I A ec_h0 C n ec1702_3440_1_3789 Bool.false (nat_lit 65535) (ec1702_3440_1_6203 I A ec_h0 C n (ec1702_3440_1_6677 I A ec_h0 ec_h2 C n H h h_1))) (ec1702_3440_1_6602 I A ec_h0 C n ec1702_3440_1_3797 Bool.false (nat_lit 65535) (ec1702_3440_1_6156 I A ec_h0 C n (ec1702_3440_1_6678 I A ec_h0 ec_h2 C n H h h_1))))))))))) (ec1702_3440_1_4183 I A ec_h0 C ec1702_3440_1_2579 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_6589 I A ec_h0 C) (ec1702_3440_1_6580 I A C) (ec1702_3440_1_6582 I A C) ec1702_3440_1_1669 ec1702_3440_1_1517 (ec1702_3440_1_6593 I A ec_h0 C ec1702_3440_1_1015 (ec1702_3440_1_6580 I A C) (ec1702_3440_1_4004 I A ec_h0 C) (ec1702_3440_1_4526 I A ec_h0 C)) (ec1702_3440_1_4167 I A ec_h0 C ec1702_3440_1_583 (ec1702_3440_1_6582 I A C) (ec1702_3440_1_6591 I A ec_h0 C) (ec1702_3440_1_6588 I A ec_h0 C)) (ec1702_3440_1_645 I A C)))) (ec1702_3440_1_5444 I A ec_h0 C)) (ec1702_3440_1_5398 I A ec_h0 C (ec1702_3440_1_4893 I A ec_h0 C (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_6589 I A ec_h0 C) (ec1702_3440_1_6592 I A ec_h0 C) (ec1702_3440_1_6594 I A ec_h0 C) ec1702_3440_1_1538 ec1702_3440_1_1758 (ec1702_3440_1_6597 I A ec_h0 C (ec1702_3440_1_6590 I A ec_h0 C) ec1702_3440_1_1478 (nat_lit 4) (ec1702_3440_1_6593 I A ec_h0 C ec1702_3440_1_378 (ec1702_3440_1_6590 I A ec_h0 C) (ec1702_3440_1_3599 I A ec_h0 C) (ec1702_3440_1_4686 I A ec_h0 C))) (ec1702_3440_1_6596 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec1702_3440_1_6594 I A ec_h0 C) (ec1702_3440_1_6592 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec1702_3440_1_6594 I A ec_h0 C) (ec1702_3440_1_6592 I A ec_h0 C)) (ec1702_3440_1_2676 I A ec_h0 C) (ec1702_3440_1_2672 I A ec_h0 C) (ec1702_3440_1_218 (nat_lit 2) (ec1702_3440_1_6594 I A ec_h0 C) (ec1702_3440_1_6590 I A ec_h0 C) (ec1702_3440_1_4716 I A ec_h0 ec_h2 C n H h)) (ec1702_3440_1_6291 I A ec_h0 C n (ec1702_3440_1_6549 I A ec_h0 C n (ec1702_3440_1_6653 I A ec_h0 C n ec1702_3440_1_4405 ec1702_3440_1_4423 Bool.true Bool.false (ec1702_3440_1_6354 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6653 I A ec_h0 C n ec1702_3440_1_3480 ec1702_3440_1_4105 Bool.true Bool.false (ec1702_3440_1_6647 I A ec_h0 C n ec1702_3440_1_3451 Bool.true (nat_lit 255) (ec1702_3440_1_5932 I A ec_h0 C n (ec1702_3440_1_6672 I A ec_h0 ec_h2 C n H h h_1))) (ec1702_3440_1_6340 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6647 I A ec_h0 C n ec1702_3440_1_3740 Bool.false (nat_lit 255) (ec1702_3440_1_6195 I A ec_h0 C n (ec1702_3440_1_6675 I A ec_h0 ec_h2 C n H h h_1)))))) (ec1702_3440_1_6488 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6207 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6653 I A ec_h0 C n ec1702_3440_1_3765 ec1702_3440_1_3780 Bool.false Bool.false (ec1702_3440_1_6647 I A ec_h0 C n ec1702_3440_1_3753 Bool.false (nat_lit 255) (ec1702_3440_1_6152 I A ec_h0 C n (ec1702_3440_1_6677 I A ec_h0 ec_h2 C n H h h_1))) (ec1702_3440_1_6647 I A ec_h0 C n ec1702_3440_1_3767 Bool.false (nat_lit 255) (ec1702_3440_1_6094 I A ec_h0 C n (ec1702_3440_1_6678 I A ec_h0 ec_h2 C n H h h_1))))))))))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6680 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 72) ec1702_3440_1_1168 (Nat.add ec1702_3440_1_3923 ec1702_3440_1_3821)) Bool.true → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 72) ec1702_3440_1_1168 (ec1702_3440_1_4146 I A ec_h0 C) (Nat.add ec1702_3440_1_3923 ec1702_3440_1_3821) (ec1702_3440_1_6679 I A ec_h0 ec_h2 C n H h h_1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6681 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) ↦ ec1702_3440_1_6680 I A ec_h0 ec_h2 C n H h h_1 (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6682 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ @Classical.byContradiction (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_6681 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6683 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_412 (ec1702_3440_1_3369 I A ec_h0 C n (ec1702_3440_1_372 (ec1702_3440_1_134 (ec1702_3440_1_2641 I A ec_h0 C)) ec1702_3440_1_306)) (ec1702_3440_1_2002 I A C n))) (ec1702_3440_1_1420 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ @Eq.mpr.{0} (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_412 (ec1702_3440_1_3369 I A ec_h0 C n (ec1702_3440_1_372 (ec1702_3440_1_134 (ec1702_3440_1_2641 I A ec_h0 C)) ec1702_3440_1_306)) (ec1702_3440_1_2002 I A C n))) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_412 (ec1702_3440_1_3369 I A ec_h0 C n (ec1702_3440_1_372 (ec1702_3440_1_134 (ec1702_3440_1_2641 I A ec_h0 C)) ec1702_3440_1_306)) (ec1702_3440_1_2002 I A C n))) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) (ec1702_3440_1_1567 I A C (fun (_a : Nat) ↦ ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_412 (ec1702_3440_1_412 (ec1702_3440_1_3258 I ec_h0 n (ec1702_3440_1_134 _a)) (ec1702_3440_1_372 (ec1702_3440_1_134 (ec1702_3440_1_1370 I A C (ec1702_3440_1_1770 I ec_h0 _a))) ec1702_3440_1_306)) (ec1702_3440_1_2002 I A C n))) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_573 I A ec_h0 ec_h2 C n H h))) (ec1702_3440_1_6682 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6684 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_3739 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ @Eq.mpr.{0} (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_3739 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_412 (ec1702_3440_1_3369 I A ec_h0 C n (ec1702_3440_1_372 (ec1702_3440_1_134 (ec1702_3440_1_2641 I A ec_h0 C)) ec1702_3440_1_306)) (ec1702_3440_1_2002 I A C n))) (ec1702_3440_1_1420 I A C)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_3739 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_412 (ec1702_3440_1_3369 I A ec_h0 C n (ec1702_3440_1_372 (ec1702_3440_1_134 (ec1702_3440_1_2641 I A ec_h0 C)) ec1702_3440_1_306)) (ec1702_3440_1_2002 I A C n))) (ec1702_3440_1_1420 I A C))) (@ec1702_3440_1_144 (ec1702_3440_1_736 I A ec_h0 C) (ec1702_3440_1_2641 I A ec_h0 C) (fun (_a : Nat) ↦ ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_412 (ec1702_3440_1_3369 I A ec_h0 C n (ec1702_3440_1_372 (ec1702_3440_1_134 _a) ec1702_3440_1_306)) (ec1702_3440_1_2002 I A C n))) (ec1702_3440_1_1420 I A C)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.homogenizingExponent.eq_1 I ec_h0 (ec1702_3440_1_172 I A C) (ec1702_3440_1_184 I A C)))) (ec1702_3440_1_6683 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6685 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ @Eq.mpr.{0} (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_3739 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_3739 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C))) (@ec1702_3440_1_6 (ec1702_3440_1_2465 I A ec_h0 C n) (ec1702_3440_1_3739 I A ec_h0 C n) (fun (_a : Real) ↦ ec1702_3440_1_18 (ec1702_3440_1_956 _a) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_2091 I A ec_h0 C n (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306))) (ec1702_3440_1_6684 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6686 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u) → And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ @And.intro (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u)) (ec1702_3440_1_6685 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6687 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ ec1702_3440_1_6686 I A ec_h0 ec_h1 ec_h2 C n H u h (ec1702_3440_1_6576 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6688 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → And (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ ec1702_3440_1_6547 I A ec_h0 ec_h1 ec_h2 C n H u h (ec1702_3440_1_6687 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6689 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → And (ec1702_3440_1_18 (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u)))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ @And.intro (ec1702_3440_1_18 (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u)))) (@Eq.trans_le.{0} Real (ec1702_3440_1_1488 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_299 ec1702_3440_1_306 Real.instLE (ec1702_3440_1_4255 I A ec_h0 ec_h1 ec_h2 C H u t) (@zero_le_one.{0} Real Real.instZero Real.instOne Real.instLE Real.instZeroLEOneClass)) (ec1702_3440_1_6688 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6690 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → And (∀ (i : I), ec1702_3440_1_18 (ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u))))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ @And.intro (∀ (i : I), ec1702_3440_1_18 (ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u))))) (fun (i : I) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.log_short H (ec1702_3440_1_494 I A ec_h0 ec_h1 ec_h2 C u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_2319 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_1029 I A ec_h0 ec_h1 ec_h2 C H u t i)) (ec1702_3440_1_6689 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6691 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A), (∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) → @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c) → And (∀ (i : I), ec1702_3440_1_18 (ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.x I A i)) ec1702_3440_1_306) (And (∀ (i : I), ec1702_3440_1_18 (ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u)))))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (c : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) (hc : ∀ (v : @NumberField.InfinitePlace.{0} Rat Rat.instField), @Eq.{1} A (c (@OAI.NumberTheory.Transcendence.Arith.Place.inf.{0} Rat Rat.instField v)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.star I A C)) (gt : @LT.lt.{0} Real Real.instLT (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H n) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u) c)) ↦ @And.intro (∀ (i : I), ec1702_3440_1_18 (ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.x I A i)) ec1702_3440_1_306) (And (∀ (i : I), ec1702_3440_1_18 (ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u)))))) (fun (i : I) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.log_short H (ec1702_3440_1_494 I A ec_h0 ec_h1 ec_h2 C u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.x I A i)) (ec1702_3440_1_2319 I A ec_h0 ec_h2 C n H h) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target.sx I A ec_h0 ec_h1 ec_h2 C H u t i)) (ec1702_3440_1_6690 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Failure of the volume estimate at the target implies the strict
weighted degree inequality in `DegreeBounds`. -/
theorem degreeBounds_of_gain (h : C.Bounds n H) (t : C.Target H u)
    (c : Place ℚ → A) (hc : ∀ v, c (.inf v) = C.star)
    (gt : H / n < C.score u.x u.y c) :
    C.DegreeBounds n (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) n (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))) (fun i => log (C.label u i) / H) := by
  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@And.intro (@LE.le (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Real) (@Pi.hasLe (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) (ec1702_3440_1_178 I A) fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ Real.instLE) (@OfNat.ofNat (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Real) (nat_lit 0) (@Zero.toOfNat0 (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Real) (@Pi.instZero (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) (ec1702_3440_1_178 I A) fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ Real.instZero))) (ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u)) (And (∀ (i : I), ec1702_3440_1_18 (ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.x I A i)) ec1702_3440_1_306) (And (∀ (i : I), ec1702_3440_1_18 (ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u) ec1702_3440_1_306) (And (ec1702_3440_1_18 (ec1702_3440_1_1504 I ec_h0 (ec1702_3440_1_362 I A C)) (ec1702_3440_1_1420 I A C)) (And (ec1702_3440_1_18 (ec1702_3440_1_956 (ec1702_3440_1_2465 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C)) (ec1702_3440_1_18 (ec1702_3440_1_1833 I A ec_h0 ec_h1 ec_h2 C H u (ec1702_3440_1_2099 I A ec_h0 C n (ec1702_3440_1_357 I ec_h0 fun (i : I) ↦ ec1702_3440_1_1502 I A ec_h0 ec_h1 ec_h2 C H u (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A (ec1702_3440_1_177 I A C) i)) (ec1702_3440_1_1608 I A ec_h0 ec_h1 ec_h2 C H u))) (ec1702_3440_1_2907 I A ec_h0 ec_h1 ec_h2 C H u))))))) (fun (x : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @div_nonneg (ec1702_3440_1_178 I A x) (@DivisionSemiring.toGroupWithZero (ec1702_3440_1_178 I A x) (@Semifield.toDivisionSemiring (ec1702_3440_1_178 I A x) (@Field.toSemifield (ec1702_3440_1_178 I A x) Real.instField))) Real.partialOrder (@PosMulReflectLE.toPosMulReflectLT (ec1702_3440_1_178 I A x) (ec1702_3440_1_6692 I A x) Real.partialOrder (@PosMulStrictMono.toPosMulReflectLE (ec1702_3440_1_178 I A x) (@MulZeroClass.toMul (ec1702_3440_1_178 I A x) (ec1702_3440_1_6692 I A x)) (@MulZeroClass.toZero (ec1702_3440_1_178 I A x) (ec1702_3440_1_6692 I A x)) Real.linearOrder (@IsStrictOrderedRing.toPosMulStrictMono (ec1702_3440_1_178 I A x) Real.semiring Real.partialOrder Real.instIsStrictOrderedRing))) (Real.log (ec1702_3440_1_115 (ec1702_3440_1_6693 I A ec_h0 ec_h1 ec_h2 C u x))) H (Real.log_intCast_nonneg (ec1702_3440_1_6693 I A ec_h0 ec_h1 ec_h2 C u x)) (@ec1702_3440_1_93 ec1702_3440_1_299 H (ec1702_3440_1_2319 I A ec_h0 ec_h2 C n H h))) (ec1702_3440_1_6691 I A ec_h0 ec_h1 ec_h2 C n H u h t c hc gt)))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec97860_945_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_77

@[reducible] noncomputable def ec97860_945_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_80

@[reducible] noncomputable def ec97860_945_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_88

@[reducible] noncomputable def ec97860_945_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_90

@[reducible] noncomputable def ec97860_945_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_93

@[reducible] noncomputable def ec97860_945_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_96

@[reducible] noncomputable def ec97860_945_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_97

@[reducible] noncomputable def ec97860_945_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_98

@[reducible] noncomputable def ec97860_945_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec97860_945_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec97860_945_1_2 ec97860_945_1_87 ec97860_945_1_62

@[reducible] noncomputable def ec97860_945_1_118 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec97860_945_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec97860_945_1_8 ec97860_945_1_91 ec97860_945_1_61

@[reducible] noncomputable def ec97860_945_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec97860_945_1_16 ec97860_945_1_115

@[reducible] noncomputable def ec97860_945_1_134 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec97860_945_1_23 ec97860_945_1_118

@[reducible] noncomputable def ec97860_945_1_144 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_38) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_38 (ec97860_945_1_31 n) (ec97860_945_1_108 n)

@[reducible] noncomputable def ec97860_945_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_945_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) ec97860_945_1_18 ec97860_945_1_91 ec97860_945_1_95

@[reducible] noncomputable def ec97860_945_1_166 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_945_1_36) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) ec97860_945_1_36 (ec97860_945_1_13 n) ec97860_945_1_151

@[reducible] noncomputable def ec97860_945_1_169 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1040) ec97860_945_1_48 (ec97860_945_1_166 n)

@[reducible] noncomputable def ec97860_945_1_181 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_55) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_55 (ec97860_945_1_89 n) (ec97860_945_1_144 n)

@[reducible] noncomputable def ec97860_945_1_193 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_64) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_64 (ec97860_945_1_3 n) (ec97860_945_1_181 n)

@[reducible] noncomputable def ec97860_945_1_205 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_69) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_69 (ec97860_945_1_41 n) (ec97860_945_1_193 n)

@[reducible] noncomputable def ec97860_945_1_214 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_77) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_77 (ec97860_945_1_21 n) (ec97860_945_1_205 n)

@[reducible] noncomputable def ec97860_945_1_221 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_80) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_80 (ec97860_945_1_39 n) (ec97860_945_1_214 n)

@[reducible] noncomputable def ec97860_945_1_223 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_88) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_88 (ec97860_945_1_15 n) (ec97860_945_1_221 n)

@[reducible] noncomputable def ec97860_945_1_227 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_90) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_90 (ec97860_945_1_29 n) (ec97860_945_1_223 n)

@[reducible] noncomputable def ec97860_945_1_230 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_93) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_93 (ec97860_945_1_6 n) (ec97860_945_1_227 n)

@[reducible] noncomputable def ec97860_945_1_231 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_96) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_96 (ec97860_945_1_19 n) (ec97860_945_1_230 n)

@[reducible] noncomputable def ec97860_945_1_234 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_97) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_97 (Real.exp n) (ec97860_945_1_231 n)

@[reducible] noncomputable def ec97860_945_1_237 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_98) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_98 (ec97860_945_1_13 n) (ec97860_945_1_234 n)

@[reducible] noncomputable def ec97860_945_1_238 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2596465346753247938176445455728640) ec97860_945_1_101 (ec97860_945_1_237 n)

@[reducible] noncomputable def ec97860_1489_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136848) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_15

@[reducible] noncomputable def ec97860_1489_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec97860_1489_1_21

@[reducible] noncomputable def ec97860_1489_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec97860_1489_1_35

@[reducible] noncomputable def ec97860_1489_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec97860_1489_1_27

@[reducible] noncomputable def ec97860_1489_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136848) ec97860_1489_1_30

@[reducible] noncomputable def ec97860_1489_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec97860_1489_1_45

@[reducible] noncomputable def ec97860_1489_1_67 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec97860_1489_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) ec97860_1489_1_31

@[reducible] noncomputable def ec97860_1489_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec97860_1489_1_36

@[reducible] noncomputable def ec97860_1489_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec97860_1489_1_47

@[reducible] noncomputable def ec97860_1489_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_20

@[reducible] noncomputable def ec97860_1489_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec97860_1489_1_1

@[reducible] noncomputable def ec97860_1489_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_1489_1_26

@[reducible] noncomputable def ec97860_1489_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_31

@[reducible] noncomputable def ec97860_1489_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_88

@[reducible] noncomputable def ec97860_1489_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec97860_1489_1_80

@[reducible] noncomputable def ec97860_1489_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec97860_1489_1_61

@[reducible] noncomputable def ec97860_1489_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec97860_1489_1_66

@[reducible] noncomputable def ec97860_1489_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136848) ec97860_1489_1_65

@[reducible] noncomputable def ec97860_1489_1_115 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec97860_1489_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_88) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) ec97860_1489_1_88

@[reducible] noncomputable def ec97860_1489_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_76

@[reducible] noncomputable def ec97860_1489_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec97860_1489_1_63

@[reducible] noncomputable def ec97860_1489_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec97860_1489_1_64

@[reducible] noncomputable def ec97860_1489_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_59

@[reducible] noncomputable def ec97860_1489_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_1489_1_83

@[reducible] noncomputable def ec97860_1489_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec97860_1489_1_119

@[reducible] noncomputable def ec97860_1489_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_1489_1_126

@[reducible] noncomputable def ec97860_1489_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_117

@[reducible] noncomputable def ec97860_1489_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec97860_1489_1_105

@[reducible] noncomputable def ec97860_1489_1_182 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec97860_1489_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec97860_1489_1_187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec97860_1489_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec97860_1489_1_104

@[reducible] noncomputable def ec97860_1489_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_120

@[reducible] noncomputable def ec97860_1489_1_192 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) (nat_lit 1) ec97860_1489_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000))

@[reducible] noncomputable def ec97860_1489_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec97860_1489_1_109

@[reducible] noncomputable def ec97860_1489_1_211 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec97860_1489_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec97860_1489_1_212 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136848) (nat_lit 1) ec97860_1489_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 136848))

@[reducible] noncomputable def ec97860_1489_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_190

@[reducible] noncomputable def ec97860_1489_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) (nat_lit 1) ec97860_1489_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788))

@[reducible] noncomputable def ec97860_1489_1_224 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) (nat_lit 1) ec97860_1489_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1040))

@[reducible] noncomputable def ec97860_1489_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) (nat_lit 1) ec97860_1489_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 572520))

@[reducible] noncomputable def ec97860_1489_1_229 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec97860_1489_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec97860_1489_1_235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) (nat_lit 1) ec97860_1489_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912649909483398128097558516))

@[reducible] noncomputable def ec97860_1489_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec97860_1489_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec97860_1489_1_240 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_176

@[reducible] noncomputable def ec97860_1489_1_242 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) (nat_lit 1) ec97860_1489_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52))

@[reducible] noncomputable def ec97860_1489_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_240

@[reducible] noncomputable def ec97860_1489_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_219

@[reducible] noncomputable def ec97860_1489_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_273

@[reducible] noncomputable def ec97860_1489_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_277

@[reducible] noncomputable def ec97860_1489_1_321 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec97860_1489_1_45) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec97860_1489_1_45 n ec97860_1489_1_242

@[reducible] noncomputable def ec97860_1489_1_324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_307

@[reducible] noncomputable def ec97860_1489_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_304

@[reducible] noncomputable def ec97860_1489_1_345 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec97860_1489_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_88) :=
  fun (n : Real) ↦ ec97860_1489_1_115 (ec97860_1489_1_245 n)

@[reducible] noncomputable def ec97860_1489_1_349 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_31) :=
  fun (n : Real) ↦ ec97860_1489_1_67 (ec97860_1489_1_28 n) ec97860_1489_1_222

@[reducible] noncomputable def ec97860_1489_1_352 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_325

@[reducible] noncomputable def ec97860_1489_1_358 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_324

@[reducible] noncomputable def ec97860_1489_1_365 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec97860_1489_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec97860_1489_1_35 ec97860_1489_1_91 ec97860_1489_1_182

@[reducible] noncomputable def ec97860_1489_1_367 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec97860_1489_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec97860_1489_1_27 ec97860_1489_1_91 ec97860_1489_1_192

@[reducible] noncomputable def ec97860_1489_1_370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_352

@[reducible] noncomputable def ec97860_1489_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_358

@[reducible] noncomputable def ec97860_1489_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_370

@[reducible] noncomputable def ec97860_1489_1_382 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1761795740467200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) (nat_lit 1)) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1761795740467200) (nat_lit 1) (ec97860_1489_1_340 n c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1761795740467200))

@[reducible] noncomputable def ec97860_1489_1_389 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_372

@[reducible] noncomputable def ec97860_1489_1_391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec97860_1489_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec97860_1489_1_1 ec97860_1489_1_134 ec97860_1489_1_227

@[reducible] noncomputable def ec97860_1489_1_392 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_1489_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) ec97860_1489_1_26 ec97860_1489_1_134 ec97860_1489_1_224

@[reducible] noncomputable def ec97860_1489_1_404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_381

@[reducible] noncomputable def ec97860_1489_1_406 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec97860_1489_1_66) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec97860_1489_1_66 c (ec97860_1489_1_321 n)

@[reducible] noncomputable def ec97860_1489_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_404

@[reducible] noncomputable def ec97860_1489_1_450 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec97860_1489_1_64) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec97860_1489_1_64 ec97860_1489_1_55 ec97860_1489_1_367

@[reducible] noncomputable def ec97860_1489_1_475 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1761795740467200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_15) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1761795740467200) ec97860_1489_1_15 ec97860_1489_1_91 (ec97860_1489_1_382 n c)

@[reducible] noncomputable def ec97860_1489_1_477 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec97860_1489_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec97860_1489_1_36 ec97860_1489_1_354 ec97860_1489_1_211

@[reducible] noncomputable def ec97860_1489_1_487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_20 ec97860_1489_1_354 ec97860_1489_1_235

@[reducible] noncomputable def ec97860_1489_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_31) :=
  ec97860_1489_1_67 ec97860_1489_1_371 ec97860_1489_1_222

@[reducible] noncomputable def ec97860_1489_1_495 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec97860_1489_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec97860_1489_1_47 ec97860_1489_1_369 ec97860_1489_1_229

@[reducible] noncomputable def ec97860_1489_1_496 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_88) :=
  fun (n : Real) ↦ ec97860_1489_1_345 n (ec97860_1489_1_349 n)

@[reducible] noncomputable def ec97860_1489_1_498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec97860_1489_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec97860_1489_1_21 ec97860_1489_1_369 ec97860_1489_1_239

@[reducible] noncomputable def ec97860_1489_1_505 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_31) :=
  fun (n : Real) ↦ ec97860_1489_1_67 (ec97860_1489_1_390 n) ec97860_1489_1_222

@[reducible] noncomputable def ec97860_1489_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec97860_1489_1_70 ec97860_1489_1_477

@[reducible] noncomputable def ec97860_1489_1_525 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_76) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_76 n ec97860_1489_1_487

@[reducible] noncomputable def ec97860_1489_1_526 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) ec97860_1489_1_109) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) ec97860_1489_1_109 (ec97860_1489_1_174 n c) (ec97860_1489_1_406 n c)

@[reducible] noncomputable def ec97860_1489_1_527 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) ec97860_1489_1_119) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) ec97860_1489_1_119 ec97860_1489_1_51 ec97860_1489_1_450

@[reducible] noncomputable def ec97860_1489_1_530 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec97860_1489_1_75 ec97860_1489_1_495

@[reducible] noncomputable def ec97860_1489_1_541 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec97860_1489_1_187 (ec97860_1489_1_496 n)

@[reducible] noncomputable def ec97860_1489_1_548 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_88) :=
  fun (n : Real) ↦ ec97860_1489_1_115 (ec97860_1489_1_28 n) ec97860_1489_1_492

@[reducible] noncomputable def ec97860_1489_1_553 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_88) :=
  ec97860_1489_1_115 ec97860_1489_1_55 ec97860_1489_1_492

@[reducible] noncomputable def ec97860_1489_1_554 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec97860_1489_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec97860_1489_1_61 ec97860_1489_1_51 ec97860_1489_1_498

@[reducible] noncomputable def ec97860_1489_1_555 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec97860_1489_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec97860_1489_1_63 ec97860_1489_1_369 ec97860_1489_1_365

@[reducible] noncomputable def ec97860_1489_1_564 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_1489_1_83) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) ec97860_1489_1_83 (ec97860_1489_1_364 n c) ec97860_1489_1_392

@[reducible] noncomputable def ec97860_1489_1_570 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_117) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_117 c (ec97860_1489_1_525 n)

@[reducible] noncomputable def ec97860_1489_1_574 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec97860_1489_1_195 (ec97860_1489_1_526 n c)

@[reducible] noncomputable def ec97860_1489_1_578 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec97860_1489_1_161 ec97860_1489_1_527

@[reducible] noncomputable def ec97860_1489_1_590 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec97860_1489_1_187 (ec97860_1489_1_548 n)

@[reducible] noncomputable def ec97860_1489_1_598 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136848) ec97860_1489_1_30) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136848) ec97860_1489_1_30 (ec97860_1489_1_509 n) ec97860_1489_1_212

@[reducible] noncomputable def ec97860_1489_1_608 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec97860_1489_1_187 ec97860_1489_1_553

@[reducible] noncomputable def ec97860_1489_1_612 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec97860_1489_1_88) :=
  fun (n : Real) ↦ ec97860_1489_1_345 n (ec97860_1489_1_505 n)

@[reducible] noncomputable def ec97860_1489_1_613 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec97860_1489_1_118 ec97860_1489_1_555

@[reducible] noncomputable def ec97860_1489_1_616 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec97860_1489_1_107 ec97860_1489_1_554

@[reducible] noncomputable def ec97860_1489_1_631 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1761795740467200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_59) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1761795740467200) ec97860_1489_1_59 (ec97860_1489_1_364 n c) (ec97860_1489_1_475 n c)

@[reducible] noncomputable def ec97860_1489_1_638 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec97860_1489_1_187 (ec97860_1489_1_612 n)

@[reducible] noncomputable def ec97860_1489_1_653 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec97860_1489_1_80) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec97860_1489_1_80 (ec97860_1489_1_509 n) ec97860_1489_1_391

@[reducible] noncomputable def ec97860_1489_1_671 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_176) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_176 (ec97860_1489_1_328 n c) (ec97860_1489_1_570 n c)

@[reducible] noncomputable def ec97860_1489_1_672 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) ec97860_1489_1_126) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) ec97860_1489_1_126 ec97860_1489_1_369 (ec97860_1489_1_564 n c)

@[reducible] noncomputable def ec97860_1489_1_679 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 136848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 136848) ec97860_1489_1_65) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 136848) ec97860_1489_1_65 (ec97860_1489_1_390 n) (ec97860_1489_1_598 n)

@[reducible] noncomputable def ec97860_1489_1_686 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1040) ec97860_1489_1_163 (ec97860_1489_1_672 n c)

@[reducible] noncomputable def ec97860_1489_1_703 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 136848) ec97860_1489_1_114 (ec97860_1489_1_679 n)

@[reducible] noncomputable def ec97860_1489_1_710 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) ec97860_1489_1_105) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) ec97860_1489_1_105 ec97860_1489_1_369 (ec97860_1489_1_653 n)

@[reducible] noncomputable def ec97860_1489_1_713 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_240) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_240 (ec97860_1489_1_174 n c) (ec97860_1489_1_671 n c)

@[reducible] noncomputable def ec97860_1489_1_720 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1761795740467200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_120) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1761795740467200) ec97860_1489_1_120 (ec97860_1489_1_509 n) (ec97860_1489_1_631 n c)

@[reducible] noncomputable def ec97860_1489_1_724 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec97860_1489_1_178 (ec97860_1489_1_710 n)

@[reducible] noncomputable def ec97860_1489_1_745 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_273) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_273 (ec97860_1489_1_357 n c) (ec97860_1489_1_713 n c)

@[reducible] noncomputable def ec97860_1489_1_746 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1761795740467200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_190) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1761795740467200) ec97860_1489_1_190 ec97860_1489_1_369 (ec97860_1489_1_720 n c)

@[reducible] noncomputable def ec97860_1489_1_761 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1761795740467200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_219) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1761795740467200) ec97860_1489_1_219 (ec97860_1489_1_390 n) (ec97860_1489_1_746 n c)

@[reducible] noncomputable def ec97860_1489_1_766 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_304) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_304 (ec97860_1489_1_540 n c) (ec97860_1489_1_745 n c)

@[reducible] noncomputable def ec97860_1489_1_767 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1761795740467200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_277) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1761795740467200) ec97860_1489_1_277 (ec97860_1489_1_172 n) (ec97860_1489_1_761 n c)

@[reducible] noncomputable def ec97860_1489_1_776 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1761795740467200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_307) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1761795740467200) ec97860_1489_1_307 (ec97860_1489_1_328 n c) (ec97860_1489_1_767 n c)

@[reducible] noncomputable def ec97860_1489_1_779 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_325) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_325 (ec97860_1489_1_376 n c) (ec97860_1489_1_766 n c)

@[reducible] noncomputable def ec97860_1489_1_786 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1761795740467200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_324) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1761795740467200) ec97860_1489_1_324 (ec97860_1489_1_374 n) (ec97860_1489_1_776 n c)

@[reducible] noncomputable def ec97860_1489_1_787 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_352) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_352 (ec97860_1489_1_340 n c) (ec97860_1489_1_779 n c)

@[reducible] noncomputable def ec97860_1489_1_793 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1761795740467200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_358) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1761795740467200) ec97860_1489_1_358 (ec97860_1489_1_378 n) (ec97860_1489_1_786 n c)

@[reducible] noncomputable def ec97860_1489_1_795 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_370) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_370 (ec97860_1489_1_503 n) (ec97860_1489_1_787 n c)

@[reducible] noncomputable def ec97860_1489_1_797 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1761795740467200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1761795740467200) ec97860_1489_1_372) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1761795740467200) ec97860_1489_1_372 (ec97860_1489_1_376 n c) (ec97860_1489_1_793 n c)

@[reducible] noncomputable def ec97860_1489_1_798 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_381) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_381 (ec97860_1489_1_364 n c) (ec97860_1489_1_795 n c)

@[reducible] noncomputable def ec97860_1489_1_803 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1761795740467200) ec97860_1489_1_389 (ec97860_1489_1_797 n c)

@[reducible] noncomputable def ec97860_1489_1_819 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912649909483398128097558516) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912649909483398128097558516) ec97860_1489_1_404) :=
  fun (n c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912649909483398128097558516) ec97860_1489_1_404 (ec97860_1489_1_552 n c) (ec97860_1489_1_798 n c)

@[reducible] noncomputable def ec97860_1489_1_822 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912649909483398128097558516) ec97860_1489_1_414 (ec97860_1489_1_819 n c)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46660) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885688) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2789474368) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4509704) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_23 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 741605376) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8456444) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885684) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_48 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456384) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_72 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec97860_2686_1_36

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2789474368) ec97860_2686_1_13

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) ec97860_2686_1_39

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 741605376) ec97860_2686_1_24

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_51

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46660) ec97860_2686_1_0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec97860_2686_1_56

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_38

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec97860_2686_1_10

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) ec97860_2686_1_12

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_111 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec97860_2686_1_51

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885684) ec97860_2686_1_41

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec97860_2686_1_65

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec97860_2686_1_54

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_79

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec97860_2686_1_68

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec97860_2686_1_46

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec97860_2686_1_50

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) ec97860_2686_1_55

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_14

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885688) ec97860_2686_1_4

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_61

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_128 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec97860_2686_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec97860_2686_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec97860_2686_1_56

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) ec97860_2686_1_32

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec97860_2686_1_69

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) ec97860_2686_1_70

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_132 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) ec97860_2686_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) ec97860_2686_1_28

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) ec97860_2686_1_7

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_18

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_138 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec97860_2686_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec97860_2686_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec97860_2686_1_50

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_140 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec97860_2686_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec97860_2686_1_18

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8456444) ec97860_2686_1_29

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_28

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_76

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec97860_2686_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec97860_2686_1_11

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4509704) ec97860_2686_1_21

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec97860_2686_1_33

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec97860_2686_1_63

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456384) ec97860_2686_1_67

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_181 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_103) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec97860_2686_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_143

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_117

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec97860_2686_1_115

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_148

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885688) ec97860_2686_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec97860_2686_1_153

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) ec97860_2686_1_129

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4509704) ec97860_2686_1_147

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec97860_2686_1_119

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec97860_2686_1_144

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) ec97860_2686_1_110

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 741605376) ec97860_2686_1_102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_206 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) ec97860_2686_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_142) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) ec97860_2686_1_142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_108

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_208 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec97860_2686_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_136) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec97860_2686_1_136

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46660) ec97860_2686_1_104

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec97860_2686_1_105

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_127

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8456444) ec97860_2686_1_141

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) ec97860_2686_1_101

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec97860_2686_1_97

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_217 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec97860_2686_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec97860_2686_1_105) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec97860_2686_1_105

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) ec97860_2686_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456384) ec97860_2686_1_154

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) ec97860_2686_1_121

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_123

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec97860_2686_1_120

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) ec97860_2686_1_131

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2789474368) ec97860_2686_1_100

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec97860_2686_1_114

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec97860_2686_1_151

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_230 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec97860_2686_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec97860_2686_1_120) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec97860_2686_1_120

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_136

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec97860_2686_1_223 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec97860_2686_1_200

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_326 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_182 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_182) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec97860_2686_1_182

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_330 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  ec97860_2686_1_48 ec97860_2686_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_211

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_333 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_207) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) ec97860_2686_1_207

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  ec97860_2686_1_72 ec97860_2686_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_337 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_191

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_344 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  ec97860_2686_1_72 ec97860_2686_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_345 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) (nat_lit 1) ec97860_2686_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2416112))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_348 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec97860_2686_1_231 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_350 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec97860_2686_1_85 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec97860_2686_1_210 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_192

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_182

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_207

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_183

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec97860_2686_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_388 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) (nat_lit 1) ec97860_2686_1_85 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2414064))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_184

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_403 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_221

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_431 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_370

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_331

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_444 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 175376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 175376) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 175376))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_448 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_458 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  ec97860_2686_1_48 ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_462 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_51) :=
  ec97860_2686_1_111 ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_403

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_469 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_472 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_473 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885684) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885684) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 169885684))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_376

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_479 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1202608))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_484 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42692) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42692))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_500 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 741605376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 741605376) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 741605376) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 741605376))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_501 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_337

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_506 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_509 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  ec97860_2686_1_72 ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_512 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 573833472))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_513 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46660) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46660) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46660))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_518 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456384) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456384) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5456384))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_524 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2789474368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2789474368) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2789474368) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2789474368))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_525 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22632))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_397

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_530 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42628) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42628))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_540 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_541 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13784) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13784))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_544 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_545 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_370 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_370) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) ec97860_2686_1_370

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_546 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_103) :=
  ec97860_2686_1_181 ec97860_2686_1_85

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_547 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8456444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8456444) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8456444) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8456444))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_550 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4509704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4509704) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4509704) (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4509704))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_557 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_23 (ec97860_2686_1_204 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_567 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_478

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_569 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_434

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_576 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_431 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_431) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) ec97860_2686_1_431

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_593 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec97860_2686_1_182 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_182) :=
  ec97860_2686_1_326 ec97860_2686_1_83

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_529

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_609 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_431

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_660 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_567

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_670 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (@OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (chart : @OAI.NumberTheory.Transcendence.Arith.Place.{0} Rat Rat.instField → A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.score I A ec_h0 ec_h1 C (ec97860_2686_1_93 I A u) (ec97860_2686_1_90 I A u) chart

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_681 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_569

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_692 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_609

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_707 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_204 I A C) ec97860_2686_1_234

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_708 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_185 (ec97860_2686_1_86 I A C) ec97860_2686_1_150

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_692

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_737 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_696

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_742 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec97860_2686_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec97860_2686_1_33 ec97860_2686_1_83 ec97860_2686_1_350

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_749 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_737

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_759 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_18) :=
  fun (n : Real) ↦ ec97860_2686_1_140 (ec97860_2686_1_37 n) ec97860_2686_1_448

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_763 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_30 (ec97860_2686_1_708 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_764 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_51) :=
  ec97860_2686_1_111 ec97860_2686_1_85 ec97860_2686_1_509

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_51) :=
  ec97860_2686_1_462 ec97860_2686_1_336

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_767 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) ec97860_2686_1_38 ec97860_2686_1_160 ec97860_2686_1_388

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_768 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec97860_2686_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec97860_2686_1_46 ec97860_2686_1_87 ec97860_2686_1_458

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_771 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) ec97860_2686_1_79 ec97860_2686_1_160 ec97860_2686_1_345

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_772 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_51) :=
  ec97860_2686_1_462 ec97860_2686_1_344

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec97860_2686_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) ec97860_2686_1_36 ec97860_2686_1_83 ec97860_2686_1_540

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_774 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_51) :=
  ec97860_2686_1_111 ec97860_2686_1_94 ec97860_2686_1_509

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_775 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec97860_2686_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) ec97860_2686_1_8 ec97860_2686_1_87 ec97860_2686_1_472

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec97860_2686_1_56) :=
  ec97860_2686_1_128 ec97860_2686_1_83 ec97860_2686_1_459

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_777 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec97860_2686_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec97860_2686_1_65 ec97860_2686_1_83 ec97860_2686_1_513

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_779 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_18) :=
  ec97860_2686_1_140 ec97860_2686_1_94 ec97860_2686_1_448

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_780 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_76) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_76 ec97860_2686_1_85 ec97860_2686_1_479

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_781 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec97860_2686_1_56) :=
  ec97860_2686_1_128 ec97860_2686_1_160 ec97860_2686_1_330

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_782 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_696 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_696) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) ec97860_2686_1_696 (ec97860_2686_1_37 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_786 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_560 (ec97860_2686_1_86 I A C) ec97860_2686_1_99

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_797 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_749

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_799 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_763 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_809 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_28) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_132 (ec97860_2686_1_204 I A C) ec97860_2686_1_469

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_832 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_737 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_737) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) ec97860_2686_1_737 ec97860_2686_1_94

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_836 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_797

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_837 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4509704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4509704) ec97860_2686_1_21) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4509704) ec97860_2686_1_21 (ec97860_2686_1_204 I A C) ec97860_2686_1_550

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_842 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_558 (ec97860_2686_1_204 I A C) ec97860_2686_1_145

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_845 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46660) ec97860_2686_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46660) ec97860_2686_1_0 ec97860_2686_1_305 ec97860_2686_1_516

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_850 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec97860_2686_1_751 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_865 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_836 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_894 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) (nat_lit 1) (ec97860_2686_1_799 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1152880))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_897 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_842 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_939 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec97860_2686_1_897 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_942 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec97860_2686_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_136) :=
  ec97860_2686_1_208 ec97860_2686_1_790

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_948 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec97860_2686_1_811 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_952 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec97860_2686_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec97860_2686_1_105) :=
  ec97860_2686_1_217 ec97860_2686_1_783

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_981 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec97860_2686_1_151) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec97860_2686_1_151 ec97860_2686_1_94 ec97860_2686_1_742

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1009 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_103) :=
  ec97860_2686_1_546 ec97860_2686_1_774

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1010 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_103) :=
  ec97860_2686_1_546 ec97860_2686_1_772

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1013 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_108) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) ec97860_2686_1_108 ec97860_2686_1_83 ec97860_2686_1_767

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1014 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_103) :=
  ec97860_2686_1_181 ec97860_2686_1_94 ec97860_2686_1_765

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1016 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35064) ec97860_2686_1_97) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35064) ec97860_2686_1_97 ec97860_2686_1_96 ec97860_2686_1_773

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1021 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_143) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_143 ec97860_2686_1_83 ec97860_2686_1_780

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1024 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_103) :=
  ec97860_2686_1_181 ec97860_2686_1_83 ec97860_2686_1_764

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1028 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec97860_2686_1_119) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec97860_2686_1_119 ec97860_2686_1_85 ec97860_2686_1_768

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1034 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_117) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) ec97860_2686_1_117 ec97860_2686_1_85 ec97860_2686_1_771

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1039 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (c : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_180 (ec97860_2686_1_842 I A C) c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1045 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_797 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_797) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) ec97860_2686_1_797 (ec97860_2686_1_396 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1047 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_233 (ec97860_2686_1_842 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1077 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec97860_2686_1_63) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) ec97860_2686_1_63 (ec97860_2686_1_743 n) ec97860_2686_1_512

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1079 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8456444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8456444) ec97860_2686_1_29) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8456444) ec97860_2686_1_29 (ec97860_2686_1_743 n) ec97860_2686_1_547

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec97860_2686_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec97860_2686_1_69 ec97860_2686_1_757 ec97860_2686_1_544

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec97860_2686_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec97860_2686_1_11 ec97860_2686_1_783 ec97860_2686_1_378

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1107 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_609 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_609) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) ec97860_2686_1_609 (ec97860_2686_1_766 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1109 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_28) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_132 (ec97860_2686_1_763 I A C) ec97860_2686_1_469

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1116 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec97860_2686_1_54) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec97860_2686_1_54 (ec97860_2686_1_766 n) ec97860_2686_1_489

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1120 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec97860_2686_1_50) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_138 (ec97860_2686_1_763 I A C) (ec97860_2686_1_557 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1122 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) ec97860_2686_1_12) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) ec97860_2686_1_12 (ec97860_2686_1_766 n) ec97860_2686_1_525

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1124 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) ec97860_2686_1_39) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13784) ec97860_2686_1_39 (ec97860_2686_1_778 n) ec97860_2686_1_541

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1125 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 741605376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 741605376) ec97860_2686_1_24) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 741605376) ec97860_2686_1_24 (ec97860_2686_1_766 n) ec97860_2686_1_500

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec97860_2686_1_56) :=
  ec97860_2686_1_128 ec97860_2686_1_783 ec97860_2686_1_459

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1135 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_61) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) ec97860_2686_1_61 ec97860_2686_1_160 (ec97860_2686_1_894 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) ec97860_2686_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42692) ec97860_2686_1_7 ec97860_2686_1_783 ec97860_2686_1_484

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_18) :=
  ec97860_2686_1_140 ec97860_2686_1_790 ec97860_2686_1_448

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1152 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4509704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4509704) ec97860_2686_1_147) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4509704) ec97860_2686_1_147 ec97860_2686_1_234 (ec97860_2686_1_837 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1179 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2789474368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2789474368) ec97860_2686_1_13) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2789474368) ec97860_2686_1_13 (ec97860_2686_1_842 I A C) ec97860_2686_1_524

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1183 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (c : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_260 (ec97860_2686_1_1039 c I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1186 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885708) (nat_lit 1) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 169885708))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1192 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) (nat_lit 1) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619532))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1193 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885688) (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885688) (nat_lit 1) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 169885688))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1197 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_23 (ec97860_2686_1_1123 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1208 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) (nat_lit 1) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206596))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1210 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456384) ec97860_2686_1_67) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456384) ec97860_2686_1_67 (ec97860_2686_1_897 I A C) ec97860_2686_1_518

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1214 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 175376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) ec97860_2686_1_32) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 175376) ec97860_2686_1_32 (ec97860_2686_1_897 I A C) ec97860_2686_1_444

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23164) ec97860_2686_1_200) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23164) ec97860_2686_1_200 ec97860_2686_1_96 ec97860_2686_1_1028

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_182) :=
  ec97860_2686_1_593 ec97860_2686_1_1009

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_182) :=
  ec97860_2686_1_326 ec97860_2686_1_94 ec97860_2686_1_1024

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_182) :=
  ec97860_2686_1_593 ec97860_2686_1_1010

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec97860_2686_1_182) :=
  ec97860_2686_1_326 ec97860_2686_1_85 ec97860_2686_1_1014

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_184) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) ec97860_2686_1_184 ec97860_2686_1_83 ec97860_2686_1_1034

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1258 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) ec97860_2686_1_101) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13784) ec97860_2686_1_101 (ec97860_2686_1_37 n) (ec97860_2686_1_1124 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1259 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) ec97860_2686_1_110) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) ec97860_2686_1_110 (ec97860_2686_1_37 n) (ec97860_2686_1_1122 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1260 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 741605376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 741605376) ec97860_2686_1_102) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 741605376) ec97860_2686_1_102 (ec97860_2686_1_37 n) (ec97860_2686_1_1125 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1264 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1272 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) ec97860_2686_1_749 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_749) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) ec97860_2686_1_749 (ec97860_2686_1_897 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1275 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_136) :=
  fun (n : Real) ↦ ec97860_2686_1_208 (ec97860_2686_1_37 n) ec97860_2686_1_1145

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1278 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_136) :=
  fun (n : Real) ↦ ec97860_2686_1_942 (ec97860_2686_1_759 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1279 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_136) :=
  ec97860_2686_1_208 ec97860_2686_1_94 ec97860_2686_1_1145

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1280 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec97860_2686_1_105) :=
  ec97860_2686_1_952 ec97860_2686_1_781

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) ec97860_2686_1_114) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) ec97860_2686_1_114 ec97860_2686_1_783 ec97860_2686_1_777

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_207) :=
  ec97860_2686_1_333 ec97860_2686_1_305 ec97860_2686_1_1013

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec97860_2686_1_136) :=
  ec97860_2686_1_942 ec97860_2686_1_779

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1287 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_127) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) ec97860_2686_1_127 ec97860_2686_1_94 (ec97860_2686_1_1135 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1288 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec97860_2686_1_105) :=
  ec97860_2686_1_952 ec97860_2686_1_776

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec97860_2686_1_105) :=
  ec97860_2686_1_217 ec97860_2686_1_83 ec97860_2686_1_1131

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1292 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_142) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_206 (ec97860_2686_1_763 I A C) (ec97860_2686_1_809 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1309 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec97860_2686_1_120) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_230 ec97860_2686_1_234 (ec97860_2686_1_1120 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1310 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885688) ec97860_2686_1_4) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885688) ec97860_2686_1_4 ec97860_2686_1_160 (ec97860_2686_1_1193 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1312 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885684) ec97860_2686_1_41) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885684) ec97860_2686_1_41 (ec97860_2686_1_1123 I A ec_h0 ec_h2) ec97860_2686_1_473

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1314 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_14) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) ec97860_2686_1_14 ec97860_2686_1_160 (ec97860_2686_1_1192 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1316 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46660) ec97860_2686_1_104) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46660) ec97860_2686_1_104 ec97860_2686_1_783 ec97860_2686_1_845

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1317 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec97860_2686_1_115) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec97860_2686_1_115 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1116 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1319 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) ec97860_2686_1_70) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885708) ec97860_2686_1_70 ec97860_2686_1_160 (ec97860_2686_1_1186 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1321 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_1) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) ec97860_2686_1_1 ec97860_2686_1_160 (ec97860_2686_1_1208 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1323 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec97860_2686_1_10) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec97860_2686_1_10 (ec97860_2686_1_778 n) (ec97860_2686_1_948 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1325 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec97860_2686_1_68) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec97860_2686_1_68 (ec97860_2686_1_842 I A C) (ec97860_2686_1_850 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1327 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec97860_2686_1_50) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_138 ec97860_2686_1_283 (ec97860_2686_1_1197 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1328 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18044) ec97860_2686_1_144) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18044) ec97860_2686_1_144 ec97860_2686_1_901 ec97860_2686_1_775

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1331 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1337 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13784) ec97860_2686_1_214 (ec97860_2686_1_1258 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec97860_2686_1_506 ec97860_2686_1_1236

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1349 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec97860_2686_1_506 ec97860_2686_1_1238

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1351 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec97860_2686_1_506 ec97860_2686_1_1237

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec97860_2686_1_506 ec97860_2686_1_1235

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1365 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1373 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec97860_2686_1_348 (ec97860_2686_1_1275 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1384 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ ec97860_2686_1_348 (ec97860_2686_1_1278 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec97860_2686_1_348 ec97860_2686_1_1285

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1422 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec97860_2686_1_348 ec97860_2686_1_1279

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1433 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1448 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec97860_2686_1_352 ec97860_2686_1_1280

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1454 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec97860_2686_1_352 ec97860_2686_1_1288

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1457 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec97860_2686_1_352 ec97860_2686_1_1289

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1460 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 175376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 175376) ec97860_2686_1_129) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 175376) ec97860_2686_1_129 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1214 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1479 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1488 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec97860_2686_1_109 (ec97860_2686_1_1323 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1492 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1502 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_319 (ec97860_2686_1_1309 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1507 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_183) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_183 ec97860_2686_1_783 ec97860_2686_1_1021

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1512 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1513 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_211) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) ec97860_2686_1_211 ec97860_2686_1_85 (ec97860_2686_1_1287 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1515 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8456444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8456444) ec97860_2686_1_141) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8456444) ec97860_2686_1_141 (ec97860_2686_1_766 n) (ec97860_2686_1_1079 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1516 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) ec97860_2686_1_153) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) ec97860_2686_1_153 (ec97860_2686_1_766 n) (ec97860_2686_1_1077 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1517 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_207) :=
  ec97860_2686_1_333 ec97860_2686_1_783 ec97860_2686_1_1013

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1529 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1540 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_192) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) ec97860_2686_1_192 ec97860_2686_1_234 (ec97860_2686_1_1292 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1542 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) ec97860_2686_1_55) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42628) ec97860_2686_1_55 (ec97860_2686_1_1299 I A ec_h0 ec_h2) ec97860_2686_1_530

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1544 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_123) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) ec97860_2686_1_123 ec97860_2686_1_283 (ec97860_2686_1_1314 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1546 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_148) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) ec97860_2686_1_148 ec97860_2686_1_283 (ec97860_2686_1_1321 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1547 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) ec97860_2686_1_131) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885708) ec97860_2686_1_131 ec97860_2686_1_283 (ec97860_2686_1_1319 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1550 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885688) ec97860_2686_1_125) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885688) ec97860_2686_1_125 ec97860_2686_1_283 (ec97860_2686_1_1310 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1551 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_142) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_206 ec97860_2686_1_888 (ec97860_2686_1_1109 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1552 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1579 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1584 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1598 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2789474368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2789474368) ec97860_2686_1_100) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2789474368) ec97860_2686_1_100 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1179 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1601 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → Int :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (ec97860_2686_1_938 I) (ec97860_2686_1_241 I A u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1608 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1611 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_397) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) ec97860_2686_1_397 ec97860_2686_1_783 ec97860_2686_1_1239

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1617 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456384) ec97860_2686_1_154) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456384) ec97860_2686_1_154 ec97860_2686_1_901 (ec97860_2686_1_1210 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1620 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1622 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1636 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec97860_2686_1_1601 I A u (ec97860_2686_1_91 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1650 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_370) :=
  ec97860_2686_1_545 ec97860_2686_1_783 ec97860_2686_1_1284

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1652 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_370) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec97860_2686_1_545 (ec97860_2686_1_263 I ec_h0) ec97860_2686_1_1517

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1665 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2789474368) ec97860_2686_1_226 (ec97860_2686_1_1598 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1685 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1719 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_376) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_376 (ec97860_2686_1_766 n) ec97860_2686_1_1507

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1721 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_331) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) ec97860_2686_1_331 ec97860_2686_1_783 (ec97860_2686_1_1513 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1725 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) ec97860_2686_1_133) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42692) ec97860_2686_1_133 (ec97860_2686_1_1299 I A ec_h0 ec_h2) ec97860_2686_1_1140

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1734 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46660) ec97860_2686_1_209) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46660) ec97860_2686_1_209 (ec97860_2686_1_1150 I A ec_h0 ec_h2) ec97860_2686_1_1316

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1736 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42628) ec97860_2686_1_121) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42628) ec97860_2686_1_121 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1542 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1741 :
    (A : Type) → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_431) :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_576 (ec97860_2686_1_287 A ec_h2) ec97860_2686_1_1650

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1742 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_191) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) ec97860_2686_1_191 (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_1546 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1743 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_221) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) ec97860_2686_1_221 (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_1544 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1753 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_478) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_478 (ec97860_2686_1_37 n) (ec97860_2686_1_1719 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1761 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1763 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_529) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) ec97860_2686_1_529 (ec97860_2686_1_766 n) ec97860_2686_1_1611

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1767 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec97860_2686_1_120) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_230 (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1327 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1768 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_434) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) ec97860_2686_1_434 ec97860_2686_1_83 (ec97860_2686_1_1721 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1770 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec97860_2686_1_1601 I A u (ec97860_2686_1_1118 I)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1783 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_431) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec97860_2686_1_576 ec97860_2686_1_790 (ec97860_2686_1_1652 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1802 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) ec97860_2686_1_224) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885708) ec97860_2686_1_224 (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1547 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1804 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_596) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) ec97860_2686_1_596 (ec97860_2686_1_37 n) (ec97860_2686_1_1763 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1806 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_337) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) ec97860_2686_1_337 (ec97860_2686_1_709 I A ec_h0 ec_h2) (ec97860_2686_1_1742 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1807 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_403) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) ec97860_2686_1_403 (ec97860_2686_1_709 I A ec_h0 ec_h2) (ec97860_2686_1_1743 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1816 :
    Real → (A : Type) → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_609) :=
  fun (n : Real) (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1107 n (ec97860_2686_1_1741 A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1820 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) ec97860_2686_1_218) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42692) ec97860_2686_1_218 (ec97860_2686_1_1150 I A ec_h0 ec_h2) (ec97860_2686_1_1725 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1823 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_569) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) ec97860_2686_1_569 (ec97860_2686_1_766 n) (ec97860_2686_1_1768 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1826 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_567) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_567 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1753 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1827 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_609) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec97860_2686_1_1107 n (ec97860_2686_1_1783 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1849 :
    Real → (A : Type) → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_696) :=
  fun (n : Real) (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_782 n (ec97860_2686_1_1816 n A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1861 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_463) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) ec97860_2686_1_463 (ec97860_2686_1_751 I A ec_h0 ec_h2) (ec97860_2686_1_1807 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1862 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_501) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) ec97860_2686_1_501 (ec97860_2686_1_751 I A ec_h0 ec_h2) (ec97860_2686_1_1806 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1864 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_681) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) ec97860_2686_1_681 (ec97860_2686_1_37 n) (ec97860_2686_1_1823 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1869 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_696) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec97860_2686_1_782 n (ec97860_2686_1_1827 n I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1874 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_692) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) ec97860_2686_1_692 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1804 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1880 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_660) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_660 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1826 n I A C)

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


