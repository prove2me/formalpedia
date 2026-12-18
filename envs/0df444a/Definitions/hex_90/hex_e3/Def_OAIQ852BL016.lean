-- Prove2me | Definitions.hex_90.hex_e3.Def_OAIQ852BL016
-- name    : OAIQ852BL016
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T02:52:02.453597+00:00
-- url     : https://prove2.me/theorems/90e35124-2c59-524e-a047-6ca47ce1c94d
-- title:
--   Definitions bundle OAIQ852BL016 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 172 declarations of OpenAI's Lean: 171 definitions and 1 theorem. The definitions and types are `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_522`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_523`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_524`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_525`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_527`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_529`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_530`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_531`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_532`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_533`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_534`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_535`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_536`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_537`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_538`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_539`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_540`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_541`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_542`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_543`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_544`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_546`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_547`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_548`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_549`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_550`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_551`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_552`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_553`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_554`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_555`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_556`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_557`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_558`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_559`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_560`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_561`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_562`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_563`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_564` and 131 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: [`Beal_Calibration_Taper`](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Calibration/Taper.lean), [`ExtendedRiemannHypothesis_Price_HeightProfile`](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/HeightProfile.lean).
--
--   **Imports.** It imports the bundles `OAIQ852BL014` and `OAIQ852BL015` of this split.
--
--   **Imported by** (directly, in this split): the statement `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_799_q852`; the proofs of `OAI.NumberTheory.Beal.Calibration.calibrate_q852`, `OAI.NumberTheory.Beal.Calibration.ec37776_2402_1_799_q852`, `OAI.NumberTheory.Beal.Calibration.taper_q852`, `OAI.NumberTheory.Beal.Spectral.inequality_q852` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_price_q852`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_09.hex_15.Def_OAIQ852BL014
import Definitions.hex_c1.hex_29.Def_OAIQ852BL015

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Taper
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral WindowPrice
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K]
  (O : WindowPrice.System K)

open Taper

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_522 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_503 K ec_h0 ec_h1 s q A inst S U t (ec37776_2402_1_386 D) (ec37776_2402_1_393 g)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_523 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_516 K ec_h0 ec_h1 s q A inst S ec37776_2402_1_153

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_524 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_516 K ec_h0 ec_h1 s q A inst S ec37776_2402_1_150

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_525 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_521 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_527 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_120 ec37776_2402_1_131 (ec37776_2402_1_517 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_529 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_120 ec37776_2402_1_140 (ec37776_2402_1_517 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_530 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_519 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_531 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_525 K ec_h0 ec_h1 s q A inst S ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_532 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_322 K ec_h0 q (@ec37776_2402_1_320 K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_533 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → OAI.NumberTheory.Beal.Rate → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (t : Real) ↦ ec37776_2402_1_496 K ec_h0 ec_h1 s t (ec37776_2402_1_460 g)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_534 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → Finite.{1} (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) → Nonempty.{1} (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) → {A_1 : OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S))} → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) A_1 → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_361 K ec_h0 ec_h1 O (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_535 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_522 K ec_h0 ec_h1 s g D q A inst S U t) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_536 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_535 K ec_h0 ec_h1 s g D q A inst S U t ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_537 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_535 K ec_h0 ec_h1 s g D q A inst S U t ec37776_2402_1_147

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_538 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_171 (ec37776_2402_1_537 K ec_h0 ec_h1 s g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_539 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_429 K ec_h0 ec_h1 s (ec37776_2402_1_523 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_540 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_509 K ec_h0 ec_h1 s q A S (@ec37776_2402_1_372 K ec_h0 ec_h1 s A inst)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_541 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_120 (ec37776_2402_1_527 K ec_h0 ec_h1 s q A S) (ec37776_2402_1_393 g)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_542 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_120 (ec37776_2402_1_529 K ec_h0 ec_h1 s q A S) (ec37776_2402_1_393 g)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_543 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_171 (ec37776_2402_1_536 K ec_h0 ec_h1 s g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_544 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_429 K ec_h0 ec_h1 s (ec37776_2402_1_524 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_546 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_465 K ec_h0 ec_h1 s q A S (ec37776_2402_1_508 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_547 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_324 K ec_h0 (ec37776_2402_1_532 K ec_h0 ec_h1 s q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_548 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_538 K ec_h0 ec_h1 s g D q A inst S U t ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_549 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_543 K ec_h0 ec_h1 s g D q A inst S U t ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_550 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_113 (ec37776_2402_1_546 K ec_h0 ec_h1 s q A inst S) t

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_551 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_122 (ec37776_2402_1_453 g q) (ec37776_2402_1_512 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_552 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_465 K ec_h0 ec_h1 s q A S (ec37776_2402_1_511 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_553 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_503 K ec_h0 ec_h1 s q A inst S U t (ec37776_2402_1_472 D) (ec37776_2402_1_393 g)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_554 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_525 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_442 t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_555 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_405 K ec_h0 ec_h1 (ec37776_2402_1_539 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_556 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_405 K ec_h0 ec_h1 (ec37776_2402_1_544 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_557 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_113 (ec37776_2402_1_552 K ec_h0 ec_h1 s q A inst S) t

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_558 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_555 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_559 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_556 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_560 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_120 (ec37776_2402_1_413 K ec_h0 ec_h1 s) (ec37776_2402_1_550 K ec_h0 ec_h1 s q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_561 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_509 K ec_h0 ec_h1 s q A S (ec37776_2402_1_497 K ec_h0 ec_h1 s A inst)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_562 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_487 K ec_h0 ec_h1 s q A S (ec37776_2402_1_531 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_563 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_120 (ec37776_2402_1_414 K ec_h0 ec_h1 s) (ec37776_2402_1_557 K ec_h0 ec_h1 s q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_564 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ OAI.NumberTheory.Beal.Calibration.Taper.waste (ec37776_2402_1_510 K ec_h0 ec_h1 s q A S) (ec37776_2402_1_345 K ec_h0 ec_h1 s) (ec37776_2402_1_406 K ec_h0 ec_h1) (ec37776_2402_1_393 g) (ec37776_2402_1_454 K ec_h0 ec_h1 s q A S) q

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_565 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_487 K ec_h0 ec_h1 s q A S (ec37776_2402_1_554 K ec_h0 ec_h1 s q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_567 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_564 K ec_h0 ec_h1 s g q A S) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_568 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_567 K ec_h0 ec_h1 s g q A S ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_569 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_567 K ec_h0 ec_h1 s g q A S ec37776_2402_1_154

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_570 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_567 K ec_h0 ec_h1 s g q A S ec37776_2402_1_147

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_571 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_569 K ec_h0 ec_h1 s g q A S) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_572 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_568 K ec_h0 ec_h1 s g q A S) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_573 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_559 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_502 K ec_h0 ec_h1 s t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_574 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_570 K ec_h0 ec_h1 s g q A S) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_576 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_452 g (ec37776_2402_1_571 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_577 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_559 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_533 K ec_h0 ec_h1 s g t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_578 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_122 (ec37776_2402_1_551 K ec_h0 ec_h1 s g q A S) (ec37776_2402_1_541 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_579 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_496 K ec_h0 ec_h1 s t (ec37776_2402_1_574 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_580 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_120 (ec37776_2402_1_430 K ec_h0 ec_h1 s) (ec37776_2402_1_578 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_581 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_495 K ec_h0 ec_h1 s t (ec37776_2402_1_571 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_582 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (inst : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_540 K ec_h0 ec_h1 s q A inst S) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_534 K ec_h0 ec_h1 O s q A S (@ec37776_2402_1_369 K ec_h0 ec_h1 s q A inst S) (@ec37776_2402_1_355 K ec_h0 ec_h1 s q A S) (ec37776_2402_1_540 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_583 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_520 K ec_h0 ec_h1 s q A S (ec37776_2402_1_573 K ec_h0 ec_h1 s q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_584 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_495 K ec_h0 ec_h1 s t (ec37776_2402_1_576 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_585 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_520 K ec_h0 ec_h1 s q A S (ec37776_2402_1_577 K ec_h0 ec_h1 s g q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_586 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_113 (ec37776_2402_1_563 K ec_h0 ec_h1 s q A inst S t) (ec37776_2402_1_564 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_588 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_122 (ec37776_2402_1_580 K ec_h0 ec_h1 s g q A S) (ec37776_2402_1_542 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_589 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_558 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_581 K ec_h0 ec_h1 s g q A S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_590 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_559 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_579 K ec_h0 ec_h1 s g q A S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_591 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_120 (ec37776_2402_1_406 K ec_h0 ec_h1) (ec37776_2402_1_588 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_592 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_538 K ec_h0 ec_h1 s g D q A inst S U t (ec37776_2402_1_583 K ec_h0 ec_h1 s q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_593 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_558 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_584 K ec_h0 ec_h1 s g q A S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_594 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_538 K ec_h0 ec_h1 s g D q A inst S U t (ec37776_2402_1_585 K ec_h0 ec_h1 s g q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_597 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_113 (ec37776_2402_1_553 K ec_h0 ec_h1 s g D q A inst S U t) (ec37776_2402_1_586 K ec_h0 ec_h1 s g q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_598 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_518 K ec_h0 ec_h1 s q A S (ec37776_2402_1_589 K ec_h0 ec_h1 s g q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_599 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_520 K ec_h0 ec_h1 s q A S (ec37776_2402_1_590 K ec_h0 ec_h1 s g q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_600 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (t : Real) ↦ ec37776_2402_1_518 K ec_h0 ec_h1 s q A S (ec37776_2402_1_593 K ec_h0 ec_h1 s g q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_602 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_543 K ec_h0 ec_h1 s g D q A inst S U t (ec37776_2402_1_598 K ec_h0 ec_h1 s g q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
theorem ec37776_2402_1_604 :
    ∀ (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A), Finite.{1} ((a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) → Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@ec37776_2402_1_327 K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S) a)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @Pi.finite.{1, 1} (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (fun (a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@ec37776_2402_1_327 K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S) a)) (ec37776_2402_1_497 K ec_h0 ec_h1 s A inst) fun (a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) ↦ @Pi.finite.{1, 1} Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@ec37776_2402_1_327 K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype.{0} (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@ec37776_2402_1_327 K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S) a)) (@ec37776_2402_1_325 K ec_h0 q (@ec37776_2402_1_327 K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S) a))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_605 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_543 K ec_h0 ec_h1 s g D q A inst S U t (ec37776_2402_1_600 K ec_h0 ec_h1 s g q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_610 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (inst : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_540 K ec_h0 ec_h1 s q A inst S) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_540 K ec_h0 ec_h1 s q A inst S) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_540 K ec_h0 ec_h1 s q A inst S) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_540 K ec_h0 ec_h1 s q A inst S)) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_540 K ec_h0 ec_h1 s q A inst S)) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_540 K ec_h0 ec_h1 s q A inst S)) (@instHAdd.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_540 K ec_h0 ec_h1 s q A inst S)) (@Multiset.instAdd.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_540 K ec_h0 ec_h1 s q A inst S)) Real)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_613 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (inst : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @HAdd.hAdd.{0, 0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) (@instHAdd.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) (@Multiset.instAdd.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) Real)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_614 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (inst : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → AddZero.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @AddZeroClass.toAddZero.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) (@AddMonoid.toAddZeroClass.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) (@AddCommMonoid.toAddMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) (@AddCancelCommMonoid.toAddCommMonoid.{0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) (@Multiset.instAddCancelCommMonoid.{0} (Prod.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) Real)))))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_616 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → (inst : Fintype.{0} A) → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @ec37776_2402_1_534 K ec_h0 ec_h1 O s q A S (ec37776_2402_1_604 K ec_h0 ec_h1 s q A inst S) (@Pi.instNonempty.{1, 1} (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (fun (a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@ec37776_2402_1_327 K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S) a)) fun (a : Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) ↦ @Pi.instNonempty.{1, 1} Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@ec37776_2402_1_327 K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S) a)) fun (a_1 : Bool) ↦ @ec37776_2402_1_321 K ec_h0 q (@ec37776_2402_1_327 K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S) a)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_617 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_582 K ec_h0 ec_h1 O s q A inst S (ec37776_2402_1_610 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_461 K ec_h0 ec_h1 s q A inst S) (ec37776_2402_1_498 K ec_h0 ec_h1 s q A inst S U t))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_618 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_146 (ec37776_2402_1_617 K ec_h0 ec_h1 O s q A inst S U t) (ec37776_2402_1_463 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_621 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_582 K ec_h0 ec_h1 O s q A inst S (ec37776_2402_1_610 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_610 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_462 K ec_h0 ec_h1 s q A inst S) (ec37776_2402_1_498 K ec_h0 ec_h1 s q A inst S U t)) (ec37776_2402_1_501 K ec_h0 ec_h1 s q A inst S U t (ec37776_2402_1_386 D) (ec37776_2402_1_393 g)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_622 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_621 K ec_h0 ec_h1 O s g D q A inst S U t) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_623 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_622 K ec_h0 ec_h1 O s g D q A inst S U t ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_625 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_171 (ec37776_2402_1_623 K ec_h0 ec_h1 O s g D q A inst S U t) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_626 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_146 (ec37776_2402_1_621 K ec_h0 ec_h1 O s g D q A inst S U t) (ec37776_2402_1_463 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_627 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_616 K ec_h0 ec_h1 O s q A inst S (ec37776_2402_1_613 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_461 K ec_h0 ec_h1 s q A inst S) (ec37776_2402_1_498 K ec_h0 ec_h1 s q A inst S U t))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_628 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_627 K ec_h0 ec_h1 O s q A inst S U t) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_629 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_628 K ec_h0 ec_h1 O s q A inst S U t ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_630 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_628 K ec_h0 ec_h1 O s q A inst S U t ec37776_2402_1_147

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_631 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_622 K ec_h0 ec_h1 O s g D q A inst S U t (ec37776_2402_1_488 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_632 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_622 K ec_h0 ec_h1 O s g D q A inst S U t (ec37776_2402_1_489 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_633 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_171 (ec37776_2402_1_632 K ec_h0 ec_h1 O s g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_635 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_633 K ec_h0 ec_h1 O s g D q A inst S U t ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_636 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_171 (ec37776_2402_1_629 K ec_h0 ec_h1 O s q A inst S U t) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_638 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_146 (ec37776_2402_1_627 K ec_h0 ec_h1 O s q A inst S U t) (ec37776_2402_1_463 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_639 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_485 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_630 K ec_h0 ec_h1 O s q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_640 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_485 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_629 K ec_h0 ec_h1 O s q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_641 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_171 (ec37776_2402_1_640 K ec_h0 ec_h1 O s q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_642 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_641 K ec_h0 ec_h1 O s q A inst S U t ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_643 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_113 (ec37776_2402_1_626 K ec_h0 ec_h1 O s g D q A inst S U t) (ec37776_2402_1_522 K ec_h0 ec_h1 s g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_645 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_633 K ec_h0 ec_h1 O s g D q A inst S U t (ec37776_2402_1_548 K ec_h0 ec_h1 s g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_646 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_122 (ec37776_2402_1_643 K ec_h0 ec_h1 O s g D q A inst S U t) (ec37776_2402_1_560 K ec_h0 ec_h1 s q A inst S t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_647 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_113 (ec37776_2402_1_646 K ec_h0 ec_h1 O s g D q A inst S U t) (ec37776_2402_1_392 g)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_648 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_633 K ec_h0 ec_h1 O s g D q A inst S U t (ec37776_2402_1_592 K ec_h0 ec_h1 s g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_649 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_633 K ec_h0 ec_h1 O s g D q A inst S U t (ec37776_2402_1_594 K ec_h0 ec_h1 s g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_650 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_122 (ec37776_2402_1_638 K ec_h0 ec_h1 O s q A inst S U t) (ec37776_2402_1_597 K ec_h0 ec_h1 s g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_651 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_641 K ec_h0 ec_h1 O s q A inst S U t (ec37776_2402_1_602 K ec_h0 ec_h1 s g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_652 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_616 K ec_h0 ec_h1 O s q A inst S (ec37776_2402_1_613 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_613 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_462 K ec_h0 ec_h1 s q A inst S) (ec37776_2402_1_498 K ec_h0 ec_h1 s q A inst S U t)) (ec37776_2402_1_501 K ec_h0 ec_h1 s q A inst S U t (ec37776_2402_1_472 D) (ec37776_2402_1_393 g)))

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_653 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_146 (ec37776_2402_1_652 K ec_h0 ec_h1 O s g D q A inst S U t) (ec37776_2402_1_463 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_654 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ @DFunLike.coe.{1, 1, 1} (@AddMonoidHom.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) Real (ec37776_2402_1_614 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_78) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) ↦ Real) (@AddMonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S)) Real (ec37776_2402_1_614 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_78) (@ec37776_2402_1_334 K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s))) (ec37776_2402_1_455 K ec_h0 ec_h1 s q A S)) (ec37776_2402_1_561 K ec_h0 ec_h1 s q A inst S) (ec37776_2402_1_604 K ec_h0 ec_h1 s q A inst S)) (ec37776_2402_1_462 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_656 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_169 (ec37776_2402_1_181 (ec37776_2402_1_654 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_165)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_657 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_656 K ec_h0 ec_h1 s q A inst S ec37776_2402_1_147

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_658 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_656 K ec_h0 ec_h1 s q A inst S ec37776_2402_1_161

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_659 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_658 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_660 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_120 (ec37776_2402_1_457 K ec_h0 ec_h1 s q A S) (ec37776_2402_1_654 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_661 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_474 K ec_h0 ec_h1 s q A S (ec37776_2402_1_658 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_662 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_474 K ec_h0 ec_h1 s q A S (ec37776_2402_1_657 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_663 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_661 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_665 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_146 (ec37776_2402_1_660 K ec_h0 ec_h1 s q A inst S) (ec37776_2402_1_463 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_666 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_436 K ec_h0 ec_h1 v (ec37776_2402_1_661 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_667 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_436 K ec_h0 ec_h1 v (ec37776_2402_1_662 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_668 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_437 g (ec37776_2402_1_666 K ec_h0 ec_h1 s v q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_669 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_437 g (ec37776_2402_1_667 K ec_h0 ec_h1 s v q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_670 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_485 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_661 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_671 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_120 (ec37776_2402_1_466 K ec_h0 ec_h1 v g) (ec37776_2402_1_665 K ec_h0 ec_h1 s q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_672 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_670 K ec_h0 ec_h1 s q A inst S) ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_674 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_485 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_669 K ec_h0 ec_h1 s v g q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_675 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_485 K ec_h0 ec_h1 s q A inst S (ec37776_2402_1_668 K ec_h0 ec_h1 s v g q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_676 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_675 K ec_h0 ec_h1 s v g q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_677 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_676 K ec_h0 ec_h1 s v g q A inst S ec37776_2402_1_162

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_679 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_122 (ec37776_2402_1_564 K ec_h0 ec_h1 s g q A S) (ec37776_2402_1_671 K ec_h0 ec_h1 s v g q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_680 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_676 K ec_h0 ec_h1 s v g q A inst S (ec37776_2402_1_572 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_681 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_676 K ec_h0 ec_h1 s v g q A inst S (ec37776_2402_1_571 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_682 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) ↦ ec37776_2402_1_171 (ec37776_2402_1_674 K ec_h0 ec_h1 s v g q A inst S) (ec37776_2402_1_574 K ec_h0 ec_h1 s g q A S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_685 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_676 K ec_h0 ec_h1 s v g q A inst S (ec37776_2402_1_602 K ec_h0 ec_h1 s g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_686 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_676 K ec_h0 ec_h1 s v g q A inst S (ec37776_2402_1_605 K ec_h0 ec_h1 s g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_687 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_633 K ec_h0 ec_h1 O s g D q A inst S U t (ec37776_2402_1_680 K ec_h0 ec_h1 s v g q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_688 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_641 K ec_h0 ec_h1 O s q A inst S U t (ec37776_2402_1_681 K ec_h0 ec_h1 s v g q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_689 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_641 K ec_h0 ec_h1 O s q A inst S U t (ec37776_2402_1_680 K ec_h0 ec_h1 s v g q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_690 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_171 (ec37776_2402_1_639 K ec_h0 ec_h1 O s q A inst S U t) (ec37776_2402_1_682 K ec_h0 ec_h1 s v g q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_691 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_122 (ec37776_2402_1_650 K ec_h0 ec_h1 O s g D q A inst S U t) (ec37776_2402_1_671 K ec_h0 ec_h1 s v g q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_692 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_122 (ec37776_2402_1_691 K ec_h0 ec_h1 O s v g D q A inst S U t) (ec37776_2402_1_392 g)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_693 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_641 K ec_h0 ec_h1 O s q A inst S U t (ec37776_2402_1_685 K ec_h0 ec_h1 s v g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_694 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_641 K ec_h0 ec_h1 O s q A inst S U t (ec37776_2402_1_686 K ec_h0 ec_h1 s v g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_695 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_122 (ec37776_2402_1_653 K ec_h0 ec_h1 O s g D q A inst S U t) (ec37776_2402_1_679 K ec_h0 ec_h1 s v g q A inst S)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_697 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_633 K ec_h0 ec_h1 O s g D q A inst S U t (ec37776_2402_1_689 K ec_h0 ec_h1 O s v g q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_698 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_633 K ec_h0 ec_h1 O s g D q A inst S U t (ec37776_2402_1_688 K ec_h0 ec_h1 O s v g q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_699 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_170 (ec37776_2402_1_618 K ec_h0 ec_h1 O s q A inst S U t) (ec37776_2402_1_695 K ec_h0 ec_h1 O s v g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_700 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1 → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → OAI.NumberTheory.Beal.Rate → Nat → (q : Nat) → (A : Type) → Fintype.{0} A → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (O : @OAI.NumberTheory.Beal.WindowPrice.System K ec_h0 ec_h1) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) (g : OAI.NumberTheory.Beal.Rate) (D q : Nat) (A : Type) (inst : Fintype.{0} A) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) ↦ ec37776_2402_1_170 (ec37776_2402_1_647 K ec_h0 ec_h1 O s g D q A inst S U t) (ec37776_2402_1_692 K ec_h0 ec_h1 O s v g D q A inst S U t)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_724 :
    (K : Type) → (ec_h0 : Field.{0} K) → Nat → @NumberField.RingOfIntegers.{0} K ec_h0 :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_395 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_725 :
    (K : Type) → (ec_h0 : Field.{0} K) → Semiring.{0} (@NumberField.RingOfIntegers.{0} K ec_h0) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ ec37776_2402_1_397 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_726 :
    (K : Type) → (ec_h0 : Field.{0} K) → @NumberField.{0} K ec_h0 → @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (v : @OAI.NumberTheory.Transcendence.Arith.FinPlace.{0} K ec_h0) ↦ ec37776_2402_1_411 K ec_h0 ec_h1 v

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_727 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s) → Sum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (ec37776_2402_1_85 K ec_h0 ec_h1 s)) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_412 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_728 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1 → Nat :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ ec37776_2402_1_428 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_729 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → Real → Real → OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_85 K ec_h0 ec_h1 s) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (U t : Real) ↦ ec37776_2402_1_477 K ec_h0 ec_h1 s U t

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_730 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → Real → Real → OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (U t : Real) (i : OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s)) ↦ ec37776_2402_1_729 K ec_h0 ec_h1 s U t i

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_731 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (x : A) ↦ ec37776_2402_1_456 K ec_h0 ec_h1 s q A S x

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_733 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → (q : Nat) → (A : Type) → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Real → Real → A → OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s) → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) (q : Nat) (A : Type) (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) (x : A) (i : OAI.NumberTheory.Beal.Calibration.Letter (ec37776_2402_1_428 K ec_h0 ec_h1 s)) ↦ ec37776_2402_1_122 (ec37776_2402_1_731 K ec_h0 ec_h1 s q A S x) (ec37776_2402_1_730 K ec_h0 ec_h1 s U t i)

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_802 :
    (K : Type) → (ec_h0 : Field.{0} K) → {q : Nat} → {A : Type} → (P : @OAI.NumberTheory.Beal.Packet K ec_h0 q A) → Finite.{1} A → OAI.NumberTheory.Beal.Cone.Env (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q A P) :=
  fun (K : Type) (ec_h0 : Field.{0} K) ↦ @ec37776_2402_1_319 K ec_h0

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_803 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_368 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_804 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → Fintype.{0} A → Real :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_349 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_805 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) → (inst : Fintype.{0} A) → @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@Finite.instProd.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.of_fintype.{0} A inst) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (OAI.NumberTheory.Beal.Calibration.Coord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.instSum.{0, 0} (OAI.NumberTheory.Beal.Calibration.XCoord (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.instSum.{0, 0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Finite.of_fintype.{0} (Fin (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) (Fin.fintype (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_350 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_807 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_368 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_808 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_368 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_810 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_368 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_812 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_368 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_814 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (x : OAI.NumberTheory.Beal.Rate) ↦ OAI.NumberTheory.Beal.Rate.r x ec37776_2402_1_72

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_815 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_368 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_818 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_368 K ec_h0 ec_h1 s

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_819 :
    OAI.NumberTheory.Beal.Rate → Real :=
  fun (g : OAI.NumberTheory.Beal.Rate) ↦ OAI.NumberTheory.Beal.Rate.r g ec37776_2402_1_72

omit [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K] in
@[reducible] noncomputable def ec37776_2402_1_820 :
    (K : Type) → (ec_h0 : Field.{0} K) → (ec_h1 : @NumberField.{0} K ec_h0) → (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) → {q : Nat} → {A : Type} → @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A → @OAI.NumberTheory.Beal.Packet K ec_h0 q (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) :=
  fun (K : Type) (ec_h0 : Field.{0} K) (ec_h1 : @NumberField.{0} K ec_h0) (s : @OAI.NumberTheory.Beal.Spectral.Input K ec_h0 ec_h1) ↦ @ec37776_2402_1_818 K ec_h0 ec_h1 s

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A cold price from a height obstruction

Take as input `TensorHeight.HeightObstruction` from the OAI.NumberTheory.Transcendence library:
on number fields within `ℂ` containing `i`, it supplies a
`Flat.Profile` with a height obstruction for archimedean + dyadic
measurements. Convert it to our price conventions and extract
an archimedean-only obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel

variable (v : Profile) {X I : Type} [Fintype I]

variable [Finite X]

def cold (ht : v.Tight) (hv : Score.Conic v) : ColdPrice ℂ where
  toFlexPrice := flex v
  width_nonneg s _ := by rw [← ht.overhead]; exact v.overhead_nn s
  width_singleton x := by rw [← ht.overhead, v.overhead_subsingleton (by simp)]
  direct hs hL h := by rw [← ht.overhead]; exact direct_fee _ hs hL h
  hom := by
    intro X _ L T a ha
    change fee v _ T = scaleBot a (fee v L T)
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · have : Nonempty X := (Function.ne_iff.mp h).nonempty
      -- Homogeneity from Conic (also immediate by scaling back).
      have he : v.log (L.map (a • ·)) T = a * v.log L T := by
        simpa only [id_eq, Layout.map_id] using hv.log_smul L T id ha.le
      rw [fee_eq_log _ _ h, fee_eq_log _ _ h, scaleBot_coe,
        Score.logρ_eq, Score.logρ_eq, he, mul_assoc]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end


